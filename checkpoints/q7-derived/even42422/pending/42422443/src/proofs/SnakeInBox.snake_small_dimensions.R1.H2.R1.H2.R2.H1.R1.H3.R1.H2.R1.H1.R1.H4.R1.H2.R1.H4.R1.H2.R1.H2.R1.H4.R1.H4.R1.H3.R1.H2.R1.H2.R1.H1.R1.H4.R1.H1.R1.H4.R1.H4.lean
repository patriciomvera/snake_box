import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s35980 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457297) (lf 7674647265562168016932) (lf 90117)) (node (lf 303139) (lf 8264898028930557345808) (lf 303139) (lf 303139)) (node (lf 2097336) (lf 1117010363385823284) (lf 2097336) (lf 2097336)) (node (lf 106994141370981130044981282) (lf 1099000918181838922) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3457359) (lf 936839989206581286) (lf 1138699)) (node (lf 32438747504683) (lf 6420241642551826022428) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717255) (lf 9150666042126304673878) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358828) (lf 765686710691774472) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 114908697059465) (lf 3219847) (lf 8117459206319666413624) (lf 114908697059465)) (node (lf 7583670313) (lf 954855485616848936) (lf 7583670313) (lf 7583670313)) (node (lf 102762974726248130400632852) (lf 76973062479884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 7674647252368028483596) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118757323341960) (lf 1116987273641295907) (lf 972891875969794128) (lf 118757323341960)) (node (lf 1107986125593821334) (lf 9297996777246626889772) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 1004421475568648234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 7453286327881157722132) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1204363) (lf 3227941) (lf 7674692301558441803812) (lf 1204363)) (node (lf 125905692598437) (lf 783705503489703952) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442438) (lf 8265123229802647207990) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7852630117) (lf 122609640243282) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3359067) (lf 9002857878166480322602) (lf 1155085)) (node (lf 3020251173) (lf 9150404801462079504412) (lf 3020251173) (lf 3020251173)) (node (lf 7584096337) (lf 630578720997998600) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 7674692286165279014920) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 10939293748) (lf 945857084065988664) (lf 14161207443)) (node (lf 133602945163411) (lf 8855364989270316662824) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443482325) (lf 945837291984273428) (lf 16443482325) (lf 16443482325)) (node (lf 16577880247) (lf 7969840193544191967244) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 131948911951907) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 1098976173398417458) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007711) (lf 7674692292762348781588) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 7969939285930133831716) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 8264979093723850162192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 8855392031758801862734) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781927) (lf 6051162634893771505672) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 3490145) (lf 828760195219259442) (lf 95118293082253)) (node (lf 33538124849165) (lf 9150566931048665137180) (lf 33538124849165) (lf 33538124849165)) (node (lf 63228026216531) (lf 945830694914506760) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 9002983960264349253640) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 1080953531236483100) (lf 9002920938456868274236) (lf 10537312403)) (node (lf 33538930286629) (lf 8855446054063609479208) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 1004411579561197604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284664) (lf 9003001976861882023948) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86322065875085) (lf 1080980466318344259) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126002723126591642) (lf 8264979110216524578862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353237) (lf 1004411581171810364) (lf 16980353237) (lf 16980353237)) (node (lf 8658067553) (lf 936830093601931284) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 6936804525309719674918) (lf 13355835527)) (node (lf 3825541157) (lf 8855446040869469945872) (lf 3825541157) (lf 3825541157)) (node (lf 14832722061) (lf 8265123246295321624660) (lf 14832722061) (lf 14832722061)) (node (lf 7181262891) (lf 6125057697579801018376) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3342701) (lf 945853785531105330) (lf 13892706443)) (node (lf 91277957943849737030778894) (lf 8264916056523206393896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089990970954121427) (lf 801717705861644300) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727597867061) (lf 6789140486433576091660) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 1116985074618007587) (lf 7969930297422576746566) (lf 12282159251)) (node (lf 31339772796951) (lf 927836086473228332) (lf 31339772796951) (lf 31339772796951)) (node (lf 136904298930391) (lf 1004403883113906214) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846119099) (lf 6936723450620822208532) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 6346382602065745772560) (lf 221207) (lf 221207)) (node (lf 103916399599773) (lf 9298276001523035996206) (lf 103916399599773) (lf 103916399599773)) (node (lf 106389051217826615441096736) (lf 1004423676470984774) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195139) (lf 7674593222366639472676) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 90119) (lf 3293461) (lf 9002812838871671652388) (lf 90119)) (node (lf 1351843) (lf 6420241635954756255760) (lf 1351843) (lf 1351843)) (node (lf 1876181) (lf 1135026961187029044) (lf 1876181) (lf 1876181)) (node (lf 1876131) (lf 1004421478118785104) (lf 1876131) (lf 1876131))) (node (node (lf 5033385995) (lf 3293521) (lf 1098969576329019430) (lf 5033385995)) (node (lf 96218878664843) (lf 7822194192156302082076) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 9150593986731289870426) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 801715507710803976) (lf 7449927727) (lf 7449927727))) (node (node (lf 114358941237388) (lf 3441021) (lf 7748542339243313807416) (lf 114358941237388)) (node (lf 1369155862459154472) (lf 1080956277062271016) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14832804051) (lf 738671709124853780) (lf 14832804051) (lf 14832804051)) (node (lf 1117027414004498644) (lf 7305739392490930634764) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269787) (lf 95668450787374) (lf 1098992666073202768) (lf 1269787)) (node (lf 11511308765289750364200) (lf 7896161321232462676012) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956382669815962) (lf 1099000916034355242) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 9002812830075578630164) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3162407) (lf 9002857874867945439268) (lf 1089541)) (node (lf 1026915284114751620) (lf 7895990169053459496976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 729159) (lf 9150512904345811009594) (lf 729159) (lf 729159)) (node (lf 16443547813) (lf 1004423677678944344) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 3539291) (lf 8117504234619358806058) (lf 9887652990688889487364)) (node (lf 33538124898341) (lf 9298086840443081441308) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473473078771728) (lf 738665112055087112) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194641) (lf 846751503984590856) (lf 7584194641) (lf 7584194641))) (node (node (lf 7748434236364146507923) (lf 89619861766160) (lf 9002983986652628320312) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 8265096200508301541416) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406036) (lf 990873288258060308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150697582724241866934) (lf 7674737324360576057356) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 136350381572148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665770) (lf 9150666019036560490540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305051) (lf 1004411580903374904) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 846758101054357524) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1351813) (lf 3391797) (lf 972867686713983012) (lf 1351813)) (node (lf 8486322024707295297670) (lf 8855364976076177129488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772278987) (lf 8265105228598277226574) (lf 15772278987) (lf 15772278987)) (node (lf 843817) (lf 7969624018563054534664) (lf 843817) (lf 843817))) (node (node (lf 11611119757) (lf 3228003) (lf 8117414167024857743410) (lf 11611119757)) (node (lf 103915460059301) (lf 9298167905236374257692) (lf 103915460059301) (lf 103915460059301)) (node (lf 102158438002440724053245970) (lf 990866691188293640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 6789068428839538032652) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 774711505823563816) (lf 936852083834486844) (lf 14295474325)) (node (lf 64325255864357) (lf 9298239969427482083368) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 1004417077119418404) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410180837560) (lf 6567779561946705330196) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 103914386137229) (lf 1117010366271782998) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860085) (lf 8265096203806836424750) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 936852082962071612) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 945837292856688660) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 7969822193439333613606) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 9298239956233342550032) (lf 3825541129) (lf 3825541129)) (node (lf 1810573) (lf 8855446078252865290324) (lf 1810573) (lf 1810573)) (node (lf 15772246187) (lf 6936714436824497684488) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842263877932630150) (lf 3195253) (lf 9002983983354093436978) (lf 7600842263877932630150)) (node (lf 96218677297294) (lf 783718697629237288) (lf 96218677297294) (lf 96218677297294)) (node (lf 1089990970954113170) (lf 891789698409218060) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 112434676557187077582389332) (lf 7969732107153134878732) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 783720904101576748) (lf 9002983994349209714758) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 1116987273641361452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 936839987327393830) (lf 15101272277) (lf 15101272277)) (node (lf 68727732084829) (lf 747678909252026388) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 86441664369572614215221262) (lf 8264843985735028801552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16980091053) (lf 954876376337989684) (lf 16980091053) (lf 16980091053)) (node (lf 141302345441489) (lf 1099000917913403462) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293443) (lf 9002758795676143108132) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 7674674287159932289060) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7600833256674315042832) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1117024657037197364) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 122609506025552) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3293523) (lf 9002812842170206535722) (lf 11476770955)) (node (lf 102816082649227) (lf 9150359765465805717532) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 9298276025712291807322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 7674674271766769500168) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3383707) (lf 9002920936257845018680) (lf 3422724115)) (node (lf 1466419) (lf 8264961092519480180776) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 1004400583371014164) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 7969822179145682452492) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959644179) (lf 954858789453594670) (lf 1098993765584830546) (lf 3959644179)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 1004411580500721714) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606779068) (lf 7674674278363839266836) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 9002902910864219226148) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 9297942718657935556624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352457) (lf 8265105217603160948794) (lf 5973352457) (lf 5973352457)) (node (lf 974951) (lf 1099000919121363032) (lf 974951) (lf 974951))) (node (node (lf 86321394720907) (lf 3277149) (lf 9002983978956046925866) (lf 86321394720907)) (node (lf 59927477723179) (lf 9150539909450900865052) (lf 59927477723179) (lf 59927477723179)) (node (lf 123709085573265) (lf 1004400582565707784) (lf 123709085573265) (lf 123709085573265)) (node (lf 140753663541456) (lf 8117459179931387346952) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46731190509573) (lf 981874338628845584) (lf 7453376421863937851452) (lf 46731190509573)) (node (lf 31339638579221) (lf 8265105207707556298792) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 1098959680724262932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131065) (lf 7969930265536739541004) (lf 8121131065) (lf 8121131065))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648923) (lf 927837185984856110) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 945857083193573432) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 7674755343157132083220) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 1098968476817391652) (lf 2617368583)) (node (lf 22542605918217) (lf 9150539902853831098384) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772246155) (lf 9150593980134220103758) (lf 15772246155) (lf 15772246155)) (node (lf 925737) (lf 6124985639985762959368) (lf 925737) (lf 925737))) (node (node (lf 3154255887) (lf 3178857) (lf 909824988512075826) (lf 3154255887)) (node (lf 103365704237220) (lf 6420241649148895789096) (lf 103365704237220) (lf 103365704237220)) (node (lf 133605092925651) (lf 1098953083654496264) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 7748299120674179547148) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 92369915904040) (lf 8117540273311982485564) (lf 1237015)) (node (lf 64325524299797) (lf 6862972516317008347180) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769431) (lf 1004421475165995044) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 7674584206371291693076) (lf 8389615707) (lf 8389615707))) (node (node (lf 846763051944411276) (lf 1117015860944044067) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570810925) (lf 8855401021365870575662) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 1004413780866187334) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 9002983966861419020308) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9731907719) (lf 3457353) (lf 8117414160427787976742) (lf 9731907719)) (node (lf 101716168319113) (lf 6715371533333206204444) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806795) (lf 9298239993616737894484) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930661) (lf 738665112927502344) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140957193) (lf 3342709) (lf 7453331383668640809016) (lf 1140957193)) (node (lf 1071952929991475342) (lf 7822203205952626606120) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369429) (lf 936825694683004940) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676543674628493180980) (lf 7674593209172499939340) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416376969) (lf 927836092177694764) (lf 936859780415881290) (lf 12416376969)) (node (lf 135802102669491) (lf 8264961094718503436332) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 1004423674323501094) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 7674611227969055965204) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237135) (lf 6346436645261274316816) (lf 1237135) (lf 1237135)) (node (lf 516155) (lf 963886874261880884) (lf 516155) (lf 516155)) (node (lf 1153045214564942032) (lf 1004418179181199434) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457287) (lf 7305676355290286866468) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 828752498637864996) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 8264916043329066860560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200178887) (lf 8265096208204882935862) (lf 126458200178887) (lf 126458200178887)) (node (lf 1876069) (lf 1004421478253002834) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3490133) (lf 8117396148228301717546) (lf 11476885643)) (node (lf 8633859947400709554314) (lf 9150368772665060474908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465169) (lf 9298276037806919712880) (lf 5436465169) (lf 5436465169)) (node (lf 16040911055) (lf 828737105475076104) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3506559) (lf 936849884811231288) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 8855274917277769089064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510599237781) (lf 909808494965243924) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130791) (lf 7305757406889440149516) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 1080959579020197934) (lf 1098999263142969436) (lf 10537361547)) (node (lf 1515689) (lf 9150548925446248644652) (lf 1515689) (lf 1515689)) (node (lf 68725987057749) (lf 972875382422962226) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 828743702544842772) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 7969930278730879074340) (lf 10000343173)) (node (lf 127005338443943) (lf 1116971880478572560) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 8855446063959214129210) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1099000919389798492) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 3375457) (lf 7453313365971596410930) (lf 11610988683)) (node (lf 7315234853) (lf 9150548916650155622428) (lf 7315234853) (lf 7315234853)) (node (lf 132506252353681) (lf 909801897895477256) (lf 132506252353681) (lf 132506252353681)) (node (lf 140753663541456) (lf 7969930263337716285448) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182981059645553156114) (lf 1134996725959720976) (lf 891816087560699964) (lf 10182981059645553156114)) (node (lf 64325524299827) (lf 8265123222106065813544) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441649815) (lf 1004400584444756004) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283609) (lf 8117540246923703418892) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280084) (lf 1008919577168183374) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846779546229620890) (lf 1116988373152989230) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103322218709) (lf 990893079467360312) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058960071049438) (lf 9002920916466635718676) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 6936777503711955402790) (lf 10134560903)) (node (lf 3825541159) (lf 8265123208911926280208) (lf 3825541159) (lf 3825541159)) (node (lf 14832771275) (lf 8265105231896812109908) (lf 14832771275) (lf 14832771275)) (node (lf 7449976939) (lf 7674512142180183867400) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 3195245) (lf 8117504239017405317170) (lf 9731956871)) (node (lf 103365704188044) (lf 7600833269868454576168) (lf 103365704188044) (lf 103365704188044)) (node (lf 133604958691475) (lf 738667311078342668) (lf 133604958691475) (lf 133604958691475)) (node (lf 2007157) (lf 9002677717688710758412) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 927833893154439208) (lf 9003002003250161090620) (lf 1237139)) (node (lf 93091568025196665124454420) (lf 9150368781461153497132) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901717) (lf 122606553235492) (lf 8120901717) (lf 8120901717)) (node (lf 16980599003) (lf 738671709997269012) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282651824268) (lf 1117024659922944112) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11658900734476825231388) (lf 9150593962542034059310) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1827023) (lf 1004418178912763974) (lf 1827023) (lf 1827023)) (node (lf 2105585) (lf 6567788577942053109796) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92918464454789) (lf 3293515) (lf 7674755353052736733222) (lf 92918464454789)) (node (lf 828755251310133384) (lf 8264898035527627112476) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967755) (lf 9298140915524447191126) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630956) (lf 747672312182259720) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435957257) (lf 3424633) (lf 846777892263657528) (lf 5435957257)) (node (lf 3154452497) (lf 9297942731852075089960) (lf 3154452497) (lf 3154452497)) (node (lf 64327672078421) (lf 972854491702034444) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104664576213) (lf 7674611223571009454092) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14563844233) (lf 1008900885470511148) (lf 8117513262709334491216) (lf 14563844233)) (node (lf 828762948696850582) (lf 7822257251347178405932) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357961242) (lf 909820589593149482) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 9002776801278559600660) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214830097) (lf 6862945479326081286160) (lf 2214830097) (lf 2214830097)) (node (lf 1540280) (lf 1117009263874179124) (lf 1540280) (lf 1540280)) (node (lf 942181) (lf 1004423676739420234) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 9002776810074652622884) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 7969795170742057713700) (lf 155653)) (node (lf 319523) (lf 8855193839290336739344) (lf 319523) (lf 319523)) (node (lf 581699) (lf 1008926169741606964) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 945870277333106768) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3490127) (lf 9002947947960004640806) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 774704901304713244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 9298239994716249522262) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 9002776794681489833992) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 3375485) (lf 891813888537444408) (lf 114908697043081)) (node (lf 7583670289) (lf 963862685005807656) (lf 7583670289) (lf 7583670289)) (node (lf 14564368595) (lf 122604942622732) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040563618513108) (lf 801717706734059532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118759605059732) (lf 1116987276527599660) (lf 9002983999846767853648) (lf 118759605059732)) (node (lf 1515577) (lf 7822347323339725979692) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 990885382885965866) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 7674647256766074994708) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335435) (lf 3260709) (lf 7969840206738331500580) (lf 1335435)) (node (lf 774711505958748292) (lf 6715398548333900709904) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973352519) (lf 8855446061760190873654) (lf 5973352519) (lf 5973352519)) (node (lf 7315693605) (lf 1098993765584724050) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559947) (lf 3391835) (lf 891806191956049962) (lf 15944059559947)) (node (lf 4094009387) (lf 9150422815860589019164) (lf 4094009387) (lf 4094009387)) (node (lf 6510223377) (lf 1004379691844468744) (lf 6510223377) (lf 6510223377)) (node (lf 7584211053) (lf 7748479262460251439112) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 9002956965054864048184) (lf 12013756563)) (node (lf 837769598262853778) (lf 9150512894450206359592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832803989) (lf 1004418175557320724) (lf 14832803989) (lf 14832803989)) (node (lf 16577781975) (lf 8117414146134136815628) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 131952334995508) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 8855446056262632734764) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839366271999406669852) (lf 1098976173398679602) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138689183988937637950) (lf 7748479269057321205780) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1155205) (lf 3277107) (lf 8117513238520078680100) (lf 1155205)) (node (lf 8486322024707362447522) (lf 8855274904083629555728) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328513094792527882) (lf 9150539936938691559502) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15503777959) (lf 6789032397843495747592) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537279629) (lf 3514795) (lf 9002839868166017318962) (lf 10537279629)) (node (lf 59927477723173) (lf 9298140883638609985564) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618214931) (lf 1004418174752014344) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1098953083654602760) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295408787) (lf 1116978477548199964) (lf 7748569363040101335100) (lf 14295408787)) (node (lf 33538930286613) (lf 9150593959243499175976) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061472918) (lf 909817291058266148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 1098955282677858316) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386186389) (lf 1117009263874179107) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 8855274920576303972398) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 909830485197799484) (lf 14832803997) (lf 14832803997)) (node (lf 8658034801) (lf 9002947938064399990804) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 7305739406784581795878) (lf 11208417415)) (node (lf 2751766537) (lf 9150593946049359642640) (lf 2751766537) (lf 2751766537)) (node (lf 1810641) (lf 8855419056655101018196) (lf 1810641) (lf 1810641)) (node (lf 16040943819) (lf 6272631650169745866760) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3285391) (lf 9002956961756329164850) (lf 11745222791)) (node (lf 96218744414351) (lf 8855211866882985787432) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380739747986) (lf 1004400582834143244) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528305913909) (lf 6936714439023520940044) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 1116985077504344104) (lf 8117504250012521594950) (lf 14429642899)) (node (lf 30239992635415) (lf 954857684640104492) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 1004406082137194534) (lf 15101272279) (lf 15101272279)) (node (lf 9298289549712696230074) (lf 7674593213570546450452) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221199) (lf 6420169578360718196752) (lf 221199) (lf 221199)) (node (lf 139100906021037) (lf 1116992771199516724) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095537184) (lf 108858899685446) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 7969741127546529169444) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 6936804524210208047140) (lf 155655)) (node (lf 1368227) (lf 774698304234946576) (lf 1368227) (lf 1368227)) (node (lf 1745029) (lf 1080987063388209204) (lf 1745029) (lf 1745029)) (node (lf 1925351) (lf 990906273606893648) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3162451) (lf 6789203553321033809962) (lf 5033517067)) (node (lf 129204361732267) (lf 8043555121041219354652) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191291231262545068174) (lf 9298167939321234718810) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 9002812823478508863496) (lf 7449731119) (lf 7449731119))) (node (node (lf 114358941237384) (lf 3506557) (lf 7969903268128231079992) (lf 114358941237384)) (node (lf 11216124825265393434640) (lf 1116985074618105896) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134705007206611) (lf 1004392886789505044) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041812513980628) (lf 7453313345080875483148) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1946378259) (lf 819750800632234030) (lf 8117540285406610391122) (lf 1946378259)) (node (lf 1405189058262892584) (lf 8043735273822407524396) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1810525) (lf 1004403883919212594) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 6936804515414115024916) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 872488965) (lf 3211559) (lf 7674737337554715590692) (lf 872488965)) (node (lf 1368103) (lf 8264925050528321617936) (lf 1368103) (lf 1368103)) (node (lf 5973270537) (lf 8265096210403906191418) (lf 5973270537) (lf 5973270537)) (node (lf 1876133) (lf 118754504335448) (lf 1876133) (lf 1876133))) (node (node (lf 9887652997286160605194) (lf 3178845) (lf 936842188229836842) (lf 9887652997286160605194)) (node (lf 24741897609229) (lf 8043735265026314502172) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1004392885984198664) (lf 15101206735) (lf 15101206735)) (node (lf 925805) (lf 9002857859474782650376) (lf 925805) (lf 925805))) (node (node (lf 1220629) (lf 819744752043212816) (lf 990893080339775544) (lf 1220629)) (node (lf 8929061901273685835922) (lf 8855392010868080934952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 1004423673115541524) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 891789699281633292) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 136347495456820) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 9298239971626505338924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 1004413779926663224) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 9002857866071852417044) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3424565) (lf 9002983975657512042532) (lf 1105927)) (node (lf 1384489) (lf 9150512881256066826256) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 8265123242996786741326) (lf 13893197963) (lf 13893197963)) (node (lf 991333) (lf 8117197971152999383048) (lf 991333) (lf 991333))) (node (node (lf 6346382602072256233604) (lf 3260771) (lf 9002857882564526833714) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 9150666010240467468316) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020455122562727954) (lf 1004423672310235144) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 6936642381429482881036) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 774711499381112872) (lf 9002947960054632546364) (lf 14295408773)) (node (lf 64325255864341) (lf 9298275998224501112872) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401685) (lf 945846088077295652) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 6789140490831622602772) (lf 2056315) (lf 2056315))) (node (node (lf 121506572181645) (lf 1008926174237950042) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 8855392014166615818286) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 990895278490615868) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 9002956945263654748180) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3326269) (lf 8117396146029278461990) (lf 1122313)) (node (lf 101716168335525) (lf 6346436651858344083484) (lf 101716168335525) (lf 101716168335525)) (node (lf 120960239353996) (lf 9150593983432754987092) (lf 120960239353996) (lf 120960239353996)) (node (lf 1126030764498567338) (lf 7305649318299359805448) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1187857) (lf 3228021) (lf 990889781804892210) (lf 1187857)) (node (lf 130853629149350) (lf 6715398561528040243240) (lf 130853629149350) (lf 130853629149350)) (node (lf 1744981) (lf 1004411577950584844) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389300) (lf 738667311950757900) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10134659209) (lf 94568939159596) (lf 1098987168515063878) (lf 10134659209)) (node (lf 93696104730989123407757334) (lf 1135001672419278892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 1004417077253636134) (lf 16711885013) (lf 16711885013)) (node (lf 70926889558125) (lf 9002758786880050085908) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269911) (lf 8855139796094808195088) (lf 1269911) (lf 1269911)) (node (lf 16980091037) (lf 1008919572671742004) (lf 16980091037) (lf 16980091037)) (node (lf 9445746397716005191888) (lf 936859779543466058) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3318163) (lf 6567806592340562624548) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 7748461263454904713252) (lf 1106053)) (node (lf 29140078370853) (lf 7822194185559232315408) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839118407) (lf 1135039055815114804) (lf 5839118407) (lf 5839118407)) (node (lf 1925283) (lf 1098992666073096272) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3342675) (lf 7453313361573549899818) (lf 13624254603)) (node (lf 129204361715851) (lf 9297933718055750565916) (lf 129204361715851) (lf 129204361715851)) (node (lf 1712209) (lf 9150666047623862812768) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7748461248061741924360) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3408255) (lf 7748569360841078079544) (lf 5570207763)) (node (lf 32439284441139) (lf 8855256902879259574312) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 846758100181942292) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147447) (lf 8117396131735627300876) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644171) (lf 963865988708352046) (lf 990910672525819992) (lf 3959644171)) (node (lf 12416639145) (lf 9298113870836938735660) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605909) (lf 909824987639660594) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054572732) (lf 7748461254658811691028) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 7674755351953225105444) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 954842291477315600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 663561) (lf 9150548933142830039098) (lf 663561) (lf 663561)) (node (lf 843847) (lf 120953527591004) (lf 843847) (lf 843847))) (node (node (lf 95117487743115) (lf 3293533) (lf 9003001993354556440618) (lf 95117487743115)) (node (lf 59926403964941) (lf 9298113862040845713436) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079633) (lf 1004403881100640264) (lf 16175079633) (lf 16175079633)) (node (lf 17181843694) (lf 891787500258377736) (lf 17181843694) (lf 17181843694))) (node (node (lf 46732801187861) (lf 1008895936393117712) (lf 7674737350748855124028) (lf 46732801187861)) (node (lf 64325255864371) (lf 8855401018067335692328) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748167) (lf 1099000914557960212) (lf 119311441748167) (lf 119311441748167)) (node (lf 8658034745) (lf 8117504218126684389388) (lf 8658034745) (lf 8658034745))) (node (node (lf 51129237020685) (lf 1116994970222805027) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 954858784151732270) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 1004418177973239864) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 7748542319452104507412) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 7674611237864660615206) (lf 4765048839)) (node (lf 2751782949) (lf 9298113855443775946768) (lf 2751782949) (lf 2751782949)) (node (lf 129207314800843) (lf 9150666037728258162766) (lf 129207314800843) (lf 129207314800843)) (node (lf 991273) (lf 6567707497755597504520) (lf 991273) (lf 991273))) (node (node (lf 5301739535) (lf 3211625) (lf 9002920932959310135346) (lf 5301739535)) (node (lf 95119165653132) (lf 774711498374479912) (lf 95119165653132) (lf 95119165653132)) (node (lf 118211795902611) (lf 1099000913752653832) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 7969660049559096819724) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659603) (lf 92363473453096) (lf 972880880853516348) (lf 5838659603)) (node (lf 64324987297813) (lf 7822203208151649861676) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 990882084351082532) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 7748371182666264117268) (lf 8389615675) (lf 8389615675))) (node (node (lf 990878240020267148) (lf 1117015863829921888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570810909) (lf 9150548926545760272430) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 936857580520210502) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 990873289130475540) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 92918464454791) (lf 3162443) (lf 846767996659007526) (lf 92918464454791)) (node (lf 828755251310133384) (lf 6862945485923151052828) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 9298276022413756923988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 9002749773083725561864) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 3252619) (lf 7674692312553558081592) (lf 44531361882121)) (node (lf 3154485289) (lf 8264925063722461151272) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045651) (lf 1004417075508805644) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187076642734132) (lf 6567806579146423091212) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14563860617) (lf 954857689941966892) (lf 9002947967751213940810) (lf 14563860617)) (node (lf 101717107859607) (lf 8855256905078282829868) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 122606687453222) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 7969759133148945661972) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826967) (lf 6420223621556246741008) (lf 1826967) (lf 1826967)) (node (lf 516151) (lf 981901273039798324) (lf 516151) (lf 516151)) (node (lf 1153045214564909264) (lf 972888576562495562) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293449) (lf 7674611236765148987428) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 9002839860469435924516) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 8855211853688846254096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117661570228358) (lf 8855392018564662329398) (lf 117661570228358) (lf 117661570228358)) (node (lf 893029) (lf 990907373118521426) (lf 893029) (lf 893029))) (node (node (lf 13624369291) (lf 3424599) (lf 828755797172748330) (lf 13624369291)) (node (lf 8633913990596238000266) (lf 1080949679992504348) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 122606687084582) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 9002839845076273135624) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 3539327) (lf 9002947957855609290808) (lf 12013707411)) (node (lf 92487031319406406267060242) (lf 9150422822457658785832) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443449557) (lf 1004413777510744084) (lf 16443449557) (lf 16443449557)) (node (lf 16712130775) (lf 7453331359479384997900) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 1116988376039227438) (lf 12550643867) (lf 12550643867)) (node (lf 16711622825) (lf 8265123224305089069100) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 1004421476105519154) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 9002839851673342902292) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 8117504231320823922724) (lf 11074084997)) (node (lf 100616656707719) (lf 8264961079325340647440) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979639883) (lf 9150593969139103825978) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 134148204101727) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3408225) (lf 7674674294856513683506) (lf 86321394720901)) (node (lf 4094009357) (lf 9298122869240100470812) (lf 4094009357) (lf 4094009357)) (node (lf 1080987069898670224) (lf 1004413776705437704) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17181843664) (lf 8117504215927661133832) (lf 17181843664) (lf 17181843664))) (node (node (lf 10182981059645083369476) (lf 756694358065217564) (lf 7674755365147364638780) (lf 10182981059645083369476)) (node (lf 29140480991253) (lf 8855419032465845207080) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 1004403882979688484) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 972854492574449676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736280076) (lf 1080977171206242382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126003273486450858) (lf 8264961095818015064110) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890928797) (lf 101162318291000) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105473) (lf 7748569341049868779540) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 7674647266661679644710) (lf 11208302727)) (node (lf 2751782921) (lf 8855419019271705673744) (lf 2751782921) (lf 2751782921)) (node (lf 14027415693) (lf 8855401042256591503444) (lf 14027415693) (lf 14027415693)) (node (lf 8255283307) (lf 8117233999950018412552) (lf 8255283307) (lf 8255283307))) (node (node (lf 11745239183) (lf 3244397) (lf 936846586276347954) (lf 11745239183)) (node (lf 1433647) (lf 7822194198753371848744) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 1004392886252634124) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159701) (lf 6125057699778824273932) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237127) (lf 963862690173468712) (lf 1098981670956924988) (lf 1237127)) (node (lf 93091568025198314593222676) (lf 9297942734051098345516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120967257) (lf 1098968476817285156) (lf 8120967257) (lf 8120967257)) (node (lf 16980598971) (lf 9002749779680795328532) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 1117024657037197379) (lf 270363) (lf 270363)) (node (lf 12685107373) (lf 9298167915131978907694) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 972886377539240006) (lf 1843297) (lf 1843297)) (node (lf 2105569) (lf 6789149506826970382372) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11342520453) (lf 3342667) (lf 7748569350945473429542) (lf 11342520453)) (node (lf 101166412513416) (lf 8855193845887406506012) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 8855446079352376918102) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144620) (lf 9002758780282980319240) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 9002857885863061717048) (lf 82209907356971112272592904)) (node (lf 7583686697) (lf 819747494782468136) (lf 7583686697) (lf 7583686697)) (node (lf 51133264076821) (lf 1004421473555382284) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028069) (lf 765688909715030028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14564139157) (lf 1080958476085461027) (lf 945870278205522000) (lf 14564139157)) (node (lf 1107986675685277862) (lf 8264979109117012951084) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608357357895706) (lf 1004413778987139114) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 6789203541226405904404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830173) (lf 7600815242275805528080) (lf 6509830173) (lf 6509830173)) (node (lf 17181409464) (lf 1135023662652096564) (lf 17181409464) (lf 17181409464)) (node (lf 876647) (lf 111057922941002) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 6789203550022498926628) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 8117369123332002562084) (lf 286725)) (node (lf 352291) (lf 9150341744470226436112) (lf 352291) (lf 352291)) (node (lf 614467) (lf 1080983764853276724) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1004418179583852624) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3211601) (lf 9002983976757023670310) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 6715389547731715719196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717199) (lf 9298276023513268551766) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211047) (lf 6789203534629336137736) (lf 7584211047) (lf 7584211047))) (node (node (lf 79724123619464) (lf 3391869) (lf 9002902921859335503928) (lf 79724123619464)) (node (lf 7583637521) (lf 981877083783725096) (lf 7583637521) (lf 7583637521)) (node (lf 134704738771155) (lf 1098955282677751820) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982863588) (lf 9002812825677532119052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 118759605059720) (lf 1116987273641484332) (lf 990906274479308880) (lf 118759605059720)) (node (lf 66524279136309) (lf 8265069181109560524844) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 1004423674591936554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 7969795161945964691476) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335443) (lf 3309861) (lf 8117414159328276348964) (lf 1335443)) (node (lf 8412490009117514285188) (lf 6862972500923845558288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 663623) (lf 9150593966940080570422) (lf 663623) (lf 663623)) (node (lf 7852564517) (lf 1099000918718709842) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559941) (lf 3440987) (lf 9002902914162754109482) (lf 15944059559941)) (node (lf 3020251149) (lf 8043708243428550230044) (lf 3020251149) (lf 3020251149)) (node (lf 7583965201) (lf 666607518017028104) (lf 7583965201) (lf 7583965201)) (node (lf 7584211053) (lf 7969840191345168711688) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161240211) (lf 756694357259911184) (lf 8117540271112959230008) (lf 14161240211)) (node (lf 1089973376620322978) (lf 7896161319033439420456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 972858889748545556) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 846753703007846412) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 131948912074804) (lf 14698111115) (lf 14698111115)) (node (lf 67623924949035) (lf 9150593961442522431532) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861148) (lf 1099000916571226162) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 7969840197942238478356) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 9002956954059747770404) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 9150422809263519252496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519691862294538) (lf 9298113889528636407886) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 925799) (lf 6936606350433440595976) (lf 925799) (lf 925799))) (node (node (lf 11611021453) (lf 3539297) (lf 7674692309255023198258) (lf 11611021453)) (node (lf 59926403915789) (lf 8855446047466539712540) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222141603906) (lf 972852292678778888) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 6124985642184786214924) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 1116978477548462108) (lf 7969930291925018607676) (lf 117108525670547)) (node (lf 64325524332597) (lf 9298167911833444024360) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 1004413778584485924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521802424) (lf 6125057704176870785044) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572230805) (lf 1117009263874179139) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504365) (lf 9150422825756193669166) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353181) (lf 1004413780195098684) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 7969939277134040809492) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 7453313359374526644262) (lf 13355901063)) (node (lf 466985) (lf 9298167898639304491024) (lf 466985) (lf 466985)) (node (lf 1712269) (lf 9150566961834990714964) (lf 1712269) (lf 1712269)) (node (lf 16040943787) (lf 6567779555349635563528) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3482023) (lf 8117540267814424346674) (lf 13892706439)) (node (lf 131403384971431) (lf 9150359772062875484200) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771796639890) (lf 1004403881369075724) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329300533) (lf 7305649320498383061004) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159239) (lf 1116985074618228776) (lf 936857581392625734) (lf 12282159239)) (node (lf 65424633258007) (lf 1008900880973856812) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885015) (lf 1004411579695415334) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 7969741118750436147220) (lf 2072701) (lf 2072701))) (node (node (lf 778267) (lf 7822122127965194256400) (lf 778267) (lf 778267)) (node (lf 139100906021021) (lf 1080966172666970164) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 122608834936902) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3252619) (lf 8117315080136474017828) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 7305739405685070168100) (lf 155659)) (node (lf 1400995) (lf 6715389541134645952528) (lf 1400995) (lf 1400995)) (node (lf 1876101) (lf 1117015860944044084) (lf 1876101) (lf 1876101)) (node (lf 1990887) (lf 1004423677142073424) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3227987) (lf 7453286339975785627690) (lf 9597722763)) (node (lf 102815948431499) (lf 8264916049926136627228) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 9150666044325327929434) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 7305739390291907379208) (lf 16175194347) (lf 16175194347))) (node (node (lf 114358941221000) (lf 3539325) (lf 8117477220718175928376) (lf 114358941221000)) (node (lf 1369155862459121680) (lf 1134999473396023336) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 121510330785941) (lf 1004393986301149204) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982748884) (lf 7674674273965792755724) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 9002984000946279481426) (lf 3959660571)) (node (lf 12416639145) (lf 8265096202707324796972) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817045) (lf 846774592856358962) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975708) (lf 7305739396888977145876) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 7969885242734605287460) (lf 1409359877)) (node (lf 30239724216359) (lf 8855220860888101011472) (lf 30239724216359) (lf 30239724216359)) (node (lf 581641) (lf 8855392020763685584954) (lf 581641) (lf 581641)) (node (lf 1892455) (lf 122610042896472) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997285959254020) (lf 3195229) (lf 9002947950159027896362) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 8265096193911231774748) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948559) (lf 1004393985495842824) (lf 16174948559) (lf 16174948559)) (node (lf 7584194641) (lf 7674737322161552801800) (lf 7584194641) (lf 7584194641))) (node (node (lf 29139004465171) (lf 837759150552727568) (lf 9003002001051137835064) (lf 29139004465171)) (node (lf 33538930286643) (lf 9150539916047970631720) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 81371108990996) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147449) (lf 7674755338759085572108) (lf 8121147449) (lf 8121147449))) (node (node (lf 18143888187405) (lf 138549404860468) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550600218) (lf 9298276000423524368428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853205) (lf 936849882932043832) (lf 14832853205) (lf 14832853205)) (node (lf 2056439) (lf 7674737328758622568468) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 990882085223497764) (lf 2617319431)) (node (lf 2751782949) (lf 8043735258429244735504) (lf 2751782949) (lf 2751782949)) (node (lf 15772377291) (lf 9298140911126400680014) (lf 15772377291) (lf 15772377291)) (node (lf 991345) (lf 630578721870413832) (lf 991345) (lf 991345))) (node (node (lf 1171471) (lf 3309923) (lf 9002902918560800620594) (lf 1171471)) (node (lf 103915460010125) (lf 9298239962830412316700) (lf 103915460010125) (lf 103915460010125)) (node (lf 102158438020456222074355730) (lf 74774039224328) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 7453151215494289850380) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 783718705078321192) (lf 7969939299124273365052) (lf 117108525670533)) (node (lf 33538661720085) (lf 783720896652492844) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882133) (lf 1004418176631062564) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615731) (lf 6936714443421567451156) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719730837) (lf 1117012562409111587) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 9150539919346505515054) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1099000917242314812) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 8117540251321749930004) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2751602697) (lf 3350935) (lf 828753598149492774) (lf 2751602697)) (node (lf 92919941079177) (lf 6420223628153316507676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 9298167936022699835476) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 7674584199774221926408) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973581) (lf 3277173) (lf 9003001997752602951730) (lf 1140973581)) (node (lf 130853629149326) (lf 6862972514117985091624) (lf 130853629149326) (lf 130853629149326)) (node (lf 51133264076883) (lf 909804096918732812) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582258228) (lf 9002749775282748817420) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12416376981) (lf 819749701120606252) (lf 7969930299621600002122) (lf 12416376981)) (node (lf 93696104730988573316399126) (lf 6863008545114027376684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950553) (lf 1004418176765280294) (lf 16711950553) (lf 16711950553)) (node (lf 70926889558109) (lf 6567806583544469602324) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269903) (lf 9150287701274697891856) (lf 1269903) (lf 1269903)) (node (lf 139100905906333) (lf 1080977167783411764) (lf 139100905906333) (lf 139100905906333)) (node (lf 1013431976714764496) (lf 1004417079669555274) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326211) (lf 6789167521225479897124) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 7969822192339821985828) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 7895981161854204739600) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912860231) (lf 1135043453861691444) (lf 6912860231) (lf 6912860231)) (node (lf 1990819) (lf 1099000918584492112) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3391829) (lf 7674674290458467172394) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 7822203199355556839452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223439) (lf 9298240000213807661152) (lf 6510223439) (lf 6510223439)) (node (lf 16040943823) (lf 7969822176946659196936) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3441023) (lf 7969930289725995352120) (lf 5570453523)) (node (lf 63225878454323) (lf 9150404808059149271080) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832836821) (lf 891794096455729172) (lf 14832836821) (lf 14832836821)) (node (lf 7986798647) (lf 828739304498331660) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107389979) (lf 981880387217866798) (lf 9003002018643323879512) (lf 6107389979)) (node (lf 136901614297257) (lf 8265105209906579554348) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294557) (lf 1004413779524010034) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609204125884) (lf 7969822183543728963604) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 909817291930681380) (lf 2483200005)) (node (lf 100617059377319) (lf 1008885487811067920) (lf 100617059377319) (lf 100617059377319)) (node (lf 729097) (lf 8265123232001670463546) (lf 729097) (lf 729097)) (node (lf 843815) (lf 122610311331932) (lf 843815) (lf 843815))) (node (node (lf 9731940491) (lf 3342685) (lf 1098971775352274986) (lf 9731940491)) (node (lf 4094009381) (lf 8043744272225569259548) (lf 4094009381) (lf 4094009381)) (node (lf 15101206673) (lf 891787499385962504) (lf 15101206673) (lf 15101206673)) (node (lf 16175186128) (lf 9002902895471056437256) (lf 16175186128) (lf 16175186128))) (node (node (lf 10182836931262867980292) (lf 1080953530431176720) (lf 7969885255928744820796) (lf 10182836931262867980292)) (node (lf 33538661834789) (lf 9150548923247225389096) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415315) (lf 1004393987374891044) (lf 135804250415315) (lf 135804250415315)) (node (lf 8120901689) (lf 936825695555420172) (lf 8120901689) (lf 8120901689))) (node (node (lf 51131384569877) (lf 1116994970222878778) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 1008901980485484590) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 972878680957845560) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 7969903248337021779988) (lf 2023647) (lf 2023647)))) (node (node (node (lf 79187223900077411688054791) (lf 3522871) (lf 765703203366191142) (lf 79187223900077411688054791)) (node (lf 2751782921) (lf 8855401004873196158992) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173398212746) (lf 9298239990318203011150) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13282196226605658701864) (lf 6789068426640514777096) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 5301985295) (lf 3228009) (lf 7748569357542543196210) (lf 5301985295)) (node (lf 103365704237196) (lf 6715389554328785485864) (lf 103365704237196) (lf 103365704237196)) (node (lf 133605361361107) (lf 666609717040283660) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 8117234002149041668108) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175943) (lf 819747502097350696) (lf 9002983988851651575868) (lf 3691175943)) (node (lf 93091568025198314593337380) (lf 8264925065921484406828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288981) (lf 1004423674189283364) (lf 6510288981) (lf 6510288981)) (node (lf 8255332443) (lf 7969732111551181389844) (lf 8255332443) (lf 8255332443))) (node (node (lf 990895282651873428) (lf 1117015860944044099) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570745373) (lf 8855419035764380090414) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 1004417079401119814) (lf 1827035) (lf 1827035)) (node (lf 2105593) (lf 9003001981259928535060) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11342520455) (lf 3244363) (lf 9002857875967457067046) (lf 11342520455)) (node (lf 101166412513444) (lf 7822176177757792567324) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644900102929432590) (lf 8265123247394833252438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792429613) (lf 6567788562548890320904) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44532435656717) (lf 3375481) (lf 7969840217733447778360) (lf 44532435656717)) (node (lf 3154485265) (lf 8855220874082240544808) (lf 3154485265) (lf 3154485265)) (node (lf 51132995624981) (lf 945832893937762316) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 6789167508031340363788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14564139159) (lf 963864889196724268) (lf 1098989367538319434) (lf 14564139159)) (node (lf 135802102669479) (lf 9150404810258172526636) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278171) (lf 1099000915765919782) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329235005) (lf 8117333085738890510356) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826959) (lf 756683905725431824) (lf 1826959) (lf 1826959)) (node (lf 516143) (lf 1008922871206674484) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1004421477716131914) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 7969759141945038684196) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 7305757420083579682852) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 9150359758868735950864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126457663250566) (lf 9150539923744552026166) (lf 126457663250566) (lf 126457663250566)) (node (lf 958565) (lf 1004423677276291154) (lf 958565) (lf 958565))) (node (node (lf 13624500363) (lf 3490135) (lf 9002839863767970807850) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 1116978477548339228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 122608834625599) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 7305757404690416893960) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 89619861889040) (lf 7969939296925250109496) (lf 14161191059)) (node (lf 102816619585683) (lf 9297996775047603634216) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564368533) (lf 936830092729516052) (lf 14564368533) (lf 14564368533)) (node (lf 16712130743) (lf 7674692288364302270476) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 1135002774548742190) (lf 14698127515) (lf 14698127515)) (node (lf 2039993) (lf 8855419034664868462636) (lf 2039993) (lf 2039993)) (node (lf 68725987057693) (lf 1004423675128807474) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 7305757411287486660628) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122437) (lf 3211569) (lf 936838889694953508) (lf 1122437)) (node (lf 127005875314855) (lf 8855256889685120040976) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081278475) (lf 9150666026733141884986) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 134155384815724) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 3440993) (lf 7969822200036403380274) (lf 95117487743109)) (node (lf 7315365933) (lf 8265123215508996046876) (lf 7315365933) (lf 7315365933)) (node (lf 1728595) (lf 936823495659749384) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 936823496532164616) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 774708756574732316) (lf 8117477222917199183932) (lf 83418980840616371454885892)) (node (lf 64324987412517) (lf 9150566937645734903848) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 1004406082002976804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 9002983962463372509196) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663780156267462668) (lf 1008922875703066708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126003273486450842) (lf 8855256906177794457646) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980386013) (lf 122607895412792) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 7969930269934786052116) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3326265) (lf 8117369124431514189862) (lf 13355786375)) (node (lf 2751766537) (lf 9150566924451595370512) (lf 2751766537) (lf 2751766537)) (node (lf 1810635) (lf 9150548947436481200212) (lf 1810635) (lf 1810635)) (node (lf 7315742795) (lf 666607518889443336) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 3260781) (lf 9002947954557074407474) (lf 13892722831)) (node (lf 3154468903) (lf 7895981175048344272936) (lf 3154468903) (lf 3154468903)) (node (lf 120410953375891) (lf 1004393985764278284) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329415221) (lf 6272631652368769122316) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1499287) (lf 1008898686447255592) (lf 7674755370644922777670) (lf 1499287)) (node (lf 1499191) (lf 819749693805723692) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 1099000915631702052) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846315739) (lf 6567788569145960087572) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 1135039058432458864) (lf 270359) (lf 270359)) (node (lf 12685107357) (lf 9150666020136072118318) (lf 12685107357) (lf 12685107357)) (node (lf 53332555800657) (lf 1004421477447696454) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 6936723459416915230756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11342585993) (lf 3359055) (lf 7969930279830390702118) (lf 11342585993)) (node (lf 101166412497032) (lf 9150341751067296202780) (lf 101166412497032) (lf 101166412497032)) (node (lf 131405666967751) (lf 9150593984532266614870) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314407980) (lf 6789167505832317108232) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 79724190736521) (lf 3506553) (lf 7674737348549831868472) (lf 79724190736521)) (node (lf 7583686673) (lf 837761893560385576) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610133) (lf 990868890211549196) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028053) (lf 6789203536828359393292) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14564139145) (lf 1080958479508570156) (lf 9002956978249003581520) (lf 14564139145)) (node (lf 1107986675685277846) (lf 8855274919476792344620) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733439131) (lf 936842187357421610) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 6936777493816350752788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830161) (lf 7822176171160722800656) (lf 6509830161) (lf 6509830161)) (node (lf 17181409464) (lf 1008923970718318644) (lf 17181409464) (lf 17181409464)) (node (lf 942183) (lf 122609103372362) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 6936777502612443775012) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 801730900873592868) (lf 548869)) (node (lf 417827) (lf 9297915697060171284496) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1117012562409111604) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 972891875097378896) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3260753) (lf 9003001991155533185062) (lf 5033271307)) (node (lf 102816082665643) (lf 6862963500321660567580) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532684431) (lf 8855446081551400173658) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 6936777487219280986120) (lf 7584211023) (lf 7584211023))) (node (node (lf 936828446616682632) (lf 3416479) (lf 7674755362948341383224) (lf 936828446616682632)) (node (lf 1369119578441187344) (lf 1008898681950601256) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 119311307530389) (lf 1099000914021089292) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135043461982863572) (lf 6936804511016068513804) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118759605043336) (lf 1135001675037114412) (lf 9003002014245277368400) (lf 118759605043336)) (node (lf 66524279119913) (lf 9150512896649229615148) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 122606955888682) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 801722104780570644) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 729663413244969092) (lf 3326245) (lf 846766897147379748) (lf 729663413244969092)) (node (lf 1026913085091496068) (lf 7822203192758487072784) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436399625) (lf 9150666024534118629430) (lf 5436399625) (lf 5436399625)) (node (lf 2007269) (lf 990910671653404760) (lf 2007269) (lf 2007269))) (node (node (lf 24740957921293) (lf 3490139) (lf 7969930282029413957674) (lf 24740957921293)) (node (lf 7315234859) (lf 9150512887853136592924) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192721) (lf 1004384089891045384) (lf 62128917192721) (lf 62128917192721)) (node (lf 8657969261) (lf 8117414143935113560072) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161436819) (lf 774708755769425936) (lf 972878681830260792) (lf 14161436819)) (node (lf 1089971177395601554) (lf 8043735271623384268840) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443416725) (lf 1004421474092253204) (lf 16443416725) (lf 16443416725)) (node (lf 16577650871) (lf 9002857861673805905932) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 136347495333923) (lf 14698373275) (lf 14698373275)) (node (lf 94902964506261946789871642) (lf 9298167914032467279916) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839492374438441811996) (lf 1004406083345154104) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105591) (lf 8117414150532183326740) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1220741) (lf 3375413) (lf 8117540260117842952228) (lf 1220741)) (node (lf 8486322021408760414342) (lf 8265069165716397735952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 8043744299713359953998) (lf 14698537163) (lf 14698537163)) (node (lf 991335) (lf 7674476113383164837896) (lf 991335) (lf 991335))) (node (node (lf 10537246853) (lf 3162467) (lf 7969840214434912895026) (lf 10537246853)) (node (lf 59927477723149) (lf 9150593952646429409308) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 1004421473286946824) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 6567707499954620760076) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312389) (lf 774711497837576227) (lf 8117504244514963456060) (lf 10537312389)) (node (lf 31339638464533) (lf 9150666016837537234984) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 936838888822538276) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 6272631656766815633428) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 103914386186381) (lf 1008923975214694486) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504349) (lf 9150512897748741242926) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811344028) (lf 936852081955299388) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969249) (lf 8117513229723985657876) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 7674674288259443916838) (lf 13356032135)) (node (lf 335881) (lf 9150666003643397701648) (lf 335881) (lf 335881)) (node (lf 14832771213) (lf 9298140914424935563348) (lf 14832771213) (lf 14832771213)) (node (lf 16846250155) (lf 6789140484234552836104) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892968591) (lf 3178869) (lf 972875383295377458) (lf 13892968591)) (node (lf 131403384971407) (lf 9297933724652820332584) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970819895442) (lf 1004406080392364044) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 68727329169461) (lf 7674584201973245181964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 1134999476013858856) (lf 9002947965552190685254) (lf 14429642887)) (node (lf 93696104730989123407855654) (lf 1080958476085526572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930389) (lf 1004413778718703654) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727732084845) (lf 8117315071340380995604) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 778263) (lf 8043483056850111528976) (lf 778263) (lf 778263)) (node (lf 12684992669) (lf 1116994970222805044) (lf 12684992669) (lf 12684992669)) (node (lf 106390194929471083827036192) (lf 1098987168514957382) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3285391) (lf 747687705345048612) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3391773) (lf 7453313358275015016484) (lf 286739)) (node (lf 1466531) (lf 6862963493724590800912) (lf 1466531) (lf 1466531)) (node (lf 15302557828) (lf 1135030259721961524) (lf 15302557828) (lf 15302557828)) (node (lf 1892515) (lf 114356457824336) (lf 1892515) (lf 1892515))) (node (node (lf 10403029131) (lf 3277139) (lf 801734199408476202) (lf 10403029131)) (node (lf 129205167038635) (lf 8855211860285916020764) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125265038) (lf 9298239996915272777818) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 7453313342881852227592) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3359103) (lf 909828287046959160) (lf 1204243)) (node (lf 1369155862324903952) (lf 6863008542915004121128) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 16443416787) (lf 1004396185324437524) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 7748461250260765179916) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 927837191689322542) (lf 9003002015344788996178) (lf 6107144219)) (node (lf 1515703) (lf 8855392013067104190508) (lf 1515703) (lf 1515703)) (node (lf 68725987057755) (lf 1004406082942500914) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 7453313349478921994260) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 891802893421166628) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 9150368766067990708240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 729169) (lf 9150539925943575281722) (lf 729169) (lf 729169)) (node (lf 909415) (lf 1098997064119607384) (lf 909415) (lf 909415))) (node (node (lf 9887652997286160605188) (lf 3244381) (lf 972870985248866346) (lf 9887652997286160605188)) (node (lf 33538124898317) (lf 8855392004271011168284) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448465) (lf 801715506838388744) (lf 14027448465) (lf 14027448465)) (node (lf 925777) (lf 7969885227341442498568) (lf 925777) (lf 925777))) (node (node (lf 29139004465157) (lf 927831143100301328) (lf 1098979471933669432) (lf 29139004465157)) (node (lf 31339638579237) (lf 9298113868637915480104) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 122605479493652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131097) (lf 7748569336651822268428) (lf 8121131097) (lf 8121131097))) (node (node (lf 51129505521677) (lf 1080963977066709046) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399648939) (lf 819750793317351470) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 1004417078461595704) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 9002902902068126203924) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 9003001990056021557284) (lf 4764803079)) (node (lf 31338833174565) (lf 8855391997673941401616) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698504331) (lf 8855446074954330406990) (lf 14698504331) (lf 14698504331)) (node (lf 8121098281) (lf 6051198663690790535176) (lf 8121098281) (lf 8121098281))) (node (node (lf 1140973575) (lf 3342691) (lf 8117477217419641045042) (lf 1140973575)) (node (lf 846771849111306380) (lf 9298275991627431346204) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410953392339) (lf 122604674187272) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 7674512144379207122956) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 92362466721827) (lf 9002956967253887303740) (lf 954848892909928580)) (node (lf 64325524299813) (lf 6715398563727063498796) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288983) (lf 972867685841567780) (lf 6510288983) (lf 6510288983)) (node (lf 8389615723) (lf 7305649324896429572116) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730829) (lf 1080987066810892384) (lf 121508719730829) (lf 121508719730829)) (node (lf 33538661785629) (lf 9298113871936450363438) (lf 33538661785629) (lf 33538661785629)) (node (lf 778327) (lf 909835982755938374) (lf 778327) (lf 778327)) (node (lf 2105597) (lf 972858890620960788) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740061023700435124228) (lf 3547567) (lf 7969840207837843128358) (lf 9740061023700435124228)) (node (lf 101716168335497) (lf 756690502795198492) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 9150666041026793046100) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478765) (lf 7969732104954111623176) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361898509) (lf 3309941) (lf 1098976173398786098) (lf 44531361898509)) (node (lf 130853629116558) (lf 7600842277067709333544) (lf 130853629116558) (lf 130853629116558)) (node (lf 64327403610195) (lf 1004413776973873164) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434528969722038816768052) (lf 6567788564747913576460) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14563860629) (lf 837764099630121004) (lf 8117504252211544850506) (lf 14563860629)) (node (lf 101717107957927) (lf 7822239236948668891180) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454570708) (lf 1004421475300212774) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 70926889492573) (lf 6789167512429386874900) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1826971) (lf 9297861653864642740240) (lf 1826971) (lf 1826971)) (node (lf 1135011022429847708) (lf 1117005965339246644) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1153045214564942040) (lf 945866978798223434) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 6936741473815424745508) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 8117396144929766834212) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 8043555114444149587984) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023109831) (lf 9150422830154240180278) (lf 127008023109831) (lf 127008023109831)) (node (lf 1089999768121016482) (lf 972892974609006674) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 13624270987) (lf 3424597) (lf 7969822195638356869162) (lf 13624270987)) (node (lf 8633913991695816810658) (lf 8855220867485170778140) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965263) (lf 9298276029010826690656) (lf 7583965263) (lf 7583965263)) (node (lf 16040943791) (lf 8117396129536604045320) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3473791) (lf 8117504242315940200504) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 8264979106917989695528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007239381) (lf 1004411578487455764) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986667575) (lf 9002839847275296391180) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 1008901984982138926) (lf 1098997064119713880) (lf 10537361555)) (node (lf 16711622839) (lf 8855401020266358947884) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 936846585403932722) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 8117396136133673811988) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 7748569349845961801764) (lf 9463472261)) (node (lf 96218610196615) (lf 1080943082922737680) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477229061658427400) (lf 9150566947541339553850) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 7986798663) (lf 1098999263142862940) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246859) (lf 3318163) (lf 6936804531906789441586) (lf 10537246859)) (node (lf 3020201997) (lf 8265105201110486532124) (lf 3020201997) (lf 3020201997)) (node (lf 16174948497) (lf 1004411577682149384) (lf 16174948497) (lf 16174948497)) (node (lf 140753663541456) (lf 7674755336560062316552) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182981046450943836164) (lf 1116982327450206224) (lf 8117459208518689669180) (lf 10182981046450943836164)) (node (lf 33538661834773) (lf 9298122875837170237480) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748119) (lf 1004396186398179364) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 9002947933666353479692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569869) (lf 1135009371618508858) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816351084699) (lf 1080959575597154350) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 1004421476508172344) (lf 15101305045) (lf 15101305045)) (node (lf 1958111) (lf 909808495837659156) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 6789203551122010554406) (lf 9597689991)) (node (lf 335911) (lf 9150548910053085855760) (lf 335911) (lf 335911)) (node (lf 1712331) (lf 8043744303011894837332) (lf 1712331) (lf 1712331)) (node (lf 1925227) (lf 6936642379230459625480) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3178861) (lf 7969930286427460468786) (lf 9731956875)) (node (lf 846771849111306380) (lf 6862963506918730334248) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410819158163) (lf 1004384090159480844) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 666609717912698892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 837761900606865448) (lf 990895279363031100) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 8855220876281263800364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 90167202013220) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255135803) (lf 8117306064141126238228) (lf 8255135803) (lf 8255135803))) (node (node (lf 990895282651873420) (lf 1117024657037197347) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95509714816837451367415836) (lf 8855446057362144362542) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1827031) (lf 945864779774967878) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 1098959680724369428) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9731907717) (lf 3260747) (lf 9002902911963730853926) (lf 9731907717)) (node (lf 92919873962120) (lf 8043537106642709839900) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858300615) (lf 9150566962934502342742) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314408036) (lf 6789149491433807593480) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5435957261) (lf 3408249) (lf 8117414170323392626744) (lf 5435957261)) (node (lf 7583686701) (lf 9150368779262130241576) (lf 7583686701) (lf 7583686701)) (node (lf 64327135158293) (lf 1004418175020449804) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 6936741460621285212172) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12416360585) (lf 981879287706239020) (lf 7969939310119389642832) (lf 12416360585)) (node (lf 100617327796375) (lf 9297978762848117375020) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 1004411579963850794) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 765693307761541140) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122056126677134) (lf 6715371526736136437776) (lf 122056126677134) (lf 122056126677134)) (node (lf 17248526521) (lf 1080980466318344244) (lf 17248526521) (lf 17248526521)) (node (lf 876645) (lf 990902975072010314) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 765702103854563364) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 7453331372673524531236) (lf 1335431)) (node (lf 95119098552453) (lf 9297933711458680799248) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200121478) (lf 8265105215404137693238) (lf 126458200121478) (lf 126458200121478)) (node (lf 827429) (lf 115455969452114) (lf 827429) (lf 827429))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 846770195682263082) (lf 7453250302387237781643)) (node (lf 1417261) (lf 1134992876326256668) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 122610042732607) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 7453331357280361742344) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 94568939282476) (lf 8117513249515194957880) (lf 12013723795)) (node (lf 133603213631667) (lf 8265069178910537269288) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771093) (lf 1004417076045676564) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 7748479264659274694668) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 102265520603188) (lf 12550627475) (lf 12550627475)) (node (lf 16711622825) (lf 9150566939844758159404) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 122607492759602) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 7453331363877431509012) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 9002947946860493013028) (lf 10000375941)) (node (lf 100617059360903) (lf 9150404794865009737744) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 8043735292514105196622) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781959) (lf 5460866824533992112136) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940485) (lf 3473761) (lf 8117396152626348228658) (lf 9731940485)) (node (lf 7315234829) (lf 8855419025868775440412) (lf 7315234829) (lf 7315234829)) (node (lf 50033618231379) (lf 1004417075240370184) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 9002947931467330224136) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645553156100) (lf 783715955829489692) (lf 909830486070214716) (lf 10182981059645553156100)) (node (lf 64324987412501) (lf 9298140890235679752232) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191327264458147414166) (lf 891802892548751396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 990868891083964428) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663781805736230924) (lf 1080980466318344227) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126003273486385306) (lf 7822257252446690033710) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101304989) (lf 1099000916973879352) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 8117504222524730900500) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9002812839971183280166) (lf 11208351879)) (node (lf 335909) (lf 9298140877041540218896) (lf 335909) (lf 335909)) (node (lf 1663117) (lf 9298122900026426048596) (lf 1663117) (lf 1663117)) (node (lf 7315742763) (lf 9002677715489687502856) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3309933) (lf 7969939293626715226162) (lf 11745222795)) (node (lf 7449468971) (lf 8043555127638289121320) (lf 7449468971) (lf 7449468971)) (node (lf 133605092909203) (lf 1004396184787566604) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 6567779557548658819084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1761431) (lf 1080956280485314600) (lf 7748569368537659473990) (lf 1761431)) (node (lf 31339772796967) (lf 837764092583641132) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 1004400584578973734) (lf 14564384981) (lf 14564384981)) (node (lf 16846250203) (lf 6789149498030877360148) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 6198808649475800924176) (lf 778273) (lf 778273)) (node (lf 16980091067) (lf 9298239972726016966702) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095537232) (lf 990900776048754758) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3187075) (lf 7305658340891777351716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 756683911430455428) (lf 3440975) (lf 8117504232420335550502) (lf 756683911430455428)) (node (lf 1400875) (lf 9297915703657241051164) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 9298167937122211463254) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845590572) (lf 7674611221371986198536) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114908697059469) (lf 3187075) (lf 7969885253729721565240) (lf 114908697059469)) (node (lf 3020234769) (lf 927833887449972776) (lf 3020234769) (lf 3020234769)) (node (lf 64327672045589) (lf 1004423672578670604) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205973) (lf 7453286323483111211020) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101165137297544) (lf 1080958476085649452) (lf 8117540284307098763344) (lf 101165137297544)) (node (lf 1107986675685179542) (lf 9150422824656682041388) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 1004417077522071594) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852565098911132447113276) (lf 7305712375291212873748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1335331) (lf 7895963147455695224848) (lf 1335331) (lf 1335331)) (node (lf 2097340) (lf 1080981565829988404) (lf 2097340) (lf 2097340)) (node (lf 942187) (lf 1098989367538212938) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 7305712384087305895972) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p35980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2435586788e93001474a862b202a098c90c8619224e0ae48d488210fca1fdc909910b0c4e44a43b8912524761dc48928087015203cc8fb47458e921e9c3a25219805e489a909c0051d2a189c89486190c564054893826308ba117c22b91251e2244543b882c50d5246a433e9211a4522082905c263235121ce3b8867e905f00ac07980a88fbf1f9446d867a800b449c00292268433180c20e4005800a1f7c10c48298c021f9e46b88ff118d1f7e32e88728433189c00292112252186488580931e2200cc10c882f0fbe207490c923d067a42f210cc0052216024c788809d212e197c90882010102186414283a12416484c41040058c4e44a400286090c56405401e80270fce097c10c47e78d7e1b0488e812721790866315901504323e5401a86272252001491882010c32086c41187e711da20843f288db224e48e41d1c77109fe1bc210cc0050c12189c894862b202a48c401e8027021e449c10086190c0a046c85e86c12482490c40e87df10820c641d08219212e0a7441483a320d148ee2348f109053189c89480050c5640549188609007a009c08d90bd04021b0430c91272482490c40e87df023a447491d84f3224a231c20386350c02197422e910a874736dc17181168433086431590150c4e44a40028609246200f4013811b217a1b0430c91272482490c08e911d247613cc892827f08d20b4a10cc62b202a189c89480052462449c304803d004e046c85e810f04021b0430c9241248620743ef884106320e84414831706ba231c417811d223a101c30286031b6e0a6c84b865f0746180487a8635043241a47888249010a0b6c14148298c12181414f82ad1051490e1008db7247a3c4410b829f0586086487a52418c5648fe12f9014a47b080401982c5043948ee41088230fca1f9c46d88ed0de21dc491cd12508d2118c22e8f11222a442c91bc2c5246b1aa4919c65d0cf548c63048353067a3e5485e8039245f046c013522d8cbe0acc33d52218d56449a43cc19703ed20a614d90968433072408b80fd019500163158219105243d430486051b6e40540198f11000a425c165922d0535001610c901500b641a412991270406017487f863300960b7443c80049053016c83482030c4e44a430c862b202a094c1a7912710520b0c10b421980b641a49108218a45b016402b922b876607da914c8f311b5487e0e381f68433080c31391290c321824302862b202a449c129821904360a7c15682c3067a487c84b5221a442489e3159014a44b0b7484b5221a24e20a602e90ff0c66016c834881d0fbe20a4025820304a608cc1ae88c70806189c30c8425222a4884300865d08ae442a911c7730de1488600e91290c12181c36083272179487e14d90f5075e42f290ec25f2351486e08b8026a433080430c86090c0e180c6db91ff235208747ca824b04c6094c1a7804702363a548348329064e43d402d8377048a0ec4013921781be07da90ac72702d20df2903c08f240d484e3f288db2419482e30380230042189c3159129202a00cc10e833d065242f2439d1270c56405490886190c0602042028873222a1aa4905867b23ae110a908c2ad058a425c0488f10a417006c236846f083a43fa439d1270cba101431590150c4e44a430c8607010200849058f9508ca3c44162921108c644943b891dd11ae1f7c43984450ae215cc273911ca423449c32e84050c4e44a430c85230a22449488e87710ae647748eb8444a417482c907c4651e214836355867aa41700d489386272252020410082c523fe208423187e5224a1fdc0d980aca41321cc47f881ca40f0234902c16b03ed480e36987610651480627b8113027947fe3128353043947f639381690a8147ee09e91f99046201e4718806a3ef118c88a51f590e623fc3fa51f3836602ba8f8c4ad23df1a4435b51ed8d260bba720c7590b091aee35d82b9056e393235dce41057e39c2340c091019517ce2e985f28cfb1a042fb867c8d6b1ad43d486baa3bb197433f41178232045c0fb4005854e0012246c69d09191e562ec869d09211e4e3c987a50f2946d610791b4800f001c00091dca3d747240fb51e98bb212328f3d1c703ed479647f8872a3c7119481e51e191fe20ba002c0050002197c14148d38ee619fa42ec15f03ed1fbe3f7885c911f1f9c44747e38fc6234a421c7e71085477e31591cea3bb197422151db90ea23cc44651d98cfe475e43988ff11ad21e68ea82309057240441547eb8fd621e28eac82b120220c28e9c51d081d474647f8828906723cc41951cf841208a28e6c11d0a0e053a8e5c8bf1003239440051c982c6059c013416182ca058401351c782b6056401351c580ce091a8e1c3dd07fd470642f8911120546fe08d832680f301cc03c80268e1b0a2417647078e1a181c38351bd85720adc1508efaa377412415f8ee8a373414415f8eeca36f0afc152909ea36b046c3658326a36707ac0eb51b182ba06128d7c61d0e621ba28d6c1ed03ad46a61008218a34b082c306831f04910cb619691a5235240a419790caa34f1e9414683be865b469c1a2832d068240228d5c7a503360ef28d4c33306923ff28d2d1a5234f469c19c834f1ff5469e80d83352185469680590b7067a43ea8d1c7ab2343017c03181f6a33f1eac3d281a70b0946768ce85570a9a31d28cecc890a9231da8cdc03f029d) (ReplayFast.packedGroup 6 0xe8e31083a290e7188443949018baa4b5247fc5cd259923ee100927e91e7198492b48e58566497a461c7d90d6d22de2e69240914f00d48ff486f840247da10ac20104290a0e10282828bcb172c2f2436b87e60daa119c203046508be101822e8463080c1184443880a110a1b6c3f306d90d9e1f9836687530fc41d442e187ea0b8210dc2010435085e1008216843b080410e431b840e0c6a18cc2070631132620384c8898b101c26244cd880e1332263c407098d15ee2e6857a88e71744239486790de219a42ac86f10a907a646181e89133230c44c48139186204a441c8c3110521b646188a6802321b4008486b90da21aa413c86d104d1ff643687fc8fd322dc3f448b3916e22ca444c8b711111fee45b87fa912322dc448405591ca0152440c8e5110121c647288709073239441c489791f6225a425c8fb1095226e47d889a91db241c48248a3920e228a44ac9071129218648388609093241c42448c9922223223f6c9110fd9228648888a090fb244443e485f9222217a426c9111099238e47188ec9163238c458486991c621a242dc8e310b522be47988ae90eb23cc43a483f91e620fa3fbc8f30fed2216480888490b3240442c483d920220f240dc8ff10351f7647f87dc911723fc44547a3922e1e8a487c91b0f45233e48987a2919b24643d148cb922a1e8a464c90f0f4518064658600918f2324300481b918e180240cc8cf0c01205e466860083d3206c0f447f1903207a23f6c81703d101563f8805480231fb400847e98fd200423f0c7e100211f763ee8010901f07ec2e585e51176241c407818d037224143a9877b1172244442f833f07550e9e1f883a687570fc41d543ad87e20eb22bcc5cd0af114be2e7852e8a63173c29844758ba211d2220c405088111162028444887f101421f44cb880e132a2f1c5cb0bc5177e2e585de8bc3172c2f04e418baa3902956c7af25594aae10592aaa517175c945524f8c86493a93bc20924ed49e61049278a4c307f493052538daa494a91ec6232479086602e8218a407083c901523187e248c291dc5d52475089e10482268447082411144918bb2124214ac20d05290a661068298852f083414b45818baa16028dfc20f237d122e2ec848a89131764244448f8bb2123a123c20b048d090e10582428493082c124429b841a0a6a191c20f06450c9e10783268483082c12045458bae15122a1c5d70a8515062eb85408657083c1954325841e0c92194c20f06510a76106829c8a7b175c29e453f8bae14fa2f7c5d30bdd16262ea85888b0b17542c245838baa160a2c3c5d50b0d17b62e985ec8bd7174c2f545f18ba617c296dc39725b54a6e106929aa5f718a492a528384124a0a8fec5d723f948661079218a5f30bcc1808c1125ef1d245dc52f58216017c12252f39772036c0fb52f18482091c31e82eca5df04740a74809916e202409d52ed8c1a1c12975c2f917712276461889c90a323ec42852e980be07da973c6930d654b960cd81d0a5c7090412180130c06089a970d27b11dd4b7e033864308414b7607180df004d4b6e38e92d982ba0df28d3c1a3234d47b606d91eca5af06340dc52d5834a035c0fb52d38f8a155c2cd8e5b25a307ec967c8c5037220564378814a59b06543ab84bf0af14b2e3ad83ba8bcf172c2f352c98aae153459852c7807a103a962c5d70ba615ba961c68f0d1a185a960c15d06f14afe45e88f991f623e272dc5cb03f6166c2f14e3fa57e396c0da81b71c7d396e72d81b11c954afe72b8e4503663a9a95ec62b24e14aee36a812709c94ae60f5817e906b21b441a52b783e605fa95ac1eb03a94ace08e84e6a5634a9c95552af9aaa35342768d50a55b1ea43c852ab80b6091a954c5d50bae1382953c6410c7a1ee218bc207062d4a9608e84e4a5471f3c1fe47f3916e1fca950c15d06fd4a7e3ad83bea53b066c0eb529b8cd2027414d52998f7a1b843bd4229841218a411451b7857646da94bc2eb0d361a5c30b4285840a02141425295973e2b040538a5ca5271f6c200529181ee03e4721528f84ae39e2946c7bf0ef54a2e0af8540a51307ac0c0528784120b3493b528583d60612941c62b0092089a940c6290e0949fe089803506a613dc8ff927da3f204ea93dc8b7101149e60208222a4ef010411452758f1649ce28b8706901721b44055271809208923b1c60b0c1a1d8a8e2c643238949be09981b8a4db155c2f1526b8f9e1e42934c7db07fd499e06d8108a4cb0fac931c7cf07fd49862e587c7094e179292fc085105d234e31088d2a4bb478440e525b8bb2175c21052598fb617ca92bc08b0505210647f8840a4ab08240228226a4a7049c274436987e60da2928c06101ce1082927c36f23890c86013816106420df2926c041044921e62eb91c910f2009a41bc911106d492e45d9249920e203a923c15f0309491606d810a844b08241124245841609128e2c20b2389490e3ea8391080149060c7857a891b1764073848ca4771d7426a85849183230c460521b807e486a91cc15d071e0612918c757032a0eaa2ddc5d30b7617ba913c5d50ec21ee290cc6d5024e0c9a909c0db02091c6636286170e321c223f3c6010fce19fa8fbc61f0435236e04c860f0c160a743f2c19f004d1d2634986b6800b001474a862b202a098c90c921322161864893865d057246a441087e511b6)) (q (ReplayFast.packedGroup 6 0xffc14387a50f520efc0f6931aa6bf1d4c1d6535d83164d6e1cc83f8a6b3189c207485d8bae217297ec7d725f94d5e0a38141004d14be26b80268317062c4d3852ea6ab220c46648cb9196226e44d8530a657158c9234c07819a078c9954c01833a4d120c5cc11180e062c1f38b690a5e030c17b8c00980f30446038a38a6a7133c9454c0783160f9c60353518f4a1ea42c385852536135c9a4d2dd05d90536063814d03a54c163e3930524c14cc621c8472a5e71f342de92f2982b12dc35a418b8a5e062c97b4c0d85d20bbc34b829a83171f3c0c54c0786062da25f3c1f102fd2a763e59330935705841bf436581aa11d20c5cc15153a14bc9a48c0d06ca2da41f7818b1822269e3ec92f690af1d842c4418b89420f0c2ce8303147219cc3e081fb0bca22f445d885111da1df43c0879d0e9e1d443a68c0705ee17540d38bb901b607dc0a8861d0a5e26ac4d386451036215c0c582ef17c71ea497b418b8a5e092c115823517c60e2c1b540bd831606e2059c0bd0166009a1b2c365153a30549a48be718194c3e38b81570a612f9e608829f0b3a1f040fd83c31356269c3ec83db17ce4c3c344c753031a0fc42ce87c103f6172c45c88bb10be492447683ad075606e40dd877d0ef62454042865f0d82044433d88d723c2210440d8283062e1c5434488c886cb2a7460a934906ca3032600cbb901b61a1603e810486cb0a7c29783db17ce0d943428a39018a01f4086468587b62f9c3a9818d07e216743e081fb0b9614bc1e189ab134e498445c88bb1802217c92488ed043e08841d683ab03721df494689150cbe1b04088868511ce4d3e3778bef89d6103a1b2c753031a0fc42ce87c103f6172c29783c30926179445c88bb10be492447683ad075606e40dd877d251a2454042865f06221b04018811117de28e41cc80ed0d4a1fb4464815106ca1c3c1be8be28d0b210440d83170e2a1a144644bef9356269c07584af01522fbc3fa86871082206c4648715062d4d3625986b4a64310e43439320a69314bc996c7db25ed4c7e00b8326a6370a1c17652f7873210028f9c77d13532054486452f8a5e2c2c4d4931f14712fe614e82d2918707c40c0452fa65a14bc58583e716d247cc58580c316d2499c98d452fa692230c6068c150f822a740fd859d0bca4cb45fc87d90a5e084460092f716d14d2e02d8244a6932fe43ec88c3181a47c424a8beea68f4c142f2532d89262fe43ec852f0422230c6068c150f822c2c9a38a3903fa0bfc5b483e7153a16749965347896e2fe2998c4b325d5230e46184b317f14bae2de85f091872fe43eb852f04222fe458592f716d2230c3a492eb14714bde58582f325ed230e1ed9331018a230c3a480d705a61a3414e4bf997f2304458583e706022da297fc19d0b0d2fe69a48c0d153a07ec5fc87a90f76304458587cf182a167425085e5268e19cc17d8b691772300416482ed01b64bfa9a4c7db17f14d1e1e188bb11da1df43a98be706020f6c5b4532f90da242a5fccb0b18222fe49975345888e161a9a1c623058a48f49a0d2110cfd4c9e0fd9326a65f3044297821116164cbc60a533f8292074a99ec44b013d4cee223848ca67305f42005337888e4cd60d387610b0d4cce06e9331818a0422997c7bf060a0c0417d8a3916d22ee406d80c507ce042454e8493096a30342ce81fb265b30042f2532b875a09fc176532981b60bb2991c03b044d4c76380878c8a5f14bc585932326394c9e9309325a49606ea991c52f263f2c2c5fc8c11096e4c7a990c0d308e54c7e5858bf90d6a304298eca3913530bfc4d4530b8b164bce25a85f097f30c044d4c3e916d114be4d4858b0a5e305458592f3181a16642c78bf9180e06740a481d30186032451c82ff16d14bce4d4858b16164c2c2f849a98a5e0f9c5b48b0b135247ce17f8a38935314bc200838f07ce26a498e807116d22c2c8f983010482304425b926693530f9c5b48b0b1352071c05d81cf0162471c93c8d5505e64bca98ecb691616484c98dc2f317714c66966807ea62f063c3a884bf0af14c562d484e08a5f14bc20053138d260bb2988c69d05d94c3e2f28493261d14be54e8c150a5e162c2ce859f181a2fe497cc5690bdd14be941852ea3ff21f423a452f953a14bc6068c15161647fc98892f916d14c460fd87c118021794987c4a1092a30448f78beea3ff07ec60a87c11616124c2f28c0116d20bfc1808a39096e3042600c8bb249222e442f83c307b62f9c0c68753075a06ec13f80a105a514be297889f261e28e425a85f302fa043244fc2cd24f114be1c78be307062c2c988930b0be6151c0be817b0ac630042b481570e2e2c2c3838bf923fe14bc44f885504ae0daa988cb0b00d609540368a39096a49142f9810b0ac6037406c8c0117de106c12084131fbd4c3e58582f9060a2ee49738c10a61b12d42f9530b896a12cc980530991da233a983c1f103094c163be930391da22ea980cc1125ff0c1451c52fd8b7e17c2978c83510314b560a18182a59b015c02c81f6a5631fa440b527f83d22332936c0b7004d497e3a888b6a4af00ec11152418f8216742f151ff9c9e13dc73951f78d260baa8f9c2f306020bfc5dc8c1123da28e248dc8671189246609386d50651245e009801d029d24563bd86210ef9244e10592f09223082c95849078f8a49b2482c03123e5) (ReplayFast.packedGroup 6 0x16a42db8c8d18de49bc40688a111fe158c64040898326022456589ed15424dec1818a908113064c044818b101e299c45b8981145d2a9e1ed8a1c93030bdc94a8a1c916f299c2ce81fb0f824dec50e8673116e292c24d9363117623b43be87810ea21b9c52e8a510b5a461245bd33b091a297421c8751116e4cbc3be480f83260224407830313020bf49ca8b5893034dec4c0830307322a8e1828ae493034dec2ce9261117221f445e88970606129c0c584010f4a26043cf8751173e069c99d8b8701a611cc21c85870b1216b425e8b910dce04cc2aa85009303167493088bb11da22e443e8303094e1f040c5877b0dce2e444c08b9f034e4cec2d69321170d260693088bb2492129c0fd818f03720d2c1a99011081610248e7480f8b3a07ec0c980890316128c9b188bb117e4924400880f13022ea2407c0a7037e06ec17f80ed025604cc0c78b4701f631bc646806b0b5a0e6497b919f030e445c282834b230d19c601f80ca832702240c941e38b3a203a0c9c7c10316078c56589ed15461d4c0c9858b0b32163c5588ac10ce22a8617e8a988ce307f42538aa303164cec55380d30d0e19c41c78aa1062630cc0c4923b064a431418283f725ee29f2619c3f10b960eac43288611182233c2f3870f0a8e4c12338d33b154e1a1c0698aa307e207f425385cb031610043d387a518662a8418986711172179c2a39305031216142c384cf08722ae4239871726a94c161f883ab10ca220c0f4847502a2055c2088543157130ce20087a90f4e4e44614c30514f9064e253819283c71f040c5859d03c6299c52284a1101d078e2ce87c10316078c61e84a3101d305e1f8885f0fda0eac0a889b586220df24d9c3ad116e21b443241e38b3a1f040c584a7101e0c1458d83990b3a1f040c584a7101e0bf45e283051636498445d924903f61d9420087a70f524e4460b81e30e0e30bc37381330aaa06fc7e1918301e205e475f41e38b3a498445d924903f630a40c588ed26ee02f43e084a7101e078c3a88c370b5a2516355918483c713ac1f9859d24c222ec47688b9114226cc4da84a70f82172c9828915119219b438a87170c0230cc44784c903c630dc0c7857883c716b426791788113062c0448acb13da0bf41818a9915224e0c4f68acb05fa0c1453e8493032616642c78ab115820e6454c85db03c610024a1c1ed0b0d19c642f887d075611cc0c484390b0d064e3a983f1060a29f40fe830305fa25144a187c10b9617946149305117222ec46486710cda217c476937703260e3455083130e2a0ea4463883327120eaa0c9c70f153225144a1840127161ea41d583a92722064c1418aa110661c54463408989261f042ed818b03f616749b1880f117623b40448a67148a4a5450e86730efa1e043a886e714ba29442d69337a66e12ea94ac3db07f20efc51782fb130b0e645024089892607ec9b188bb24921f040c5859d101e176c0448c3d13022ea417f80a705ea2d1c0df81bb17ba04cc0c78c6f191a078c97b498187b60fe41df8bdd05f20e645a3408983161674614830305fa0c140fd849326c622ec92480ed01124e545728b5907320c0c24981fb26c622ec92488bd112e167420087a513022e44373813324de15540df85010312063c94a84bd272e467a4c0c3030f4e1ea49c88b750f4a124c0fd9363117221f44c0898507e60c0c0fd936311721f042e588c90e2e157c5cc539585fa0c141ed83f9077e4cc61cc8af698531e7c352930493030c0c3d387a927222dd43d2849303f64d8c45c887d130226163a88b9f034e16b49c6858726622e1a4c0c3f3060626144c0859d03f64d8c45d88ed26ee492405e88bf100222e43e085cb260a2454464866d0e2a1c5c40c8b99185203ec035924698530fcc05180a5002205543f68189031e4a542d684cf0b09022618284930f8216744078b1b0732124c3e0859d101e0c1458d81fb26c622ec92480ed011210020f1d38d097503b60f180ed0375022624987c10b3a203c17e8bc5136626d40fd9363117623b49bb9249117221f49ca879f0e9e1d4461b86ab0f021b9c3728c2f271a30a423993990112028c0dd538d8b5a1ea43d280e7088e0bbc2488581047208dc9c6539988ea11cc319935d08894e5e22c8588a72b16749c9c6ab26094e4611a82ef03e20dfa9c7c64300ce107a9c6c4cf083d4e2e1888313154208d41bd538983260a0a9c1caa326f70f6c1df531181ce4c429bbc6dd0e9a4a3205ec12d01794d1634e84ba9823124c35a4bb980724b340134b69a606178a585c1ed021528e63ac9344831728e49bb818b26d20fe41ff938318221ea45b4830105ee2c2c5dc80db26f649129c3c527081d4e163149270a7030a349c053839472031451c9377021a062c93393691772304417d807d1615228e45188baa6ef28e425b9376a7030c74013535f831a4d7a9bfc1970332009a9bec19f03ed4dde9bb8c10a6f709bc177537984220b629afc3cd26bd4dde0c583f907321944585537580e2009a9b9c19d03ad0dde1bb8326a6434c842c353718f4e1eb43c8536f8ffa23829b6c71f0f714dae34584728d9f1b3c3dc53698fb20ffa9b3c04504514d9602291cea6c31f8c40f535d8fd6205a980c1f926c61a261e6868894734d7451c936126014d8e2ce87c10bc94d8658582f917724c6e3ec92e6a6034d749808b0a877f))) (q (q (ReplayFast.packedGroup 6 0x1f044f64c0782360c8a3ccc0c9185e307418987990b16163c0eb819d18c91e663cc92610b6622e4632885f24612ac60b48542954f16643a98aa195424a32551c18b07f24a4c20083e70f7627b41818ba517222dfc37385990ea61dec550d30324c127b66498c3d18de07f43a986e70b321dec48588c1094617924edc15f0a852746182830315c926ce2f185bba6061dea066c0cd0fb615a42dd49858b9e0fc438b831306d2051642a890e819b03345318a67028a274450e8301130914be3e093468113124c24d80891495053618990c8828b062c1fc83dd148a1d4c1f38a1d0ce610043e089370b860bdc1808a2f140a23fc51f8313028a217c481877d0b1e26cc52e4145948a24dc2e19231075629740c4814c819b03340a283030a5d028e05184cf0f5a16124e8c5c307ce203e064814903b105160a283f907ce203c4e849d581ce0bba407c40107f20f741f3858f0606203a4d9c19d029b05349a8480f8b86260c5cf819d029a4d440cac2fd16b105162e1818b032a2754181880f13662e9461d8c2501920c4c0ec90c9028a0c8a4eac3e713a30c0c5d2419583160c0c29781948f33032494e81d7033a1e649c9452f8b8605241cc852f03b20c140648ae48a5f0f9c5514195a4c222e443e885f0606129c0fe85cb07f210041f383dd0f4e1ea45bf87530a5e2e7c0ca923106262dd417e8c17180e2d62297c9830f4a170c0ce8c010b0e05349a88b8708722d64069936a819b170c4ec8c930f8207f40a489d113b6151c25185e7117222ec45f885f11da2004297858f191a17540ce933f03ee028406480cd175203ec17f806b168e0e640bf452f8292170c297839913aa2d1a297c9d913a205242e183f9080205fc1f383dd0f4a1eac5d48c3d0ea61df44f68c8d033a21b42c2814d259a14ba4f6c195054e0eb24edc9d913a205240c18399168e170c4eac9d507ce275e17f8ba893ab076417f80c9175127462e181eb02b6056499f814d24d9260638b83688147133c2c18541089e4722044c48d25364c42036c08900da2b1c56589ed0fb64bdc614406d81121d940c5806d14c6299c93487db080221fc3838a510b3e1b9c09980a314ba16a444d817b0bdd028e1c18751251a242442592f7071e0d5c1ad8a05147e0c4c1098aa7148901b604480a300d921b622781a50b0d1ffe3ff8185030e052c8e347ff80ea01ec38ad1c725aa009a052c4470e29028e0c580a501461ffc949886d0b3e0c144c0486d8fb64a4c3b2870703160c1443685ef02f6226c4c0c3991659226e37381331fa921b6181830509564a4c934818b0b520e3c1cc8b3d162a25844b28b2315ca21b41ed8b1a8fff07e4635859f101e1ffa051c0a310ff1f6c45b40ed913621fa051c0a50146162c2cb8c89266e028c2cb8c89014a1efc61d8753031607e461d818d01d924560ab871724fd03b64e9849305fa0c0c4d98bd9174a309448a8c5101a61a1c4c040a3814a203c25d8c3b0316028c0768c88922b111c2ec931101ce1a7414482ef0922019c321840b083e009c8e486a5834207da076c30505fa2d0c5ec938d25ed028e2e6875313aa27443df81f913663094189923110ca217c409890301da1df435280a2814b02942c5859f122a31ac4e2c7db0be1245618a880f014a165c18a8c890f7e07e40c58c3b031a1d4c252891518a2034c3438981184a26ce18282fd168623fc5ec49818ba20fc418983ab10ca218444181e9119e11d40a881570e1e104463e855f0a85245699d82fd17b11c563d287a9082b161c0c9c1ed23d102960c584a5014a203c93492930fb649642f8831507b649d40bd85a9122a31945c887510325029625281f90eca062c05287070ffe4a4c3ed92590be216a43cc841502f624544e289c318863194617886d0e29245637381331f851e663a98751186d1c561c78c1c882b07e40c5830505fa1c5420a93308e2b0e6458d40a5862a27444ea8c3b0ea60bf45ec879918a2174406986870146309447f83051685028e3a9818d07e21efc0fc83130756219442f8861102607a448188cf017a06ec0aa93770efa245438a80a3014a0044336881891ff0e3420087a70f524e42436c68701a617443a9818d07e21efc0fc83132462219442f886110da204c0f48903119e15ec05e81bb02aa4ddc48a8715087610f405292b08327029c33987bf03f2064c3be818f121631944098133037d064e3df81f90ce6029c0c94811935206ea407c2fd06062f649bd8ba4882b0634988841504fe31941d6926f102621923ffcc6b18761b9c099818d0ea606e44d4928c8f334cec6448415831a4c44246827f087226ca18ac7db0b6e17c20c9d1f3037501b60fc80890316324c94987db24d2064c1ed8ba9014e0c5424984ab18a6034c20a87db03f20e645a3806d01f61ffc92481bb037e063c0998c8d18de16a497c431597524a4c1c187db031617c42c585a90b6e3234637818f0ea21b9c099926f1022204c425890b06b60ae43bf419387061f6c0fc8765031630f41f7829f0326203c2558c5301a60c5420ac58b0b3e17bc2b48c6e862b1d4c0c689d713b622dc63786e7026649bc408880d1026212c42f887d12160d6c1ab83ad0efe1dec31183150cbe19ec3cc88d708ea105440d48b78b6e4be2407c7db031649642f892750b6e31bc373813302f63f0a0c9c18d0fb6124c92c85f10b16) (ReplayFast.packedGroup 6 0x1002a46c5d70baa163c2cc8c5698f3175c2ea8c5f0b1a31e2430c7b70f561aca3abc75710c22a8aa45c11d09d1521e2eb85d5290d522636492a8a90f0474271548586a6086aa41cceb25be3372a40c05d083551fe3e087809557163c55552fd89664bf2a3ec39d080151ee105820904e951e62e585990dbe241ca3bd2bf0e6d51d628792c6a8e70e4c1bf547187420a6aa37c053046151b616288a69ca7394c19e833f1c9d394e72983531cc951762ff84caa7f3021c32e93f88fe30b04a2e405580aa1fc2a35d1fb2479202e43d880b026d51a646f9467a4f604daa32c7b30d61518e1a782c1043951861d7829aa8bf1834123545d869a06c48fd821ca8b70a643058244a6c34d848d453c7a78e19e2a2cc0870151515e0ba81f68887021c32e8442a4470d4491181b111de49ec90042858cbe0acc142545586de091a52ec63514b9514e41587e0a8a30dbc193544f858a23ea93ed27d2479469639391a4a3b3021c32e91d90885511e08a83350632511c10e482d84620c2c41f882ca89b15c4222544b89d604eaa24c6250d82086c18b944790822072a22c73d24e9510e08a86c309950206040829ca883197c33f543f91c62372a1ec573099550ee8e88230a8731bbc970813ca86f197c33d543580420c8a911c4f70d7e488aa19c2dd061150c639886eea85f0b148d4542d8cbe21caa15c0870ae61112a14c217284f484433d54258fea479422152e384164b8aa11c6c909c95086294840ea7f71ddc9fd541f8692086aa0ec7e30ca9506e3a094198e62062aa0bc6110e095056364811d0a261392a09d3610ca9504619283230c1a0074124540f810a02a2a06c669013a0a72a01c02f2805502e9db83a2a813197c40d54078cc2110aa02c26b24a9500630e833f2801500e312833d04354f2e088833b2795500636093eaa7ff190c0338248a7fb00d41a393caa7f7188c10e921123b94fe640e8825104247943fd9229088602a424f867aa7ef021c9f453f58d5219ea9f9c53327e3017420f53ef8116198422253ed810e02b29f5c72f09fa1bba9f4c8250ff602b2375c82311c61baa195c1270daa0caa9f3d3d301514f9602493e38c56103a9f0c049081d4f7e09d92e10ddd4f7630d920ca7b721cc9ecd36f01594f5e04280aca7ab03c405453d38fee20829e8c04727794f3e397818aa79b024414a53c9903e1f8c41092290c3e0ae435593c8a79704ec8fc886ea79319ec9e3c5fb0ca94f1601a93baa54b14cc95253c38aa61b0c08a84c8a783189c28d92c6a77f00e428f9358a77b189c9c353bba4fa086a9dcc21d0dde4ede4718822a76b011c20753b38a8e06029d8c627258d4ebe01d93ad8c52089a9d5c05b04814ea61f887531191137e306841d09bd1b4e106820b05d5137e26f85448d9f1b4c36753a78e260c4c1c283668efb1d4c3be53a59f22446c1a990108e1b009c96e870ca74700d410a53a18fae12e42f8539f82be17bc3d38542a73b12e49cdc7d70be54e664478600a72f057c0c053958f4e1ecc35953938b1e1d443e081fb26c60f4c2dd488183fa034c44085e6a723069c3b0858493671f044d9538d81ae036401341978332065c9bac07726e94bae3e692eaa53f06343a983aa87c70f8c94f538b8fa616dc2f7538987ce0ffa9c1c1fd0946179a9bbc71702ae0daa9b5c39b266d4d562ce81baa6a3214443148cf896a4912430c861119d4d1e4138818a67b1674597533ba6061e0299bc7d508014cc6133825f1ccd4cbe0908026a64b14142a2521b8122083490d532183f6063c2c89305a64a178a96ac2bf05723b8294acf15056e4062946c72f0e6a44ba93fc64d168149b60da81b71da52a2e5458ba10b222a4a545c58f0b3a2a2a918c64d169532162ad854f18ee163c64251bba3760ae415b8f3aa3e719cc3c051a582d21512297c7510a5d467e8dc82b9056a456a864c7110e6d0486092812103ed314e267853c98a3066c0fb4c438ad2103a61dc7a50d6d0dde8d283769497292c6498a67093a314a525ca4b094e127c6284a4b94c6126c5254c378d3a039c2474c3381c24cf24c0c157130130be14c809501220422614c6cb0e1130960ab871703d2214c1b44c1d81c608fc1774c178286052c0134aa7806e032a550c4cf0a8127b64f681a106452976026823293ab1a744ea49eda43227b41924a578c0e4a1a522c667053528fe3a8877c81130d2c19f836880db022403649ed8da61612484c599154122062398799910222fa066c3790e420ca2044c76503160334383879914ce29443df86e701120f740cd91c323560fe493483110706298c2cc91590b6629743a8877b12120e644258a0506ae0c040958a1d01920742044c7bf148a1d4c0448a630fb616fc94985f10bde0e0c1c784ab0ac628fc52589ed14ad022652287530dce1efc2cc877b1206217c04483e707f245641c785b3147e2974551c313246102265228753143a19cc17b8301145e281404488ff0a5e28fc0ed89d786260eaa3ccc765019a1c1c0c5879907ba0fe41cc8aa313a20f741fc819b01924dec0e8817713ad2a8e5a382ff05f22ea49bd8bdc93af275c3738f2701e23aaa4ebc2fd17991e660668aa307321e6493483e713a2275a4f6c687130b055c4c249d793ae2d1a3cccaa307320e3c0c589ed13a20f9c3cc86e7060a2d0c5538b1a8f331e6463549ed9926)) (q (ReplayFast.packedGroup 6 0x115c6a493f511be1fec47293be949753f4525804aa70f1dc43744d818d7e1f9a525d49d01421edc0fa87ab0f6a18ac9c395030a46147439f8a4b1b1238c46c094d7280a495417686b31aea09c435582dd19a604140788a2c9b0338e422b87b70f56174c3588e150d5217746494a4b8f6a4e1c3d595030a3a1cfc3d885230f1a52742e98a4b1b0a36043b8872f192e115c2ee8d7e94974e1ca8185230a3a18aca5280a114961cbca828e1894971ed49c387ab0a3a1cfc3d885230f1a1edc359845703ea174c2ec8109149638343b886ab1931541635f84070cbe0acc102861b0e5e535c71494050ee235bc31a87e6aa0718ac022840ea70f18ac0229386905b0b7441654fd809653f4697550184964a0aa7fc6bf0ddd53f6a488de5085a10a466781791c5920be4178a8ea9f3323ca7bc59119294f8633e92112479483616282ab1b0d20be2e985d5174616445ce467f8096527410880a105a61edc3d586b3243a208491488250ff60adc019861f08ba19fc6c3940f01ee115c708467f8ba61754355920d0cfa2e8c5ce865f0b1e3612025c04b27c220bc01982b7243a20943fd867f1bfa021c05480f729d3118c708467f8c3e00cc15b921d0a46207c3f1825f0d5619fc3b494e91c02195439794a71be919fe32e80870a4619faa7ac827243b00cc30f82b7243920be02593e1105e00ac3db87ab0d6653d428c94f71ab253e466754f7a9b600ac3db87ab0d6653d428c94fd29ee4efe65593bf294d53de01580a103ea18ac23192c7021253dc65f54fd9a9a330ca7cc62b258d53d6015802929b653d4a7c8cc32952118c6ec84251c0953e605081f50a4653e4231810929ee3822a7cc02b0a4653e465594fba95210a46a054f980524f8aa7bc6a901ee53962eb85d529c953d66ac852327c520be02593e129b61edc3d587b5105e53d436c86b31c4253dc716873f0e5e13bc291846318de1abc70854f78a32529aa7ac04b27c220bc3d58e3d29320ffa417c7b70f561acc02593e129b653d415f882f1be21aac23180a103ea175c2ea8ded021203dca72482f808e536c23193e3105d53d6025852327c153ce30d8e15291648d4a78c46f29df235ca71d1e5088520be30d87b70f5635243589235105e538c46b91e5088611bca76d4a91a8119fe2e985d5104a20843fd9229015a19fca75c1ab0eca171aa74c52529d232ec01c9358a9d310cc2318deca9cf18d4026825b046153965278a5b097e2952417c0870c3648d49b7882ea9c7186c2e985d71976330c65f80870cba1aa491a88d711be47943fd8443088a516424e8c69097e31eaa70c61f2415537e30f91a8a93307342e985d50a4a5262a6ec17b1a75536e2869486a9a718d431994cf9a6a4b7c6a053e18096118ca67404ba7c2012c69594d31a3534362eb85d90c6a18cc68692df1a2d534e69994d31a4e536621a8429194e52a468b54d38c3a327c69186bf09e6536468b863329a553662eb85d9083218b4a69c62f0cba34baa67cd1f084a345ca548433194d327e2eb85d50edb140ca594153802e103a025d3e10096534ca67876d294a1eac3da873f02a6529464f8573086a10a4a6accc32952376264fc5d30bae175464489cd8a9e31da0a9c5c90baa327c7188e190ae62734a6d8152a99f012c9f094d3294a5354a6794d90c3a1cbc70c86bf09d6537ca68863529b9537e31994dd8c5e536e32e8e2ca9b3174c2eb85d51c6238942b9855b0aa631d2a67c5d30bae1754a6c8e311c4a13b4a6754d98f621eac2ea872f1c3213cc2b9878d296e38b2a6bd4d70e621cbc6db54d79c621cd46df54d58e56174c2eb851d0add534ea69876d1be9534e21a8429119732eca548dd08edb1474a5347698bae176431a86331ace4b7c6e8462f8ae61014a1588770fd6223c40b800f0995054e27985730d7e1874202942b10ee1fac471888f102e1ba426284cb0c5e18c431987690eda054c46554d18bae17646b792df1bb9533e2b98c610aa2315aa45c5d70bb235d496f8de89387175c2ea948a80974f84025851d1c5210d421484c3999652a46f0404b809600a401993e31aa9012e71c94871c3a1afca66861d1bf2021c20287ab0bae1ed42ea8e350cba529c39f8e2909de1cbc62e8c651386130c296881900960042a53c7ab0f6a529aa66c5d70bb218d431994a39ae24b7c6f053e1a946532c9f0404b9bc2012c2eb85d90835532e31393b4a7c352246958d1b1a46532c69782c50c4e4f8468554af8c4e4b1ca5754cb9a5e186c32e942b23ca235c90654a38a4e34ac68d94a31a5d532630f80330439510e2b99442a947528c2878d22a9471974a1591e511ae189ca64829f058a528c68554c98cba4f72a63c6cb298b046c19454c386de46d2a60c271264552fe01d91ce956b1afc9709200954b15cc5528413156952f615993d6a977141ca4354b9859a49da92dc05d24b552de3b88c66a96b19742b9843ea967138c95480170c0e103aa58c50f291152ae96394ab295f4adca56c73d258952ae313851b276952a62eb85d92901529e0bd8741258952962889486a94701248e754a18a064b1aa16c2b32859527e2e985d51566319c2c88c6ca93b17542ec949b813a19a422a54998f16171aa4bc6cb0651525600d80caa4ef18a493b54938bae175492954918bae17542ec84190836182c00d8454a5c34b84378548f8f56) (q (ReplayFast.packedGroup 6 0x522a3b6cd5f02220d746b2861f067600d412f821b28922074412948b108249ec64e86c307121da6a2594888c5b2d0424a8b20839718b431a86330ed2536492d81cb14961db442d8dd902ee50223b6c62d0c6a18cc3b494d924b6072c5258d6328121db468785272915072e31a86330ed253640e5862d1aca2114695826d26465424303948b06960d4419f94091b22216a422c33b068e216c4229408aa1309b49d74dd983960cbc1988dd8a9a700741934d918f6e07d46b28dc106de0c9c192801d075e0bb41244769886a1da242dc5d70bb2216a3b4c6330c6a534403586330c6a18b4a41876928121db4a45851b29a6343e0e586330c6a012c1178a4b255e34ac19783411b22343c6e0476d83960d241a58dd88ed353343169483039618cc31a876d2916146c39e86270e121b2c6c8833b0ed11db60e586330c6a0d4c3b4d50b1a55072e319863503961da4a68817d29b2533431986352a12522c3b494d10bea175c2ea802d2a1a34aca81882524f6543c3b68388aa1f044c27b813aaa1b18d431981cb0c5a520ca85d5071ac92ad60da87751569542631986350ed253440e594ad8a3652b2a83c26b2505540e131821aa9b7522ca448388993b0d741b78d9102220c5a64dc5d70bb2327496f8c9aa99b05ec52553cfa76e086a6ecc22f1a551da631986350ed2522c2a393ce9ac752a46b2884584de016ca2a47698c6618d43b494b107111da63b488450c6a18cc21a94d8908b072c31986350bfa18b4a548d651a5e09bc02d945506ba4a0c6c88d2b022a0c5c422927b1a1a357e0bb8a4a9a1b00d409d4cb79b824b7c6b14791a45219da3b4c6330c6a1e443b4948a8f2318cc31a84ef09f213f41c494cd29b6292a3b4c4eb0c6618d4a44838909e213b402594cd08d24aba0e5c6330c6a072ca68879100964abc65b83890ed213b468647698c6a18cc65b838928121e441178d2b04c2292c02592af007e17d42fe845f0ed24ef4a45950311ce23c444588270436000c26585731a1b11a4a664cb78f225294525485b9b224b7c6af479183e6072c095818283973434a6981ca8713175c2ec8d6d25be37620e5d5070c6a18cca048d0d29b209a465b85f50f621eac025822f14964abc695811b236a147c01f802f06ba053c10d81c90396208c42d83890e561e4438355078c6a18cca0487ab0f6a53f6a0d948aa9a704ac95b4d0d996e524c31994a91bb205e468694fd29a6044c31a9409027649ec47795032916541628d92c4aa0717d42fe9430a58b1eac3da92c4a9fb18cc31a84eb09ee4ec4a4554d3a9a600d469554d3805218d431994a91aca016c117826d00624abc95e80c500fd32de31a86330c5a07cc3da837d29a63434a818d6529fa00d40168d2b196e09b495555038c5a520aa7ed4d31a1a07cc3da837d0c6618d431687ab256e52a46b28d912556092c1368d2b279613ac962d2c527621d02a69c6350c6618b4095804b255e05e4a6c94830866534aa6cc5d70bb232dc96f8caca9a711946ea53cf8db218cc31a87ab0f6a1cfc9e794d0a907175c2ec8418a813175c2ec8da925be358297dc26328054abe2eb85d9290534be13792aa9a57175c2ec94d29a3f024414c4d0f823607248cd4cdf9c1210946ee4c4d987e16646264cd78a5a31da5eac513290d292e697804b19ae292c22f8d1a94972f546998a4b19be08bc685861f040234340258cd7080a231c914846908ca34ac68f87710d5219da5eac04b19ae189c5ea4cef8baa1764049845499bf197432f8d1b293a343a5eac04329b2103c28d8d269497175c2ea86bf0d82348c9298d10845f08bc234822f0096335c472c5232a0519e666f949d19dd0f8e102861b281108be02587b10f56175c0f785d9149623943b2878d0f2218a497d936705924a1c125829f07c6337c68194c70cbe186c3558ce30cf2235c8e88bd519ca08bc66e92df04da4aba117c63505ba0d7c1174bd5a50e09c40bd8ca3086a33ea472ca4b00962394a478bd529cb5394a7bc7ab07fd53963d592f7113d2f563db81f50f56174c2ea8cff1a061dc43bb8d0719ce18a49b382c9280a0bb466f86b319ba0b743558bd50b1e2f5a957cca3085a33aa472ca4b00961edc3d586b3277e539495788e519fd53963d585d5191e1aac4728d02a55f4abc35586af1a06384422d94a51b014abe2e98c95255e16340a48c70a77f18ac9b252afa9ee2b326c0cdfd0ae63882525cd2b1a5e360469987710f621eac3c6804b19ae292c95793bf0b2253940618d2f0f6e07d43d586b30d562eac53482f505fe2f7c5a4840104d60bbaa72cd2f0f6e1eac35986ab15994efe69787b70f56175435986ab191d4abe69787b70f56174c35986ab192949dea7c8acc9b03012c66b92771497012c66b87ab11cb0b341ff41078b2227aa025c04b08ba292c9578d270cfe342c025949d1a1e53f46958d81020e34cca1688df0c56115c96387fb1a3e23946534107a9fa292c025949d1a1e4abc6938d8101421edc0fa87ab2912348c22b93b10d62347c65381070d5203cca724d819a56343430d8d810a3634ca6c0c65f056608143b885031a46101c6c052afa9b2292ea7e867f009652743db87ab0ba6292c69b845d1aaa52946a693bf1aa24abca828d5d0a4e115c3588d490d52177463455058c361cbc35f942d287e4e1a9dfd49d1a6e197c159861b0a3a) (ReplayFast.packedGroup 6 0x1f149904cdd99ba34e41a68d8e99bb0cec19b8d3c993b09b403f4ab5993a08bc69a84c11ade292c0258cdd297635b46af8ab502f6358413087b70f56175422f846508d24f046b38d6b0d6235c46b982790ae61aa459d4ab59aea13cc55a4d5f9abe32741178d35098235bc525817b1ac2098428f804b19ba1edc3d58465278235ac3588d7304f21aa45954d5f898235bc64e8a4b045e34d43d587b51aea05ec3a08d6104c21cc428e92c504f22cb2656c57328ba50aa64ecc9d1ada054c2608d6f039632b428d85151aea35c430e86bf1abe119466e84571ace35cc317c65d0c5d357e6af8054995b04ac2608d6f295e32b26afc4251ad532b62608d6f00aa1eac2e985d70f6a15bc3a0817d085a32b264ec4c1193e35ba602c597156d2ad62348d70908b0804453925d11e519fe1b794550c1a358a260c42900a9054e27581530c0e189c31592a90982357427b8d4c898301540a984eb0c0e4aa431384c108d21174231867f09ee21120a9c4eb258e054a422ce011a0e38f416294f28cff187c67b8df11c0a388423794ef246d054e27580550bae17540a9812b09d610b466184f709e2334ca578cc68983130471c84f71c39130627f84f51c49054e0a984e2871313fc27d8e30847b0d4455a4055980a357ca6885030712145464e948b108a13ac02a94d9047a1db4117802d02564a0c260826b256d1306024862b0cfe35946b884c12922200c6b3888b2879357e11e876d045e01540958cb783e64eca64ecc0500aa536428d8c9c898319fc09b81b50366473c26082cd255d301611e93e50ed9216e30694828edb175c2ec94ce847b1db411e948b10b60e2402a94d9005e098c30f843529a2529c525867f06a613dc9dd476d847a522c02a94d9005e098c30f84eb086a534428e8a4b0cfe0d4c9dd423d80aa5364131823d0096292c3b692af180a327621a94d0980b084428f817b281209f46028b00847b04ac64e84eb047a52bca684c9d80aa5364131867f27fa5024a56805517ab04ac0f9818090b70154a6c802f04c6175c2ea925310b63274a45948917aa13ac9e58a4a993b175c2ea925310b6327465b84eb296532de02a94d904c600bc9e54c9d80aa536413185d70baa494c42d94031046238c19e86c10c3e292c3b694bb0dde1cbca684c05807e0d0419784c110b607245ffc11b029d1db652584eb290e0e243b6948b09de529ca68476d9496012c957803f09d64d623b4c41b0026103a33fc113022232741c486d510b513062eb85d9196d10ee8fc8d0c847b13ac27e84f129b50156a54823d1a8201546ea843b01d6040c95782b7243a20943fd804b00622414a2c8de108b2374221dd4a900aa37542e985d910c212ea11ed4a90ed10156a54823d1b821abc3d584930f6e1ae46b2876d00aa182c0e595091a82187c33f825f056a4abc6778dd10876292c1a68d5e8877101410085d70baa17645ea83891aee2fb45ff8c05042e10ec26093469aef0cd41a0885b2986502211ed4a90d5e1eac24987b70d7235943b680550c161754a848d4104be35dc0258a4b255e2f54a4c8cef071237846e885731676301411e826f236a5024197885a9aef52a43b68d652a1235043d584930f6e1ae402d80550c1a07d46af833b068e216ca04836f04de358e19283af1225357e35785d30bb22fb4695c495181519fe02a860d0c3e19fc64e834d006a0b040d8821d1a1f209493d8134993b175c2ea810f022613a41c449c3839219c23b6d48b108a52a43b648458bae175435f86c10712494c42d476d8ed235041008d6500b6522c30e80550c1e183430581cb108a32740258a4b04be4abc01c89c30eda33bc1c48dd1080e206c3308d770122009c087811b1a56216a64ec7691a82522c3d587b506a63274a0d9408993b1da46a0948b06a600d430e825f0436208c47193eb02fa5342422c61d103a239c422803506a64fac10d94d104c205f4a044c9b8ca61bba422c8e71aca187402a860d0c06292c01c876d02ee5024398934e8edb0cf41a4885b28120dbc8df47699aca015430181ad84da4c8a02ac7ab0f6a496c6b2805510b6358ca0481ad1a8208bca84948b0e820d861a59418835b015442d8d632812496c6b281ad108a0d245258769291506b602a885b1ac6502492d87ab0f6a0d84957845f1ba206b452594fd0ed31eac3da95050c4e149c3a38c2886c3015442d8d632812098430f9493071219fc019821b104a208c93d88e306c25344a8292c5291613ac39894fe835b015442d94930712358ca04803504c2187c10d882524f60d84a68925b035a541435f948a86c3044c278813a835b098430f80350436207410094930712101c0e58d0e819f13dc3774055a4b6359402d806b1936072c3db81f503e617243da820706221db4a04837d048e0924125826d1a820bb430f832f293a37442028c9d2916357c088803504362074412884124f61fec3b483890d860c5c18c8d2b06c24abc15b80870fba02b4054818d035a033c02a4d2ba93a37442028207012234ac1658841040e206c18c865728e1357e6b2826d1a82187c12582070396012c52592af17aa02441c486c31a560724165807d154d34aea4e8dd1080a370415a8217103a343e40d865d1bc93276a0487ab0f6a1b64a0d476da4b635946978d5f0eda3504a84948b067e3594188817d25b65344a84818b0e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2714a2285152aee293c51b846925d646e43738a68aaef0bfc24c8b20aaeb180c7368ff3085a536c928902a9fe740f41538ff2a8ef1b84a3b85e6aa8b07b4aa282e8aae755cc50182f3145955ce17a82ff15e9555651b82f5176d14e60328539083d553e1d88328a4a3553caaa9250aab71aac8c452518d3a1edc21092510036556aab6c6af2ad91d563d787a90ea955c63559180aa9f1a74aa755558d3a1edc29c943d0036038caaa556f89623a22ab6c6ab1f8155ae3558fd69ca33944a9a554b8f7a1b8439b54ef81b653bcaa5556984ae3f8a728ce510f524bdc1ce953aa92b004ca4a5567821a117c245556588ca042aab1d03f06664002728ce512a6955861d78dd09e8b3fa47a2955f867e3f62aaec1c70195555eaab82fb060a2822aadc0652aab303491582e8aa9f50f420c801b01c6506c60683b305d147568ea82309ca30e6472895550d56553aaa5c7b72a3e05c40fb80992a9553be3d787b70f5253baaa5d54b2a3d555672886ab2aa9556616e8ad086e70dcc123555793e20bf456855559ce2099c326839d15c9554e35586af20794c7698e8adaaaa305f40b88542aa9f1abc81e950b205e10a40be9048aa9b11f4033841caa970ecc6065549aa1a39c2aa3c56313b53a2630286031d1155161d980991819550e1d9829aaa831edc19383250762047c0fb553d81220ba2298c4130a6139764e88a1c9ca339743d486ab1ca24bdca9e553f8e261cdaa9ec6290f661ea43a0953b97524a3e3298ae29ca339741cc8e508eab16f43c644738cb6034c07d847308ea021c319867b11ae479440d8755088939d606980f9085a11d2728c6ab16ce18a4a818ae30446095c1338013002e00ec1c786070c06091c1938e511cf60cfc73a4e5da51e3974a9d8be324ad54eea9d8be315c554ee13282671d315496a92953983e2041272ed28f1cb954de06e869e9d13491434f80dd02153976301862907322d9ca818ae30446095c133801300763b0c73c8e891cb94a3e94795358f521002a99c731232d54c679a80f11d7901b60368baca51f0e64947552f96c62e4c3708b90aa570084065528f8c0649e41118013007654bc122928f2a5554be1ce9279044600ec9099505060a193c50e552d95a62b944f886e11e8603c4761552b8c0a180c34f8ad105fa27c406e8104a51f099c9474e89867e51547445529846a51caa93c30513c1549630286032a2e041499980db0d3d02be3898b76815702bc00080aaaa474afc2f3552195ce0c1450f551f81b60ba2a8ed50515c5546e42694e0aa331b9c3718bacaa2f07b4082551580ba1072a89c69d2879544623e943caa1b10b481742bbaa1a0af415d8eeaaa1b3b8c15f9026aa1711f410c54db8c0a180ca6d55058c9a2b92a81c045044553f609e94f3801a02b2a69c36f29a65152a77c38f1221538647a8736a9b70b9412294d980360a62a35c7a907fd50a63119428a88f1b0ca23538b806651aa93ec03324f9159e2b3938a8e1b1b4c3864c258b9e309261dc7af187550c630e9430a46f188c91b423d89ea08f29c3c621270d512619e94488fe300cc3f854718f7a51c2911c62124454fd630d93f4a793097c9e4452f8b1e14ba9e5c0352795220624e888086ef018c1bb51f38f7e47ca9aac1fb26a9226e2cf889a83c70f240f154b3a97652caa46c61f2a0550be019942e9a7b00d469e4d7389ea35caa36c20128d931e6a468c78a46b186c91a54d18b824c7298bc595262d241e2e58906a9570acca5554038fb210020b2c165280551d601794e094bb096c52e547382ba51ca9cfc62728e94a962b1939ea53f0f3494f45078a0e4a929b1c1fb26c528e62d88a38980316cc60048f3840a23ca453c201114d47e625591f8a99f04ac11754c383da0422a5dc2f905ea2522a59c92505e6249aa57c62b250d4cc61329330a957021432f8282a8f3045c0a753bd80724ef2558c727156151c62ab94788b5f16bca3854a78e260da2a45c091011a0bb23ccc5e50f3211d2a38c4cf033a1612a2ec347069639ca627c065083529260f581d289bf00740b184de948f29245238499094a313a523ca49148e125c530544b8cc61152524c4a309421254524543d8c761072a0dc7b30bae059c2a1940980c207daa01c23b06fd3926a0180f901ee3922a01ceb901e23cc29fed3fd1f0a0cd47aa53fd869a0cdc80153eb822235929ddc63504614ece9d9833b06a643729d9cfc3067a3e0a7bfcf7f067a0cec7d74f7f9efe0d4c866534fa54e468412353338bb203740fb4cdf8aa2337a990c8af11194b162e585cf18f94abe1898356a4bb3efc81d8353230d496e1f49262a3f71a5430b51f98b5202942f84e058f5e47a2343c0d3093e1a1c23a4dd98fb617ba6e8c091053537063d487af0f19364648093750d4b17543524d8f8faa51f26bbc4af2665358e0fd81b8837707ec0dd4cdf8f8a432218bc6c1062d2a961a9833f1a71130602a81ef1ac652c466f84c119f63864025812b02a635dc0e9804b1c5206cc2eb85d50bb2363c22b8aa51be9363e2128e089aef1edc3d585d90a4211742318df51c5a1ac4704846f0d52310266fc0550852358c02a841108ca337a6b9c113287935be0e48091059619c26b6c38f030535ae59285511651359e36587049acb00d48fd821a9ac7146c6b0c6272955357e66d81b31aa934f61a3821a9a6b) (ReplayFast.packedGroup 6 0x10b48514e799d02536c73c52f3a6164bcc34f530b8f5212c423485f0a5e712d41838e8883771d5412f81ba9ca708447298e5f06763a2a409cd8f15210c1e3d483ff29de10020edc027238e4df20dfd209088906ee3d48401014201b43aa80c314d606ec57081bf25e62b9a0dfcad30f522b8c07586050c32180c0df91a9104220fc18382db0d3e55bc2589588837f4c2c1ff83c3006a0e745728813037b06f40ed81be90271b843df881312161aac3c041bb80da02843aa80c314d61ea41ff83c30f5e07ec99383df15ae06341ce8ae5263a06ec92488bb120e55aa98ec7af0f52162c2cd931ca64f028453587a907fe0f0c57180eb0c0a186430183ef15ce4c9c34f80dd095e02d405f810b238e4ccca35c19f26e94c9e0fd82db0d3a0c1c56c883d0936207cad88701806a46a2036c7550e02097c0364145828a4e9a036c62700d9498609992d28b5712f4280406d8f521004a3593030b5601b457145ab857246f415b9327075e3d0c19e8f0280db01b4a93946b26060f0c3d787a913e207e41c78ad52a5a54841ef878d15ae162c0c6958b03722034924885f11762a8c9308adf0b562b82ac5c7af0f5204ccab5d4d115b554b66c78ae526061b84ac5956b02ee1aaca96558b8266102456d406da8d60f74981932715c651ac1ee9303264e0fac1e186072a42363c1c795af00d94c9e3038605057246f415b829b1e86008419e83291e054c0ead28b0893a30ad415c82b71e491c063d484010eaa097caab946b0ce20f0c34e86070c0a56ac3808b0915c62c8450182b90542274453d839d071e2c4c98183df1ba22c64192908f8626423a981cb470db22d2438387bd10fe2d0424e859d26764d8a4e8c6d9078618141f583dd1692374458c8f770ea60e7419d83a9168e217c3de89030ef11c06ad586d92aae51ac33883c30d3a1814ad289d105720a8418189fb264e549c1ce930307be1c046e8959702663dda981d52706061b64503870710fe280424d91f38b3a4d8c98191f2a64f0f0c1f583dd140e37444fc87bf1eee1d4c19d877923820ea24e8d5a52b56555ca35867107860e0c34e86070f5256cca93839d071e2b544e883df0e022b5c1928adb062604cc3558f8693a327c44e895a72b4a0284a908707264e2b8418a85692b1556ce34e8ad90ba227c4ad283c307061ebc3d4868307d60f740e7952115ae1efc1f887532b662744383838f15aa1c4c4c2890f15ba219c2d78aa315bd56ce36c873d0dfe17bc56d890915c156aeaab946b0ce21814ad58b092b6e2b8a338c7b7039219c2ad5d5570f6e56acad986718ce205b406f808f03ed56cead2946b0c0a56ccadbc2b9054256d6ada8353067642d4ab090eeab6b3f5c7bb833d1ba20ebc7c355b3871e555ca3595ab073a397434e95a713e2549cad283c3070602843038ad52b665484370932715c211947e1831502662b6aad9c7af0f520f7c3c6832508ce4eca993c1f92b6216749b1833b264e22f40f08851294d56c62ce9363249606faad5d5a528d618141ee81c91ba256ac15c82a11eee0d4c85a55aba8d607241ee83eb2b4a555c34e86072b4e548456b87bf0ea656ac72e838f2b5f1b8456b832515aa0c4cad6c6ab21dd56ae56b83830c0e1ea43418391064a2b549d9898515ba12ec2b0958aab532d9c17f8a36ab4f27c424f8ad8ab4b2b4c18189f4aa4f56941809526ab4b277c1818a6aaaaf55ccaab8ae314360be45ab41e38f82078a44dcb09169229ec44d8b2aab47107407182e8aa2755dc0339512ab432fb451b849d1815567e1538feca3cf55148f3559d97ba0bd4533559b940a0c0c5a355999e2e0afc89747558eaa54d2acbc303060227f2acaca0313f6564e24d8a00ab231abc3559118ab0b018c123557baaf65612a9bc6050c06499ca9b81089fff0cfc7a34f4fa0623d3c19f8ffeab1f2f7c17a8a68ab1b023caae558b8976119c2f7475597c61d52abfcdd107ba1a02a85c9190701394617b83010c9a2bda3aace510eaa5604abf950b2b16040cac6817d085246eaac6cee5057e40baac5c7552afe3944ab9869d02fa562aab9d57306060bdc18089f2ab1712ec2318dd8aaff1814a3587552afe53bc301869f01ba042401b87b70f6605f40b880712666023c22f802709160484945841eaaff51ac3aa95812aa6394430295730d3a55fc523958982fa4962abfcff32afe560c04883dd154d560e81e82bf1dcd56061389256a9b316c43c647558eaa18ac72886050c06560434f952529b23a22ac0c7552afb484c2329244aaef019c122557584ae39821b9c06306e5536668f847d1fe14d16aa294568eab51ac728862b17c653643aa93451bb2118caba53458eaa5364aba93452ae555d692c95730d3a291caba4ff5a0920a9c7fa55498d564122a6cd5812aa51d56abb86030eaa09dcaa6954904ee1814301838d1fe25364124554985ca3fc23aad5832aee55cc34e84bb0eaa280c23282670d751d5617f8b090c4e1d542328409169246e43738b2a9fe355f4aa482a7085a3fc2ac1d5772b03180cac0958304ed561eaae81f6ab0b3fdc1528eeaab03180c18082f7060627ccac292512b0156163019583aa9a56063559548aaff40f47f982bf1ba23b9a427c849109d54f606f953caafb39c4731c2a71cc555de5f19576aaf70afc1538edcaaf3394c7395577aaa655cc34e9575148e)) (q (ReplayFast.packedGroup 6 0x251c4a5818b05fe2f1c1798b4316462d2c9d0939d0972158c2b49273185e106459a8b2d08261b9c83b82dd21492f1e0c58bd915ee2f845e393a1273a12e410985630ad205f4939841917a62f34086841324f240c24a5c6531295285e25c86b4929711cc0368947142e252c17a89a7269a280250bc693134e4d34579494780da1a4c4d38d8f08e6251c50acc1505fd261637381330a01251e329894692973054036494788e601b44d38693128e3054ade494780da269c3d4840107060e3c239894705ea30543e285cb0d221a4c3d486832b7627ec4fb855b092a1b84389873711fa23d446093a926c6252a4a3c7c50b961a4434987a90d062bbc5748aeb15f2156c24a87130dc21cdc47e88f511824ea49b1894685ff261417f82f3145d261657b82f51409252e4ef91c313f1251e53691c315d912de37186e1165d11ce03686930c06269c3d48401071e090c1ff8d8f0c0e11cc25b926507be0c944a589472b6a2d645d28ae503162dd45488b7f17224e741168133062605ec7ae494b8f5e1ea4a68494780da11cc25b8653134e2a7457044b788e601b43498603134e1ea4200838f0486363c34884b72b6a2d645d28bad15ca062c5ba8b8727424e7411685630ad249cc20c8b991722104c37390768b5f05f473d44b780da1a4c4d38473096e21fc5708c1528fd12de0368693134e1ea420084730b5e363c3838c110c06269c1c78243269a12da43ec6e32a5d12de5708b712ad651fc11684b7210516be3298ad088e71ea43d792d329a201b4608806d182a1a0c03686930d22269c6c787a908020e0c1c792d310fa172c301824307fe0f0c30395b52b6e5704ad587c50b5e11ccad991c30b86200417c8a0d141e08b4189905c88e701b434987a90802269cadb8d8f2b6a1b843e283ff07860e0c9b184730a8e576a2d7d5ab0bb61ebc3d486830b3a163cad991c3128e0be45068a17141e16bc3a989851429251e3d786832b7216bc56f487d95a2194c5ac480195aa2b5c38987532752240c94c447380da1a4c3d48401134e56dc6c795b50dc21f1496983ff07860e0c34886a10c321a0c3d9936303f64e4ca9e88b9117622fcaed887d11da20042a8929908e60be450b9353142911ce4a3894b15b227c473a8472abcb194c56955e38ca62b52057c8bd11f21b8c39b95db015d577eaed85dea5a701b43498d8f0f5210041c1838f2bb2269c1ff83c32bbe49941ef8c152b6a56dc50995b302664b4c0c68a0f2bc30be456b55b3ab6629aaaefc06d0d26363c3d4840107060e3caec89a707fe0f0c3488c152bbb56d4adb87c52b56571450985570b32576c48385df03fa284624a8a10abb722f445d88f911da1cdc3ce92989427284c17c8adaab5756ac57355d98b961ea43418b5316b22d3c5a685570dc61f141f987130e6e23f447a88c11192396c54091c324ca2d443a98b5aaaf755ec35a55378a8654dc29e55d7812a0a62ae8cff51a3e46ea857c2b92ba13fd68578ff4abab0354076c15701d9573e3bd89a903712f36ae78bcd2ba71b9c0c555d1a1560a8481e55cf8dc21b7c5d955cd8ea60ea2076c4130e2e03b2857c2a1057242baae5cd1f0532025408255c984be39baae3c1131ac9571637086df16c5570e24a8ad8aaf712dc0364e83821a39ec68f82dd1d054bd69a592f4a9c3097c12b8fe0a5ff0a8474051bda37a55ea2dac5b525fd423e140908ea59f4ea4a7045e197222dfc2cd818d259e1782ae0c3272a8256fe010801d01d10e060b48380ab7b56f417f82f3144156f64fa82f515d156ee57c82f5140d56e65738ad715aa2b8456e87530f822612a3fca1905f22d525b4cb6928fd56de5058ad305f22d32adacae5143a0be45ac55b393c20be454055af84be40faad5ca1f05f22d6aa9ec7c50dc24cea8f9cf4f085a394a1e7c3cf23e54cee2ce936307a64cea606d53d181947ce37091f2ab4f569c53d475787e61d5a968d2d10bc956a617b83031441569e54782ff13d5566e72e83012b3556965a382f317b9492e92585e2ab2f1f145a35579a76640fc7a8833f2001394e7299578ab172d1c17f8a66a4a3544c9285589ab524c0a77ad5891dc20a8477a5589856e0a947f6556f80ba122aab5cb650dc22e9aab3c2f7060628ba23ac2f70606288a076c0ed08e9553e31a8654aa6f058c273552d84ce097c736552580261072a90c5870b0206842724f7f8f8e179a7a7cf7f1e9d53be7bc82a11eb5536eaa281f6a8df048c0fb543b8ece2322036c60900d94f4e06e9566a6fb0c741f7532782d20dfa98ec4a11431487ea1d881c9e573af421691649c9b39342168f2a80db2f8c03651cb8f6e1ea4009801b00be018c065921f07fd03ee0fe855b0bce472c07d41bb8c7251ba036c06d037654dc25795250f520ffc20086050c0653bc34f530b8246553a979c83d103e46a28f3c4b50211415624d8ae09d1300cc3aa940e9cf300cc0558755a7a646a20ddc06d0eaa06ec15c82a11d12093412e8e79060e18143018d1f26964152744c06d0c0a180c979806d0eaa06ec15082b923ce1ea41ff86050c06030c05f8e890d3e037430287b71612189c20494792b69479e0dd82f700da1d5415082b90c0a180c744869f1a3e2bcc25784a121553a263d483ff080253bc06d80bf016a1ea41ff87b71d124c2c8f34a3f831e204451f530b8c0608aca6d954d1cf2) (q (ReplayFast.packedGroup 6 0x2bc43f80af00da1ecc0e7868d0d1e09cc2ad8b1506d239d2139c1cf0d1e1a4434687a925ee01b42009271071e02bc5e986830f6609cc0ee8ad512920bfc30b836915b909ce5e987a925ee10041c781cf0d2202bc341855f2bc609cc32982ff95c22b4456c95c32ba909ce3298adc83bb099c3f640af83ba02bc8578ba917a6269c50b95b483bb02bc0e781dd0a8e4e745e989a70ab2284a0aac68f0d221ea43d985632a8e17bca92815483bb02bc0e78a17015e073c97e8bd3039e269c0579293071e09cc38981dd2b6e1b8c17f83832b660d5c82e8a9d2b550d5e5e980af252656dc099838f04e649a41e183830f5e1ecc47e88f7113221249578357141e0c441ef87072b561b5c2cf85aa84e72d3c56a82f9141907763298ada839f1ea497b894a828b55a40c340d38416082413940af91821a3c348868d17a601b43d489a708020e3c1219271015e2e945c88b870aaa2d645728401071e2dd4116818b17220ffc0698a9124ca470c5d68707052e1b9c7f490b104ba16ba069c18b17220f0c0fd813301a60f7c24a85e081a7062c5c88bad0e0e1b9c4b940af8f5210041c788c1134e1a445e986830eae02bc93291c301a6155c5aa8b8515c22dc45b28ba716f60fd42e88713045a1ef40a240d38f521004057926510fa470c460875707fe0f0c1c783830d222f4c34181cf01a62dac2cc9308839f2e145b88ba716f6174438987bd259d034e3d4840117a61a348e1829724ca1c1c43e89a70d1e0e3c121806d24e242c40be83ff07860e0c34886830f8a5764aee80d315ce2ddc5c08713045a546c9d340d38f8a172c1e185991002034c249810d1d06073c12a9086815f23043ab89a700da1ea4200927117a61a3c1c7824307fe1a443418559071e0e0c0578a8d150229ac5428a830f8a08b438986e30e6e23d442693a706d62a1c0ee83df28e22a4a057c38f070602bc5b28b4d16c22b4c5ae85cb0f8a396c0fd83f501aa08b438988bd117251c44288837119255ec1b382e1074a2d7a057c3c3071e0e0c3718133015e0f7c4f68b5515c22dc45bd822d255e213c9d349ed8dc61f1472d9261117a063447c953f16d902be09986e307061c1c0578b5515c22dc41168973ab7205ec84240af8f8a396c2cd80ae8eaf1ea4200838f134e2f4c3418b8d16a62b6c5b78b630b961f141fa822d0e261d5c93291c317262de40a2c75302891d5e5e98b530f5210041c78b6f134e2b6c116869117060354036868f0d1a25cc1c183ff1512156c0fd8b6f0e262f4c5a983f50f8a172c5b183c30f5e1a0c3d9928f17260f7c5bc818d0eae0c4c9d394d1184a2e2c42685e3171223d42c584db0e6e27b477948c1a15e2f4c3d48b5717522e8c5c785570f8a100497b8383071e2b8c5b98b67045a1c4c371873711fa23d4460884d1cb64e9c54791c316f94c263de8b4d16c22d7c5ae83f50ba21d4c38993090ef52d4630686110d3d283e50795e116a126a64d4929885ff1a3c3468bd300da0bfca5d92c2ab7707c408555b99eb609347b5555983e20422858d0b1209642141269558aaf70f7c5b544d189a21502a5dd4bb12d155ae2cf95ce9427284c5a9547f8f7a51faab4c15f0add54ee9b2827ca9a30c4c45e88b910a2217c9d382dd074d42be3d492f717a61ea4200839d0c9a42baa3fc1fb251d49be0c683c724dd47ae3db81050176071c05891eaa8371354223858090fb571443e8b6aa743170c0ec53538416083c1bd52d38cca347a947c3d30b3a1b848ffd5db0bc547ee17d8b54a15f2d6417d8ae4a14b4bdcaab508f8d3247ea83bc4b502150da62af8368a0bb1ef436f8736a0631aac7e74ff3aa8e54549954069846e01a2779c6d90dad059e2a0853d02ce107273dc20f0daa185a5e9cbe317a539d64bc861692e725cc30b4e5d84ce394a617c3512095304619f900297a7363c3498bcdaa76363c3289504978f2c545d2854f17312c562ad855317292bbe547859924ca2eaa50aca150aa6152c5c84a15971215645cc494b8c9a4a3a4a3c20d0416547a3f6c7af0f6e1ea4ae489110973097cab444738d921c221b4c4d125150c363c5870685ff249c30b42819cba2ea20aac7b32a2a106420e928b272e0074a0d850d038a053a07dd0af1fe5034e37087c52bbd01b603686930c0e18143d489a71b1e10041ff838f08e60bfc1ef8297064a034c14080fb02aa0bcc54e8bd885030a041798a9d17690a064d38a9d160d03ee06987a905fe01b434984730ca61004303838f07fe0f7c1928605052e269c140830d01f62a7458b430d871e269c54e8b108503269c54e8af281a701b434984731b1e269c0698a1482ab062c57b8b1501f62c6a069c5cb0f520ffc17f83df24ca11cc1e18401071e01b44d386910d061f1406983f505e6055457f8afb14de2bf406a81fb031a0a042ad84950bce22e441b885f0fda0b841b183a682ab01b44d387a908020e3c23982ff07fe0f7c3498605052e181c19280d32af60bcc17a89f713f203ee1408313211e0ae415f8feb24f23bca069c7a907fe0bfc1ef926508e610041c7838300da1a4434986830ca61f144d386a115de2bb45748aeb14da0c4c38981fb01a60c3441d91d10ab612542f388bd10a24e9c1b481552775034e3e280d3093a029c2ad938301f622e421691fe85ff11cc03686930c06269c3d48401071e090c6c786910c0a) (ReplayFast.packedGroup 6 0x3240ec555d8ada55463e985f2aa9b1f4435c413f82264f1209cc13f000604e2aa4c39d0e11550612e942eaa4b197415c93dca2d310b48b45523990e32542cb8ac4aa372d142cb8a78a44700c49114377823e0dda268c71f09a1137e38f84dea91b00bca46542f8c4650ba2dac7590b690da638f8368a64f1c9c99355138c8655da404c1131011536e31e95129fc7098412c8fe2a9a318ec30b54bba0ce094c80854778f8a178a7f2c25904c23f92a37d06b04a6405a986c1030d6947ae76e91ea9def040c16c4edd9dee0b1c15882c31db93bde9868ee3055a3bda986c2c52619501e8398253204d4f4e04c83b7024606a29d3c05d287912c625885f2a73b40e483e8f31214e187c1298e88a0df41bc1299022a6bf085c9db86f2a0ab415457152f1a0ea094c81442438c7a090a330c66125e223ca9aac9db12954d1632e865f21254c3615982c71fdd415682a8ad8a61344542198e94a60754e40c252ffaa72060296ac6530ca231ba045c08b280d463e27884fb231d3f1e27e84f909de3f1a958c0532561410e8218f5709ee413a730c20d04120b42134c26704be55d212dc25b04d2398412c8e6684d3098496a425b84d2098c12d8fdaa5d318f412252d584a639da967c6c10de14a5647192918d7e1bc2947c56f24a3057c2a2494b9296154c2ad8b30a49b471c0c2524b858a4d02741c6d51d0548ae311821aa3ff560c15c8f35056e560a0a2c14502fd44d689a8425228947ae792909f0556409a8e5c7b30c76059c5a64d63831e16446b151c1888e122a744c2ab1d11246e9b1891b26bd458674d80f11e2d42c61b4861699bf1f14a3b4b5f8f8a1544a918cde90cf07ac0f8809f238d19963db8665053a2d7c04a81f687e30fc438983850626243c42a886703c3529c0f083aaa15f1b7c2ab85991365428e9488f0d01e23a42842c91923493dcea0682d28efb1df49af4f659eca0b747b950778ac6060a818c34d1f853fc6397911a9eff445439891829de709f413a807504912de63db8b7925d20922757c3e90b8249aa741c12709cd3a0697587068f331f043cc4e759cde109c8164e5b8cba50a2728c127234937063db811f28dd3206138826d06fd2d7e04c8b5e8d3f183c309869e984b1aac8a44bd39eb20cfc8034b898d5e1aac75e4b878d960c9a5c1c0dd09152e0619e8f8696c35524818833b16c12de603185e096ef134c2a04b6f96de10cc2128eae96df3ae4216916096db1abcab84b618d56439a5afc66505392d760108328969f16446464b4d8c76106258ac33721852ae687d8f8b067e42da190c7af0f521be43c7416582ca0c8250bc20d04120b4a467c0c5021922662a78ab88ce307ecad845e18f5e1edc3d4889883bb1edc3d48be303ba19c42f0869b07fe10041c781711a5e2a1caa292cd119e00dc03f48cf8f5202bc46784008bc319c40ee8be3015e1edc3d495730d220ffc20081710bc200dc50b8b1501d2561a58ac7b715eb023c04681f6942f00dc3db801b2aba4b322f0cbe303ba02bcab9868d0f520ffc338840102e21784467d581237919c60ee8be30f52233c34d869707fe10041c78a170ce22c5457a818103e20ba4021957e95eb2f8c03687a9119e100493883ff02ea2a1c57a4b15a396091a57ac7a9015e0ffc34d925112e5285e5f18a17119d2a1e3db82e505ce536a50bc06d0f52100493883ff015e1edc35d91bd086a0b941739345237517863db85e12bae48aa4fdca01092a27ea509c12307620c8a507c0610839233e5f181dd119e02bcab9868d1a3e01b43d4927107fe1a3c34887b712e6106420e815f0026006c0309586919f02bcab9806d0f52100493883ff0d1a1edc35d91bd0bc20a641d9809503ee05d421a95d083bb233c0ee87a9080205f498648cf83ba233c5f1806d141e493483b80af01b2035c06e943d13da25ca507c4b502190c1e97f8e7083bb2f8c0ee8a13060e283a509c1dd2afa283e5f18e51015d27b6332829891370c4c4c041dd97c6305444d830717c602bc50795a50f5210040be838f015e01b403b822500e2156c0ee89ed0d2a57424f6c6830f6650f44ed89ec91373054abe889a941b042c232810491372f8c05795a5015e2f8c507806d24e2156c44d860b0c76572c4b949ed95ea2c8459980ed1625226e5f187a908020e3c1ff806d24e228344f68a130d3e1074308861301b255048f5810b0cca02bc8de8ff508ce226a509c0dd08fa042a507cb4105e62f5a44dc06d17c602bc0bd855f0e12370444d82f304ce394c5db49ed815e27b434f84af27a528360578a0d0d2a0374ae5810b08fa25ca506c69f083227b633289739fe20a8415c90a3085a3a024a5cb430a9e2cd247bd5152aa1230604c81f691334a9c124487d8ab6153c640485389264baa427c55b28fd21263989194906f16b42c0477da3821df2400c4b306291fb637087c523fd1d5e7a382a71eb11cde2ce924b26a917863328296874f07ec0c68f7f12360e9a2d7c2a71fdd16ae96a92948a631ebc3d4878e874b0ae41508f7686d74c0c180958886cb549cad34357ab36562a057cd8f015d073e31d954c815f073c05787b300da260c8578ba925860da45cc8691170e2f4c5ac87a90d06100497b8383071e2b945ba822d0e2e055c9bb8853113a220c2098531085e0d9217fc4a3142109ce00f841c81db035424a80ec839f)))) (q (q (ReplayFast.packedGroup 6 0x375a40bc2db27fd10361a59430801f3344301800f084a10cc2178de3199a38ac9f98e1f0c56355c30c840d1c6611a422e8d011bf61fae6988649a9ea21ea206c6bf09e61314449888b104e239c64d81791a59003e3158619084a10cc21786a9081a32bc2d0800f197237dc6a18df308d233b4a2781791a31003e35f84070b9a173c32e8de71a4221ec43b87eb104e223c26284cd09ee1b9c0078003102e19249158e2f195132be354862b0c0a18643018caf198236646f38d2123ca1dc446b8d15246e11a46748ca11baf4fcc67c4d99997237cc9f98dce9a4319746f391d70ced34566648ddf29c64fc2660c6a9092637bc6eb865d1bce4f848f2848d11ae48dc91a867719ea0a7c156877108d2347c6c148ab9bce22ac711440d885e10cc212845f283e1032443c5031bad1036301862b195e181c30c8409081a11744434caf995234fc6a793f31a95221e3548d1527c2111c44386c1195e4fc4a718d211c2e3a0c6cc4caf99823a0c65753e1883254546628533198134566748cb51bb6377c16287711a2a4f82443c887198a330429984e0910f1aa402e93f129c6348467c8e17058a00cc95988871a4a238c1a983a29a431dc4354853319ea0b14019867d11c2209c45393e31a4205ec6d854e39c3614cc713541f88be1aa421984250c56182430c86030b9a173c35f840d0b42117467e8d531992377c162803300ba5454443844b111e507c0134c9b806a326aa0fc10f09994fd62418a0ea7c70984a0f5321a3b21b9c91e4d318ba217346984e3799ea3354674850719f1143628692b29c5f34240bc8d4e9c4717342e58e22898b17342e786bf0989326e1a98c9b10dd16862e685cf0d7e13cc2d09321098916862e685cb0ee213cc2d04d1586a63452711c7710b4134560bc8d148127023404991e89bcf17442e6865d087d356e1308d3c9a63021c2204cd199a2570c698803d1c764f8c682842f1c5e4fd430186190c56356c21286a9006a379c02e93f10a66388c71b888f0572221a9face3b0ba21734207845f09d6140c6ff8e230cba10fc8ed95ca9c6f572c27a84691c6d4f8eae18d31007a38ec2e885cd0b9e00c4ae0840f27c6180c30c8d5b084a10bc35482c51bce38bc02e93f10a66388c0898887111e572c26684f50bfe38dc9fa845d11ae538c6ff48878ba2172c4118887235212a412580eb00fd5706ae18d312ba2221cae055d98366572cae9d3210b45570671d85d10b965702ae8c4eb0b9a172c44788b12b96388c2848e372b9f06cc2d155cb8b9a173c08984c6ab931104455d1e51155571608e8026ab87570c2178e2eab8705e466855c18d5a56f607b84a899a310cc66844e38afa139c271871f13b556e60388184ab67197422251df8092477a0ccc565033156c63e385e48cc34c8c301934a840b08143304c9d8076016c64e55a78dea1bec84753b980ce4ee28d0d1a10491561e0be817b23e54ee6321841c9e9f10a47a74a458e46150a1dac3b514891b3e3678324a5e718949dc4aa98dbe574a368c41315511b3636886cd0f710c269798308a83712cc35c53498d8e1b143dc532b8c521c2a97ec75d28351d263e887488b771f042cc86e70ea616ec2ef4db79b6e07da8fac3972541479ea2c91f5088542961cf82748b7316e46ec45e78f8e179a7ffc71b073a057c4ed932b030600e4abb45e783fa129c2f34feb9ffe3faa505c67d26de02aa0ccc71b0a8501a69a48a0b0332479c03492fd0fb642929a4c7db271112de25b95a6a51309c4941419da512074a0ccc5bf141607b40e995b11bb101a60ce8141028e4d24adc819d2b0e05bc2b19349041a051c50585d318a207dc0cc81c32b6656d45a6806925060b625a6d38f05de1a745a655b9841a4b72adbc7d30ada17baadac14702824b740fb819926ad4d260ce93492b6305ec9495349833a051c0a085bf0bde1ea4543c6d326910676ad885bf1416074c0ce9289149205fc2b68a8703ba07b4174950705a52a1ead885bf141629240ec83e7150d56c62df8a0b03a606749448199033607b40ec82ed2b620f9cad9c29b0c0a310aad8c5bf141629240ce817f03a6066c0cc81ed05de0bb400987db27124bdc1c7829b0c16091a90bc4ab186d0a2e145818a833b21fc2e9819d02d656c40cc9216ab6316fc0ce81790bde1ea40a381412b571b4c01392dd00b60bba0cec5bf033a4ce42f755a783162cb43738b4a8517194c3268b08833b282c2df81d303da479c0cc819d033629243d482ef05da016c145818304de17a601e807e85171ea42b185e92b4e4e3c145848f08aa11aa178c20b05e1569e14d8605258d007e00c801f00fd01a603a8068ab4b180c207559b82ba05fa687c0351a1e086a505d32d1415562e301957baaf61222ac4c6c909c1561e2df8dd884e7183c1394a0b8b7e282c6ec55838c1a283aabec36f0251470e03f805700ba123a505d2fd0ada15a42b180c9018602dc06385bf0ba6555c0ee87db238649a44e292652526560c0e481c7113e12ac383838f02ea55f40fb80e314160a6c30586110cce1ca43dc4a0baaae0bac4b982470c1a0c948f98a0b16ce0c14569558382fa4c640e383fcaafb2d349c78419189e106c305806118a20a6c178557b883e01848f4557780ba01faabacb2d0c9a2caa51fc1f907aa029c51f55718b821e4aa85c169156247f4a89950aaad3) (ReplayFast.packedGroup 6 0x173c2e58c752516172c0ef85cd0326003c2e78c750e72105439c87cb07f510562e685cb27f232221fdc55f0e0d077e00786c903261ea43d28493088e12248d791e88327003c2e5849303be0fec2408193082a1b1c36486c5090e36ec2298e05235e15048f485170d221abc63444538b9a172c2294487882a2214240445386d2318220ac19309020fec0ef800f0b96124c20a84530a2e26f471b908f088e3342229ce370926120420a819307f6077c2e485cb1b62423c65a93e11982185c22991e90a761ee220ac19307f6077c00785cd0b961484630419389020fec0ef85cd0b96064c63089cb082a121c20b83691c6e375a243c5cd03be172c1fd819318c212041b483fb0902064c2e681df0b96318471b84151396003c249908f091e07c422486170e464c94522441587f6064c2e681df0b963184240836907f6064c71b85cb0b9a272c84785cb03260fec2e68493147247a20c9c481001e124c223819312861b242678417090e1d7c20a4487801e1a54a7a44818902077c1fd85cb0b9e31642e68c75001e124c223850f032512161c883fc89030fec2e785cb03be31642e685ad18e90fee1fd85b70a86077c2e685cf23f2315a1fdc4930be1077e24983fb0be2077c2de83fa83bf003c27581df0e561c1a1fdc1df0e5613ac00787070b9a172c2e7848118ea003c24985b10b9a172c2e78c750eb213ac22395210d92064a0efc48109d6003c36c87a10b9a17240f281df0f36173c2e5848718ea271c96285b5156e2ff409983fb078655ac63f87592b4e1bd437d878b0e3254821fdc4870b9e12042e585b5156e2ff409992c50b9a31d4275800f0b920fec6899415090a17342e585cf18ea307c8da8d8d062630c40d387610779121638e92db02ba1b2ca6281a710ae489c24281f687f70f4c63f86f50df655241fd4bef873a0ff22dac4eb0902121c2e585cf0b92003c2e68c75138e4b142da8e370e161b1c2e585cf090e12042e68c0118e916d63ac95a70df616d438cc4530e321ee2243d1f9090217342e784931c5d120624384810a8617342e58a3981ba296425291f1190d150e24985630be514ee3d6853b235d121e24085c9001e121c9a481ed09d6124c2238a390912105c2a1871b0f721d7e3af94f48a8713ac383800e890f12040f887b3090e150c2b287b3090207c42438545001e1b240f684eb1472189c3814481991a124c9158bef191a376c299800f0926470424081930b6249ca8e0c56517dd376e24991c0991b124c5f78c8d1bb647a4245856329a153d6313840f0032185aa68c695001e17342e589cb0c4e53426edcc8d0926507c2758ddb001d507e34c8417091d4fe63268c86991b3234442c00f0d9217240af8885269132365f7849323d21a442e685cb0d5e321c2b086af0b9a32343298be3167533369e08ccc97df003c5f793f90f66507ca71c6c92515507e3d9869509d6003ca9b8627081e0064a6853f989d6003c2e4849323d2123c9a484171bb7189c20780191bad2fbe249922b1c6e003c2498ddb0d921a5434c8bef0c2d38de313800e9bb71ecc71b8541090238125f7c01917dd33162d485ec996b1834307841727c1136e0d08026889b1c8c0b3ccc102ce185c2268580884f109c21184311969109e6ed84271989059e26d871f02cd20de2268836a7c3423c244848f08a607c452286169c0b07ac0f88e050b1148ae22391e8a35f07b424185889c6f14fc29e81f10f66123a717d55d18ed385e3d385f29bbf16dc2f64dd78892185a6ddc48909161ecc0f885449287122424587af1285064e2c085830f5e064a6dcd3f92479215e0d388569b6316b44de4cd1891247a4299841703da1624660c75d0ebe185a449c62509e61dd41a79290910f037424748858f6612042a2443f8f961ada014c10f2789003e4438885087e334430e800f0a2a4b1c234840f08ba00a40238049112610cc65c8ca519520b149fc946c912710cc6504887910a3344443889309d614742818d291c361afc262888b11ce10342198db902fa3322449c887001e4b1c2198cc8910f10cc0078cd1110e13ac27f92c71981221e668861d087e1aa43b88d210b42221c20888850a8e003c71188b111662374477867d0cee0a7c2ff86f1235e477c6d88cb91952117c1a982c5112536c6963850302fa36c2456c29f23bd221e456888519a210fc00784250866377c65a85a1110e4b1a456c885001e10942198cb50a2a4b1a442ccd1087e22146dd88ad0b4210bc70b4dbb910a10fc0078cd1086610bc6628e17258e11742758df3098a476c6f348ad885e389a442c42f110a33e445684691c4d22b6668843f0d5218743b88d2108be37ca442ccd1087e1aa400785d10b9610cc66292c709d614247138e23115a2214ade4d99808e14442074d158082032a660d3b5194932be69881b310ee22c42d1443f885e33442e685cb1c56330421f8d011a2a34c46fd845d1c6632bc28e85031a5a387c0d995d3098932be0078cae9a2b33042178e2b001e334443b888f098a387c2818cae887f33042178e2b001e3344021843f10ee223c2628e1f0a06103a21fc4691c66117c6fd8043198210bc7158cd1001e17442e6843f0bfe10cc2078ccd0a3a140c6968e1f1ae6222c473840d02fa36ea674c043081d330600784eb195f4b1c2198ccc99371f4c2f5489399ea38dc6748ca10c1a)) (q (ReplayFast.packedGroup 6 0x50f41398c1500ee363ca54885d11b629742af92c68c5b1abc3164a5d8f0a01dc42e937f0312057c6c8860d0c064a2c25e8121004e139c57a81a30212124c56f8763191a0fe41c7932314ba0b3c8de9504991b057c1fb85110305312e0fd859125a12b7e92d87cf24e21ee43a591bd15c629ac570857915bd1e163ed92690ac617bc3b187850f711d8e0af80770f7221746c8876318961f9263bd28b09a64b1a62bc55f2515228e13288a298a7095c12f8eda989721743dc81a30ec5312650082fd15e5311e091802698633f447aa833d1f090d5e1a4834122a90a061ab8280984b1e9c20046d78f4a1b5a3bec7c10b3a1df234bc605282d0a4e14986972651307e590849d16812dde0b189428df71c6c5bb46f58dea1bec30b4bef87ce0fe25b4c73120952b1625381e2889311248f444218892108255bcc0b1926308c64a815118712a8eada818295431abc6124a5d96122d2458c8b4702a22c4a522caf705fa28122a4c5570a922cd251cc2c90451272e164958085070a9c16e865f2776002414149bd84e24eba4d9c25704be3f9a4c0d2290cf9250e38d854091eb489483448c184da089218cc6c10631228e12f82571fb52256397901a910b1e9ca32480989e22022431c0db05dd21360af871b0aca1502423c5690bd920c60ae958487031c9c1c0482b87920c4c5519351130111de23b8c4e903320c441e830a9023095c35582bf0e7220c441e9432900b0b6ca5547e9a4f604e23f0c35324f91f7e313870a8fa70cf41a783531ef91f363e6833b069a432a3e6cfab066a3e223d0c71d23e91e6e8eb95b28f0f0f4c37087808ef31f545f7475fa10a48522bcc1fb0b2256c445185788eb71814308870a8e771aac8c9473985ba52aa38cc5d726d91c0e1f493688dff0cb40c544d78d7e044c9ef41a18342135c2c146f78c4a518a362c0392b891a5644a88ba8af71794451857a8d0712b435c45f587b649a22e4c75b24d516fe1f492a28b6b342c5528d5c82a30f240a844858faa12122d8c295012a2302286c6230a19150e74191a485533bac1548efa8a770b1c770450d80660b146dc42f1841a0bc2285c5bf0bd913a69bf81d089b74b0c3594231a8a608c2261c031036202b2240c623284e50ba1d5c03928f2071490243a98d1657521b3c1f50ba617640a9c109148d013e9b793d6802300442128433098500467068e3508ae37e432e846519fe021c20281531aaa072c30d822f06ce00c40088ccb295237840278e39075206446b8825d84da4a0a0c8c2032561013ea548de1278210a4714401188ca33fc0a98d55045e00c41b38e350c36072c22b8df90cba021c20285d70baa1764027842d1bc20154101841908361f84008860d003a20ac40c84e914ba38741ae86c3064e36720a9c15303220eac12e8de12952332ca3a88212452054c22f8df9246a38d212ec153084a06462328e0c82a7097c67f81531bf238d4a178821245252746c2865f0c460eac22b867b0d5a38320a9c25d19fe021c0c88ccb295237842018033075608048d4882500960d9c3f4805302a6120471c836706a64f12240c82529523784201804b06ce1fa402984c0832333fc0c8842d1bc109763118e348323097402780330756175c2ec92df1ae212046fc949d1b0a0b740c84481810e03c401983ab01521fec41295411c69013e2eb85d9009a013ca5143f18c4a4f3c94843ab857238d21b3c11302220d9a1d4c6c10d7e0d9e6ce94931c390d563e08b6883cb044c27b81e18d7e132a0c8c085032217dc2fa91d5050506468d48191103a17ec8f082828323487c8d44151870a0c4c38987530f7a1b840f0884711ea240c95783552a961dec3bc803509f6186c0a88863253e0eac1d481e50322197c15683f10d4604dc3ef880483cf519c41241518dc21d4c3de8313070a078448187790ef6162c38988f5108e4abcaa5854706aa04ac4288367294e094c0a881e707e21a0c351855b0902121e1cc8182890337645a0844d8fb21aca0f0c84d10be0782213d51301ce4ee220ac59d03f626ca052c6ff0dee185a051c1fb2609003e24980a3014a003caae8e80814b02942b480a2814b028c2498cc501490fee364850f0e0502960078627014602942e885cd0b9e124c62383fb0a4216f42f995510f4e538c38143fb892617b40514167834a136a051ce370926028c20792c70086043405283fb1c6e028c2078013083a1834a1e800f0926291c20a86b08147172c05285d11c6e26e42e78c490b9a312c007851b0a42133c205816701461c8c0f58aa087f738dc2e885cb014a26e42e78c490b9a312c00783fb084e4b1c9cf8521089a314a1fdc5cb014a174471b85cf1892003c1fd855f0aca1c221fdc5cb0ba2173c62486c90d8a49420efc3e726d1064e408877a814b38dc249819307f6077c00780a50f0e16b43854453958a12944f444158fa21f2c38143fb882a064c2e685cb0fb2321c32683fa882b1f6c0c943fb83be064c249841508a60fea20ac193082a077c3d485cd0b96124c4e58c890fa2321c71b84a514b20374a0f8dd723d1114e1c184150f4e158c0af85ed0306143494543fb832610540ef87a7001e124c1fd85632aba17b43e6928b0a1638dc38144158b9a173c2e58c750fa631da1fdc193001e17342e58c890e721cec2178db483bf064c3ed81df001e1b240c987a70b9a) (q (ReplayFast.packedGroup 6 0x1e06104820b29c11d8604489470bc6273c18289328e1f178c04482f10ec21c3c49947618bc6022417884a7093e26e23a1d00120220cc47a8470f893624ba34ed06d04a64062178c0e70d3a0bc22f2c303015d178e04486d30bc6182400c840e8bc71ea445b45af8b5e409a238c0c9142d09461f48e608113083c105808914ba262a044cd8f04a202244c6820f041208344cd847113120c4c0a88385216e422c7fd899d07d24304156896888e3266c044898d041e08241058399131225341898151133a11c44cc870312d2084c12b8fd888e3266c327894c84a302244c68989078e0f24128899c859f082410682ce84a3499449f4089841e083477d893f0c2a18244c4808925960eec4ce87a507a60ff42388251200a083c10487cd205109464ce8471127e26241e986150412182410581770ef20e64382894d20ea40a41288eaa88e32624370839d133502261ed896907be26744c4820f041a3bec49f8615004a0824304801901122644385814f02661b9ca774089811221fc4cb408987be26741e1820f041a3bec49f81a7132a178c36c86e1133615ac1ce808908e1178e1ef899d041e083477d893f034e26543a883c3082a156c9c9899b235e12844cc408990aa2054107820b041a1f54706837b0e860eec4c5870f0e360f0c4c989891ac6055c0444471834e26543a887c10b2207ec462890d115217942f1877b24be151c36c847113364a644c444718872124c0d389950b9a083c105820d0faa38341bd87430782262c38787b303da0fcc48791e908e2263a0d3c1a70ec11dfe3c087970efd27fe50289ff0aa22802333c533271d0ee61de83b90cce347a416c2a7105935ae9648d6aa4e7094c9e5526b8f661ea439f5251a4a210ac2189162a4a33aec2118eb0a44f16542cf859b191541be2a7906ea44b3c748a381b31f411d86107820d0ec20f02076c68b01d9487e16583b48b7b16f4adb51fb8b3649ba8fac4b5119d216642c881e8bc71f042f151d5871e1f3c1ef83fca0bb1c4c1c2905ca3832f8c2444f479e8e3db419e8f789df70f7477d51b7879a4b5a8d7c7d128f946ae0f58182a34f122452350bd873a1d12842c2d905a60f6c14e5005873a1c127edc2c520451c761628f1086f71c741bd4fa3a52a237277dc19b07713bae0898d0e9db705dc1fc4e818402188c32e9347043938e68f2942a9c6f0d3c1a68fd09c6b42f419e91289c5f480c2c04e29818a473a70ec29f239d38363d687a50e853816259955c859f03141674df9873201f413e4de1871e30941d783f89bb7363c0ee4cff87ba33fa3e9c7d30f9937661948c25871e0574612837c9baf1e9c2a24dbb8f9e10026dcc3e924d136d6827833b21d936c61f592a28efb0f343be4d9da09e401419990169b1b4d8c0f186889b0b1f3c97b4d778f9e0f7c1ff4d7182be14fa6aac1330dce55aa689c0e70f2933fe8d583fe99a30d3c8014ccb9f3e3e9c2b98fa2998b525c48c81231c8132d6301860d09b532363ec8c77871e1002629cc53168615645944c538ab615545964c49a23640fc1a0914a94e34e3c4ea948092c71ab448d40a3814652a402e896314e2311e02e85e8987319340c54a71a71e47140ed80a327724c44a6d8427041652a402e8a7098473ea4813835322b52dfe5bf834f0f992dfe5bf8f5b06723d225bfc33706a24022538c16914e201dc8fe885d02fa026462392d896ab2754a1e82ee94e301dc0fb8121013256aa4b1c9d5287a0bbc0f680db007a4c621f0c3e125c915e61f382d8896331245a0430183b60dfa051c05d014617a20edc63f0e4e4fc2051d5132952017460a85790146258c6118a710602037403b84b124b6265c5ed8bb503b62f040a88b7f17750c062588b5506022f5a611c0a305e60bec4b1857901ba305403b9513295201742588a711746273c92d81db192a302c61c815118462dfe0ae838f184a0dfa538c0a312c6544c538855b24ae2dee451817d097129c66bb857894bb0e3c9604963814615e460a8d8f12c62f741798d771751258e2bc8d8f01460c0417d8d7716b112c63ed93390961076e1ed83ff234e076a46dd20503a5028e2bc84af014518ee5398a7f02a229c2051c57901ba0174051841f0c7647a43b1c0dd08be0422051c57901ba042405187b30e6f117c8f440a382be15e406e8109182a01dc6c794a900ba2bd40518121004e257c3268962814721740c4878502120284945854702fa157c99c83f90f761f3c1e181c70e6e55d43268a7b1682166c051473796862d2c53e81fb0e6d15e6a898d8f182a520402e841d0c0618fc2bc80fd04e601dc9c6876303da18340af932318ee05e40be8533264e0fe4094832507b60ebc8de951c8f0b158c92c4763a646228c0be8c768af3017420e863f287a52041398c151b1e544ca548a5d0f0a2dec301815f00ee4c8c42e8d91114606249bf88db02fa4a2c25c84bd0242009c57a81a30212124c3b18b7f0f9e1ee43a591bd0ab62e7c5d4857915212dfe8de855b03162dfc5d681e315211d8e0af807702fa4a2c090802715ea496c16783f70ec52dee301815f00ee2dec9918493114604240be8af5265e4a2a5bdc60300ee217446d932329c2228c0818c5316f6496c8de91fb17452dee1c7817d251648643b187a507ee0b3c8db83bb16ca2e945d38adf96f605445b84a5d80ba107431f86032902) (ReplayFast.packedGroup 6 0x53dc2ea85990b1a0fac1f38ba0924753dc2ea892307ce2e2a491d4f7124624941f38b92924b0faca7b4923a9ee174c2c783e7171924862e985d70baa2e545cd84bf1719247e2e985d70baa31fc64584bf18d924762ec891d0b1a163c622849d14a524762ea85d9123a1274626491d949a166452f46798cf22474a4e920d1ab20acc69b491d9b020b1442948c99b8a36540e4833b1a3519e66818cdb19ee0ab42b9867890a735142b98d4c8f9b3544a6e8d0a8b6b175c2ea9487292656242da479983de49e4a6781d28e3f006c03f470f867a34ea372cd9f067e38f236ecd9b06763542369ce2506a63532345c6831a66342c19e8d108d072a946d2833b1ab919d62eb85d50ae6335a337c61d0c3e357231bc6e70b3e1dea2bdcbd306a62e02297cc290f4246d221ec0e101ca305a1e5c34b09ad035638f81630a7d006606a808900320be449440d581aa02241e582fd0032269c4d143cb803224a2128cd8f031503564a880198032035434886830fb203520ffcee11e2e0cf477e41a78886475c919419186a63dea097c75929b104b6107820b0795035606a89351b1e193449b40d581aa022417e86d3135d03566c7822d01120bf417a89d912fa0fa41ed89dd02a226c200fd33f029246aa00cc01f01aa04b4249860900320c54207412d8932128c4dc40d59252035449a89a7025a24e4116812f125a0f6c387412f825e1b4c495412f82a2363c49b412d803e24bc0968495126504b6429801e81ab007c2528497125d007e00f80d5025a24b43e6812f1272022449486d31256054449b936b05f62492097c251124d04b604482fd003d035600f808912420bf404482f7124d007e4a081ff01aa007c044822d07b6269c17c8956803f035400f8089025a0bd44bc412d9c06022406a81ff025a0bd449e412d811204b417a896f034e25da096c1fd0b960224068822d07860fd40c78591025e25bc4b8891f07be1a2c4c3896b26c61f0429787510f324e4c45c857b1896197446486e5025904be17a808881ab07fc701801f045a0f0c04483f5124624bc48e8933125a07ec2e880d50d16069c498818f0b22248449383df127224a49b187c10a5e1d443cc9393117215ec62586750cde2324096c6dd136e10f4097812d0c6e0642490c3db045907fe7018941003e022470282f9124207fc4d3895c9243269c49d41ff8112381417c89cf053e250412881ff03c6269c4b341ff83fe26b449093009c0b273c701801f124624cc128892903c624e24e7c9cf1281380e4a0822d07ce273e3ec92f70e1d25061168089126a273c4a082f507ce25f24e7c01f139e24d4116808905ea25f41f483db13ba268c0f189b0803f022400f89351c0a277417c92931c06257c1cd838d136227644d781511345380e116808907b6380a702c01f126a02241288e0385ea25f200fca9d00d2380c4d3801f0bca2542701c6090c2a380c70287049c07083c1048e03096655e2701c7d7004a006445b814e9bd70d240c54dd3a38e0602032c065281128fe2cb8a3e9b93030c2e18d97a6fe074a6bec09d0cd20a626b1d029067e3ff26adc0e5004d35560fe90ae8f031d4c3c04d47816202ec8e34d1daa26206624693b88af7063c0fd857a893f127cac9471f8a7a2ac438f8326854b0a9440c94aa9123224446f4cf18f561ea40fb91a302ba471ca45824888c34e442308856997b1ecc3d4874096ff1b2428784e48fbb0b248ef4081a3a24eec3ee82db01012de6ab3959c939327248dc4a5d8ee219f24e9c5ff10e5272615b82b91e85271e30486151b1e1c124ddd42d287e4e1a4dbc20f0412082c1a9955e933f267c2ad854f1391267e4e98553138d26760fd91fa93370f0c5bf46fb8c3e4f8a0b2c61502c903b62a780ec8abb157437d46f780661bda4ccc38f2b35265e30f8d5a932b056cadc466184da19824c9c5ad25f92646048921e931f003c68e498d801e32f24c5c00f1c1526260078d969307003c6be496d801e351a4b4c00f19e125360078e0e927f003c6f5490f801e380a486c00f1c2523160078dd29153003c703485585b6022496e481583f64b420b2c72102c90dae14f836a8f2f1f0499d4761859655fa1e2c4fd231d0eee31e8b7885e303748f4422da4c608b2167c00f1b9108b6107820d0ec20b3c9ad8815129208b41dd87a505e108b63b082cf102a02243cb935b129208b4107820b12de0f144b5831320b11e5e3b09369059e1b4c3cb48158f9a4d6c3b09369059e02244af82f312f91f3617b80888f2f02244d782f712d91d869ad87608f0306346aa47619cc21c3ea5980888da7083c1058a5c85e3022430a820f0412182410589870ef20ff44c1870512d60e3c370896d045a417c83a83351fd10226044820b041a547c17843cba58225521e2c3c512d6267c1e589ac878b0f141e483d112dd0f164c383c5136d06660af81988bcb082410582688bc73d64198900685e3022417885e30bca1e0425d45e581121f342f289470e1e205424e8781126917963b080890bca251c3698be3124917963e687610112083c105820d0da647dc17487a90f5e07b41e0879712be255c1ff89510bca4e241f4893b03c6259a3cbc79701112056178820b041a47dc4dd47cd8bc602243b0895d0f2f2f8c3694781841608348fb47618112082c10691f701120bc44a387610f021c3c49a849d1375)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c6af8771153d1b4e0a9822b0982072c0a981650b16541c3178529097a1b4a317c1cb1aa2054c115876d02ee10ac65543ed87da054a0e5c17d02a608ac02a83ed02ca140c2168153045601540e5816509d6334c661861d0d7e232c6518425197e115c667862f1975232e2328425197d0fb611584c082a7054c0be83ed1196354446583ed29f6054e0a9816503e6248c0a9851b02c9248e29381809197054c0b284c104a6248c28d94b1125210bc214843529aa2494465845729223752492cbd5295237542328bd5295237944928cea925338641098e0908ca115c7168cfb1bea249632e942f241250aa109c433084a084a491c153124305942938a4a8427084c663491f82ee09da464c58f14ed214e01992f2905f174c2ec95a08da717542eb868b24a61b4c691452f82ca162c29494931a4e33ec0d9852e905756cc00681e08f33189419e92ce8b6b1afc36085b51a991d6e2eb85d51b3e494c71046f1869e0b0c10b88231042238c91486f10bfe234a2c6cd5d0b161edc3d887ab0ba617542ec84651a921e343588d59148e1dc435480c324ed054e1f68ab502a616322dad4931a71054e2c587b10f56174c2ea886102a611943c684131a92384415c86ab0ee22eac64a8c8f01921644566441388ca07d42e985d9148e1abc08580c5018652a44178413084a3792209c7ab0f62162c3c685d30baa0ae43b894f90825054e430866f0b1607bc12b8153009606cc09581d308260adc2da44138b161ec43d5878d1ab21aac3b88acc82a7162c3d881f50f56174c2eb85d902a612ec3c68d03020a1aac3b894a9190631542098cea82a707d42e985d902a633ca2dac16509d6012c01981b3243a0d4c4128d650ff653ca2c6c66f0ba617646ae825f10c21634683804b03660adc73c80eb01ee12ec70a458d8ba617642328e151c7a291c35782b9018a030c41743ed87324a0a1f5c9ef13ce163c4f443e58c9a194453e4391818a04121c4c1f30309084ea548ddc82cb07cc109838903024ec40b24389a9960592109cd6102cb05942c587b10f561e320b2c1650712084ca4f43898ba6175491383890b1a164c56443898baa174c9138ac30b322af2109c1650ba617541098aab1559084e2e985d50b3a165c630416582ca084c1c88e010712162c3db87b10f561e346fe86b30ee21aac63843918b1607bc1c8845f03a5084e0b289210b1607bc1c881d32912084c27a845f1be1084e2c581ef0722074ca7b948907da084c48f83e50572360467783eb0eb50f962c581ef0722074ca7b94b902ca117c6a242138b1607bc1c881d329ee52e40b283ed053e0f0c2e987650eb633bc6a28dfd12460ab45fa8d7b2ac223220b2c58b03de0e440e980c329ee17542ec816507ca1e642da94b9042630fc526849d08ca35222dac79902ca0f942c581ef0722074ca7b87b10f56175441585b517e6163c3c68bfa905705941f2843929ee20ac6ae8853123e1dc46ac482b8b1607bc1c894e503a51e660b283e50872162c0f7839103a653dc3d887ab0ba617545fa8c610ae6084c2da8e251b021e343b88c6c8b6b175c2ea84e114ae16d21f2c9210b1607bc1c881d329ee13d41c49489297235321c4c9210f320e22109c1650872162c0f7839103a653dca4494b910a5059649083ed0ba617540b283e50b32164c601834704262ce449084f5072207cc41543e59242059427a839107da53dc0f985d307ca0fac6078347042620ac5a2491da4a636ca1f2c1650b1a24841f694f70baa0f941a38213124213d41c894f703e617541f58b3f1057121c1cc89250f310f961f58c0882cb0594490858b03de0e440e980c307da53dc2e985d710560fac5fd8a5318be24741a98347042607f45af83e5165d2496a448db290570fac63641659242162c0f7839103a6031c05b83ed29ee174c2ea892317ea31841a382130ae62ca42eb85d318b2175463083dd185620ac60c838d02ca4aa46d949238eca24842c581ef0722074c06183ed0baa163c48e8c7917e629341a98347042607f45af8b2707cb4dac1f249218722292a48fc5d507d6319a1f2c5d30baa0f923ccc3910f3213fc27a8c9f1c491e6669984f3193e348a33cc55318b114be7188d511b3613fc312803502221b04a1c43e598d631942c78c72872353dc1f694cf0722521c0e4812b0b161ec43d585d500960f9433c93b50c4e1e3468394b71a050f96a43812b009633dc66d85d50b1a13b42798cfb1a0e1304313817b258e08ac1298ce504f214bc582832f19c50e461c885d317ea174c1c894f707ba30ac1f28c6d0bae174c62c85d518c21eac200838310560e3c60c43e58ba60e442ea8c61290e53dc0e483ed0b161ec43d5878d053e4d9c33c4391a90e53dc0e4812b07da174c2ea839107ca533c0258cf709da13cc67d817b0cf233944908c028723521ca7b81c90256247ca7b81c902560fb414f858b0ba617542c98c030dce0f7461a8921125224ac1c8839b180e308459c87990626084c69c49218256533c0258cdb1a0e0cbca638ce287db0fb4491892f0b262494a7b858b0ba607bc0e980c907d62e9a1f6c92529ee04ac0e4948712620fb4490892c9263521ca7b81c90256248c4978593124a247e48f892c925f2494a7b85d30baa0f9c5cd492d809633da495c04b19c924a62e985d70baa46743838dbf124f05ec71849259246) (ReplayFast.packedGroup 6 0x445dc452f80224b3228cc011254d145e00889108827004490341178022045a1b3c0110f7107de00881f6827704ec59641ef831a1d4c0c941399492060a02ac01100ca1072025c6a9245900460f787b70f561adc02a8011009611a40f783668097012c0f784131c11012e09c804b00aa00443d585d30bae1ed428a856f02fa1d02209c1ef009652a42148dd4845f48449194213a7ce53220fac4a7163d07ce2a78c5c8273015400881650097012c1c18055002207cc10981390a3205fa09cc2130272012c1c187ab0ba6175c3da87410add04e609c805500221494a65413980960e0c95b404b83ea012c10984131a8210b4655404b8426012ca668517045e084c02a80110272104c2318ceb084a33ca09cc139082610b46f24139805e04e491e82c5104a49ec3fd852f035602b400681348a5f04e402a80110ba6175428a845d08c6171c3b28433268619746f64517845e04e402a80111946117465d8ccf0a1a118c65f42138a2e0154008821308c6382228bc055002210d4231842f197d13062ab854d17f9126e5fa855117e1012e0f9866f00aa0044025846919c907d60fa94cf256d07d60fa84c10f56477c16483fe83eb1eac94187b70d6609ac55a82dd03ea0bbc09c80550022174c2ec8bb1176a2edc355849b29d113063db87ab0d66361c355813900aa00440fa846908c604144178d7e845f01542348010827308bca478139299e07cc31594c1030108be09c80550022072e28a93e48273523c09c817b00aa00440e5822f084a118c6a4422f839604e4a47817d085a08ba0e5c1390982072c209c0550022175c2ec8412898304e402a80110bae17646a08413a906145430187688397072c68b83531bd108be0e58cd306a6329a0f7c05508c6004209cc1f303de060402a80110a4607cc0f7818129ee015400881cd025604e40238469029e046c0258ce283df523c0bb8a4b03de1edc3d5822f09261ae42e985d900fa291a117c1cb0ba61764430807d097608ba0f7c1cb0f561ed439f81ef0826072c71883531aa1104e2e985d7129508be70a83531a9107be0e5868329ee523c0fa824b04ae2ad402d867e8397072ca7b805500221e2ca4c948f288a04e429086270e161b2c65b8d9a8397015400881658a424ec20a9d2292a4904e609c8337066a0154008822f009611a466d4139862204e40f9815302560cfc0b28da719ba37344de94ad030105960a9816502720cfc6df833b1a7607d40f981ef039636a420984291b6d104e26093c10456103613d928283970154008878b0396145c42d932a839704ac0e5416582a60cec095831100aa00440b2868b288a1b7421494ed086a32aa0b2d28902a604ac02a801103e6059419f831119a64a0c125826b1aea18ac9438d0701e2477c1648d890dca0b7435582a482cb51140c0415382a6292c02a8011293204e4a6781650e1e36fa0b2c055002252641888165067a249c02a8011293205dc21a852e82cb533c0b294cf086a05dc655416582721f320a9c0550022012c2348ce6827715245a141398706523a02ac05502ca07cc09c813b0256146c0c1413b924204e6206821100aa163452581391b7e054c672813b100e208ca368dbc82a701546df87b70f5611946d786b1082504e62c68a4b02ca054ca54840d0c3e13ac1308347132e4f2c9e288251046044c93d88e3027206cc36987310de61dc43ad458d82ca054ca5487b500aa1eac3a0840d0a3a535c0c587b500aa1eac3a081650a3a5294095804b29ae16341a486d28b1b01540fa81f303de36a46728db31b6e117c33a8daa82a71ed402a87ab0e8210340a98cb319a60d24a0c440d80aa07cc20694cf02fe163420694cf00aa07cc368458d881a16d431794a90f6a01543d587410b1a1b4e3b68d068b6b18bc2da94a902ca1ed402a87ab0e8208bca6784eb0b16174c0f785d5014206cc0e9878d0da61874398834b15822b1c2c786f28da71b4c6f4478d8b1607bca6780a103a608bc01881b30c5e1ed402a87ab0e821ec40f984570f1a060c64f880b0e621fa4567480b806206cc0b284eb1c0238f4712865d0226202ca1547e982ca13ac30e873106961dc426b8e208c5f52a411794cf00aa162c3d887ab03de36fc6d487e919ca074c0d9878d1b7a1dc431747e980aa52a44658da88b6b52a4117805511de49ec3f485b51b5204ec67288cb88ca10946d7413b80aa059427585d70baa06cc01881370276044c48e8d8a8fd323bc93d822f02ca13ac2eb85d50fd2341c0d98031026e04ec0898da524a638923f4d4a90edb37a423286d3884a38522dac7b500aa1eac3a0858d86c208ba206c15300aa05942758cab1a761b4c6ae858d0b6a336c02581b3081a0d2c3f488ee8da7059402a81f30a4e1b469e08182827701540b284eb022204ec198833f1b7d054e3688a4b02ca147403581528da307cc03580550cdf04ac0bf4389a3ca222c65641cb83e6060a0a9c38900ab072c0a9822b00a90fb600982468397072c1f681770da114be669833d19610fb60a983ed039608ac0b2858b098210942148a4b0a523824718949308ca0d4c1f682110cde292c0e5816509d6366c67d852f022206cc3298d648da310a42168cc687db054ca8383ec8c5f175c2ec86d115750fb636983ed02a608ac3b681cb1aa218bc6858d5d0b161ec43d581ef08463524232878d1ab2)) (q (ReplayFast.packedGroup 6 0x4a34a994acd82421392564c72f1e212b0e23295ba956b3a4421690fc955b3e5c89684f7223d29c639287210c2d1e3616d808900e60a7c6fc839904ea09f49498239046e2ab455a92930eae46f416d808900e60a7c97b807b0f9e2af41f7929b0f1a29c43ca4abd85b6022414883b31577471c0fb4ab5806e563467892f68eaf12ec52391fe874b0e943ab40a5814a49aa556c0e705c612ec52380fa95570cec8604aa5a6224ee44b94aa3873209f254fc12910a929de1d981f680e701cc14f935b257912b6256841c94af471c3b64a4b8196006c8f8841c91a31454235458d8b1a1cc439a9154827b4b8409e481991a2206475048d18b5e206621284331d391cde0b781f68b5f10b4899458da1f61cbc87a457fa63e473a1e8c3d11e391186201840522610f4607b80f11d410ad63e4878e8377067c0fb407380e6119415a4073856a16bc0488073053e1634230857f13aa06ec5538069077b1ad452342bd803a56aa0ddc0730afe2754230858d0376036c17793a714a606ec14f857f00e6036c177806d23da1a6c15a85af01221184aa989d50f5e0ef49d3858d057a0f44817846f206915fe03982b50b1a06ec39b82bd084a15fa39bc425103240ba2c6c1bb20420af481e4461837611822bfc8192039118652b82bd0b1907560f681d488ab1eb43d28740877b19a422a84610afe19a494d84611cf60ef22d7c1bb149616ba1e8d26317da0f4462a46dd935a3d42230c0910cd24a6c2308454857701749dc8b54856b0aec0ddc2b9056a0adc792807305b60a7c12f861f0e6e2754839863514ee036c17781dd0e5606ec8e888d10caa1abc36e41bba9ce06ec75493a7227129de039873713aa0ad415c82b71e4a11948a486b5084a10cc2178a4722723aa48a9856314e11cde15a82b90542427c15b8f2500e60b8c17284652292109489c87372771206622f8818924f43ec1a98f8a8773249c8a542a3a3b6510a039c0730576119403983b9057a0a8c52bce71086640f21dcc07305761194039858d054701cc15d829f14ae0a8c15e8ff71afa4b4c68f860b089a0ee408182f1207a5454212902e94af01cc15d829f204e0a9c7f78d7d25a6347c305844d0772040c17890212a2a294e212901c949b0a7c68f86110c16024414a957304ee0e341248013003a1a04a288cfe94970a8c15e8ff693a309bc9a549b382e207da2c6d021092f10cc734407380e611944e843b9a6b655ca039c2b9056a452403984331d5101ce15a82b913a20a8493489b326d2498c84f914907fe1ea414f8d7d05e2347c3ea83b901fa01cc2c686971846125a4d9d35b0d6a55ca1dcc2b9056a0a7c0518a4b26d203f41ff87a9091e29346be83b9227e452489c89b308de1abc5904a4d85720a8415a909e94974da4ab9451f8a3e1c1a1dcc03700b60ee250cc34b20510ee668f80910c160ee414a4a118a3209224fdc17303ed0ee611680270492067c18e83b893df4dfc0fb4193831e1d440c949e980ae55ba4f3d1c7030525e63088324887710ec9d142ff85fe25e24eec9b7104916160b3858493b302e4235809d05a5273e6608580937b0d1c1a5904a9373056409449b7806249ec3fd94fc9363188c9e249af822649f24d6c347069640fa10ad3e90429268e3bb8775231120a61018828930f0b4c1d982d885ff0bfc24c8b8492f3284450c4977a23e06cc787496f8062021c32e93da92d7189401a948492cf2b6456e80ed15a1257646b9232927714b42b984c68bef0adc2fb4929853e46f4494929a8eab0adc3aa45f78eaa17dc49d4957a85e25469088a5c92831dc41f8493d8bfe195c265857108a9131e8f2888b2b660034263475581ee00cc3aa8936927703dc0439425126d24e63568a5c926f00cca2c4935858a19742404887910e062a0dfc65d037d24ce18a8a469263026c04b85d4925f40541269068925b48ec22a492ba072460c19e90d692534e44a4d492786a63e82492c35322a9125e49284971a5524965f684a117d5248e31087711f462972414c65d080a188435f88292465200e08981b300620e24401813c92431afc6b9491d8baa07dc0b985289223246499a92529057188432e84050ae61afc463860110ea223c41548db8586232e1608f3a910f156c2a98bfc90c305246e4485b98620d4c19d90e8906f20dc1a3832f1f0520de7c8833b217520be770901703663d2a405c44f0b05201e08494c30fd304a49c647e5aab2060a3e9c1a30fc91f364fd849909462c7a3dcc02b27a91ede3958aa90aae16648ca47b580e2065c0fb80d701fa4d5c0e947b182ba07da3d5c0e101ae12ea3c6c15f0d0621740bf807b26fd1db606d81f68ed31f4c6b18f4c8eb7221c8e14495892a128424b8a01110e2c7a24acb41140612544438b20899f133c41b470f875e2462031c15f20ed017e031805f03ed1c2e01881b324011b9628d93e48dbb11948a446d38bae07040fb4415813207da0e8c753079a10520cdc19b07ba0742368c15d184a036c99481f70132048c9ba46cf8f6618fc178841c80cb188c10b401180220192366c0110d9d1ade00888da8d630044551468b8022515a2d8c0110b610eae00883aa8d070044ada467f80222bd233ac0110d9919be00893488c5f00448d045d980224c622ebc01128f1175600892048ba700449a745b5802231422c6c0112435048600881208a93) (q (ReplayFast.packedGroup 6 0x449c38e901486eb157c9cb42f78dba26b41a48fc285eb0bd4199834b1f050bd67e1833121b90bce33f89c2857329c41be42b794e24b62153c0992a85088e28193e4833f0ebc19286111ba103ee2b481868177026414d4079807e061a039c0fd022e01e2036d2770b3a163c55f4041896a377a008c073053e004405d8223006e0104ac685d8808300441118103017603f414f806d261a010445682a702fa05c433f81f726ea067c9e680fb085e3fd2153c011044602ec9868041016203f414f803700e636ec1f780b526ea06ee8e381ba816303f401b819701622aea111c0bb00da0a7c111955705331f6414acd8f03ba1aca111c01100da01cc14f88ad237a088c8dd842f23fe040414a817114ee16c214ac8ad044646ec05d8d8f0022028c2d58401252609943d3935484470a7c05d806d182a363c0ee88ad237a03ac00880a300e605f411185ab25260404132849523fd088e0b989fb076616c205dc9a70175073e0be82748177363c008806d053e073c03e8b7907324bdc3d387cf070202ec136947305ea0ddca5f83850dc218a4acc40bb873200440368073053e16ac8de82750e6a46ec0b985b11bc20ecc05d81f6839f00440368073053e00dc03e801916f20a541cc92f70f4e1f3c1c083770dc20a641c282f528e60574330867f1386088c4f383472782073c82842a18f5a19aa14cc073053e0a5459394b90532426c150901885330ae4acf42958d0202441ee8294839f0ae41538fed0e623fe2020c08905ee0bcc4af4011853e477c02086b5071a00640368073053e11d43e88cb50d661a440e78299237a25cca888013003656340088a4a853301b402086b5053e4b4c4f682b7003654420e7c0410fa21acc34687af071a006465a86b500da0a7c13b8375039e006c14c897288eb0a7c02081dd08990dd613b827d06ea09221e7d215271d0f0633a84e4877705ec0e94395889647a21c6cc1500810bd623a82f48703563c18182f714610ddead49554808301b40209573053e0ddc8ef827c86ef010403683992ae50c763988f3c85eb28f417a8bbc860f19bc9404041808201b4039829f2a720c741ee85b1060e0e348de4307853e0c1c8ef83ba860f0a7c036804123be0c1a18ec0412a7201b4039829f06ee0c741c6839507010e3614f92bc8703010408684af06ee0a7c03983ef063a041406b80d9237a0adc2e983af0702106a18ec041020a54e4039829f071a0eec18e804513310dde020810d096a0a7c1bb92bd1b0a010408684b506ee041406c951700da01cc14f83ef0732100413d87a5049202ec301860d0afe0f021bbc041020a036408684932a7201b4039829f060e09041348377072b0f7c2d891bc86ef0e541bb8383266e0f3c5898385168d0dde1ca8d8f00e60f0c1e78b4114f62d1c5a4855b03f616743f64307820a545c14f8277017646f2020c30700e601040e4899880830a7c183807300da1a0cab983bb008256341c6827b0d0234541bb869b9b760fba1bbc4010f4a19fc1bb83c08d07119418380bf018601cc14f95bb02160e3c18e45d380da0a7ca2d842712e50c7620087a70f9e4d4c1be83ef063a4e321ddc38d04f90c1e14f8073060e01b4ab994af04ee09f4021958d077629349ff846508d2117c4e291a701f50c1e0368073295e2a8c14f8d8f014202d4061846508d2117c58589c5099e09a42e983df052a0c1c21980fa8ba70e5403983c3053e0fbc99a85d3168229ec5a38b851675174e17b83cf09422bca008c011083e03a443c4519873209ea09dcd6b0275133e02f8240879f0bdc57b8a6d15e60f3c57c439595d20bdc584437586ea0e540ee8366860f0c1c15c8e62857f548427040bbabae182c317406d8f1a01b405d829f057e363c0ee82bd857a17a21d2c61f1a1d0afe994951f163e077434d92431a5d01b605d93110f1a0a7c15f82eb05d2077434d8a0f248601b44b942bf81761e3414f92bd1549088e039829f237a270c1d2406da4e2088c301806d0026091c17540bb8f1a0b6c044829f0176028c6c781dd089a0afc6f0838f184a1b4494d929308021e9c95082e30f621e5404c81232b5600dc01d8756857f02ec14f8d8f03ba0af43c685e9053e363c0ee80bb0f1a01cc06d8077157a0bbc92b92ab0c16374414d809913f61db442e91bb02e24a4c15f42bd80360af21b5d01b1ff60cfc7a540bb85b60224039829f1b1e077405d8de1071e26640ae8c1d08021a0c57a40bb8176484c14f8d8f03ba11343c692bd0f1a01cc14f86bb056e10d48e291bb13aa55143ab80110ac6106a05dc29f1b1e0774226878d05b6022403980910176227c4e1836b00861a043b091c72b1a374c1ee92650c16184434b817f03ee0c94ac380e7141d02ee039899101220a7c6c781dd0f1a036c05d82ef14ae1f3c1ef85d306ce2e0428c8dd1003a181430881a90e52133c384812e94af0a7c06d8073012202ec1f7804315790ade15b86ba81770b6c04481c70176295a555d01915563e6215bc2b7085a393415c8ee4857f252c13285aa856f0a7c15b82bf257a543435d4b8b808e474a5c2c55b1a692e0628c824681ab486406a478d934e1e3215ec01305791c6638c87230c2d2d563898b2f870a337a42dcc3110b63044825479d83fa35543ce9470964f4274153912e963f54d4994478d915a1e3257ac7cf07dd2b66398918895a3) (ReplayFast.packedGroup 6 0xf461e880f701f239124f8ca712541105604a841492a719f490880648f231e44410494f802e54aa1e5c7310c3a0f2a344cb0d15fa2c1c4a789530d1229ba414c6351051232656988c9161925468968f9706a6405a491c33906a23dea48dc597191123261ea8a6e9137167446448598c46509c10e47b79d360d4c72a46f38de60d241998e648de73a2c1978e728ce32c1c5868a6f12362bf2260c62312a246a224dc18b0982126a2f3c4f312451666397911080f34a4c03c43778716216410d4357a77228fa0fdcbdb217504ee02385d680f307ec0c28187260e01e4592810480f307ec6d881872a060524983928510ba46c45f9801900f207240e683dd1b1e1c1c09d895f06ae1edc572435786ee2cc45968599169501e60fd8db1030e540c0a49307250a21745f987790e0e04ec03c8ad306ae2f0203ccff500f20eca0fdcd8f030e0fe4a8183c328064c1c5f9812b2472491c20087cf03f604145fe810b0142124c2f38ae114d619c457345e792963fd20fdc01115c22b945718a6b15aa2b744f885510bce129c45e885103f62b9c1ef8ad315ae0e1444d41fb8e2607ec5978ad286070c0c502437786ee1bcc5684079812201e2598d193208e0b1479c4b25839208b46a3454f8a9e2cc42a58b288a9f153c2aa8b2497fb08349838187020a061401f8091238d1ede57387b715b52fce0c395032661126e24d818a8d131a242ae4bb994e20dfa51fd3270832313c31f837e8de72da4162831c895b3054a4a84ac8ddb39bc216902c871b4cd4741438187022ee41c690188a770edc0d4438197720e0429d45f98de617e437646738ce61efc51f4ac995923c5a5f6c34f21e52fae84a9119055a40425edd11b067a404252cc59714b12f569c7853da3fa471429e853f0c8256125e9ce970ee23a621abc35720460d148254927924e402a5e0d01521ea0d3c8944bbb82460ca25dccf0720160b1487c4bb7a11e12225aec1110226437a341cf4716ba0cec1a990908d0343947e6833b208d0ece1d986830d012e865d09152976b41247e7833b21cd2ec6862833b1f412e863549144972b0d3c81843b9877240825c9c4ef09fa3d4a5c8c253042d2e368208f5509ee412a4cdc60325551a0e1638fda8ceb1a0c33a82c5058e408223ac47520010aa676e82a88ed3266c3b4458982ce16224a4c0111291161e2c384e6970b071c0fb497d8c064bb24a4c08912920bec4be4b818246009a5bcc25f04ae3d125aecfeb1ff12c9e55e951e963f4cd448c41238246047c0fb466385920fe2314d3230c521d12052c6630d320292588c3e726e52c0e4fa8b09094e2c1a574c4b920aa4e72510ca21161227d417e8ae89443288417c8305176d288651b82fb14412bfe8a38f3303623efa505cf3903623f32392c777036e282a210c7250e4e108453844958926125257ac05d2a211cfe3d687a50e7d28be9c68108939f115c2c044d589aa273a1d3c3a716390cae106812706560a3401343e587ca2b2c3298a7a893f28bc24f4aeb84ca48fa55fc2fd15d528c655f82fb060a28c255fca6905f22f7a522ca7d16862d2c48d8b1a945f291417d8305145d29165ee82f914cd127e5228b4683eb565460f9595093e07d255ec05b2756036c489499194e2264255dd1551f4a13fc8a8406d8bb601b2025c61b00950f2e27b83ca930b167c4c2478187921e0231bc3d30c6d13a611684e8928f0044a19419f8596067a48ac01127b9202e3c39296861f0044187430b80220c2a2aec1fb248106960d2880a82c7058c2ae4787928e006214dc3af0c0e0b243028b5d0535173e2e789148463080c11844d789ee135a184c0110611138e3de878689030b142404205880a0812092c12509c516ee1e485ba955b1c9ca854aa58aca3ffa53bc20f2701295e1a6834f1f35293604a80990ba9292e00b85d893db0bdc9d2471f802a1c7a4d6c25f04ce39a20b0c37d26a6058215cc2b904160de214ec2d3053a26ae16983af05b126469a989aa92e751649b792328cf319e4635482d845a4e32026c04d0c6a20b24afcb11168a2c1c5a18151162d24be16e82a489bf0c8c26f8324925b3d3c42d48db97b62eec5ec8bb502a22f02465cb07168a0f4c53c489fa39215020f9c5550ab607ca43cc66505a520c608081f68e331c641b340af8fb202ba349cdc106450916418805f0eda0912121c6930485201e02f82448c2f24b430b46b99fc624ba057c011015e1ae23b0c7610aaa15645d24803884a3ad23f6cea5086645123a0c741201609647ee474184c21d023cac12109cd1e3e3d8930b25811e363d8809b26e90c06a898300842700cc10947619722156c5c64757880a3a020ddc0370376009a3a3c42d1cd91d0612990608e531f4c4fd471d845a075c0ec803926fd1c260b385828deb13d440146dda67a29d2368d559100d1aee27f8aac8d67166c2cc8a7e858308b437a878e855f1d049e08746855347ac15482af05823fda341cf35207a0b048a446819dd2236c79046759dce0b0c78e466f886639aa335c6050ba51846795842508663aca2e9c8d1081d10ae04c89fa80f301e492643cb805a0f2a211c423205640e42158e6c8863471c01381170305108e73a8431084639aa2bfc047081e148c23544758d8240fa1d9d153119641221c6c2c11e290e0616182c51e0d03b65818afb15d22c1c0768afe86ef)))) (q (q (ReplayFast.packedGroup 6 0x28c496424596f20a2a0ced2ab0c7a28dc55e418181fa19fc0dd41398a4e148428d8181033a030c09c419d9b1e189c28d8527030214842878dbb030605640ae8b87030e01f49d7804102be07ac03b84eb182a25f43828245247606740d28680833b18547f2819c834b057c4cf8553034a471a30ac94b1361067680b90bf1f2e51bc9e541818a3614842938615033a18540c085210a4e01c403b80c3138e365a30ac39d0c2927362149132930f2a2c5604763947640045a890208347068ca3546cf930e20c2363cef718d9185628d8527139a0604313870506d2146c290850f0a4e01049418c150c4e1c1436386151ace1d8c03880770b0a1a044a586cf0ca221f22a9c91b190a154c63f8c0518e91a063408b4f92362d3c329927e969f193403647638c4e1c1430a88c30ec604120c0d26503010676061819c8303146c2938181139b01f446186848ec7010c05a8dd28d0b01f4ab286848eb3028c6b846cf929619445ae46818d020a2a0c0c51b0a1e149c0c08c571ae24e5c391951500ba12bc3b186ce8303149c28d86fd0b721d640c08c1524b61be45a78c6d13992d7663d855319252736941828b00222d845d147598a42143c3ac8e410b02117c22b94c28303146c2dc86f90dfa1484287852709d6496c1cc91df030227345a7868118da315c6b8853d272e1c8ca8a84af085e30625a7c38f16b9273660a828a8303305437e83990516149c287851b0dfa1be492d91df182a0e641c7818102e201c45ae8b4f139a315c6b887232a2a4ccc25786cf08be530a5aecd7706492d3e5b08b4e830330541cc838f272e06045ae49cd8ab627325aecb4f16ba156c5b04b5d939a2d825a7cb4f0ca60f942c88b3a93631a047e6904723262d744d84c6d80222f1a5a7cb4f159527364e68591113131268268fd3067643aa576c6a3287504a60f881290ab12ac658c8aed05fa27e250ec02109a6227a06acab101a906560ca8a1c95cf2c1c8df8924832b00440ca8ba895bf2b7c5d24ad79dce3cdc1a98ece84ab00640138255019521b656b8ae715aa054457245ad8b5a21b2538c6b314e22d1260ccfbf207641fc93990d897db3afc0788f36973731ac598818a81f303e460c4a4d949a305a5c8ce5704c63d325b2d07104a640925add155229a408c47d8fa495a345548a684f71f492b3e8b1842d1d7509569bf8128809b095402645cf8ee6173a141c257050520ae38c90b08f93187c5c8452587ba4a721f0c5250619030606083e08de3083c917408184060202026c6ab0099064e2cb81928da713cc415403f807e1b4a2e7c6210de10fce1f985ce85831f24160442b812a10aa563c38315a12b065d38b9b0b2e2a3248dc91b158e2b3c2c78ac0943f00445ad8a1f05fa2eaa57fca57036e06d47644215806608520ebd37f03ad2ae65b58a830b3a2d9248dc91b0b3a16446484a8180222a0417e8a8e94c7298c57f4a579f1643dc0d98f0681f303e407b8e4a943353148df815d0b69249e4938ab914ae28647a64a57868a0d0c7ad4927924e295c80d83511e952cc65f68c49068a0d248104b1d96622c741e38a7e98d73dfc39a8ff097db31245f6901095730d1c1a083491f5528fe51f8ab88b3316648854c65a25a1cbc8924c6190ce0612617c123064524964928e37185e3d5262fc42f0fd903ce75180f31e3d2e4e5c9904509e23d6a62ed151232a0d3c82349259f4a24948114919a3d2122c34c841e871b0e3448c4c599b6a3f5261acc3509fe13cc7dd45e980b617a262ad1450e5e452a072c48d2a260392628c559211e47a2627d5790866394a626c4f109fa453a625cc4b006200d47734c4b9ea200cc7674a6394c6489261fcc3522f213dc7df4845a2de40ec8549187108a3efa61acfc322fa13d48c34c319f9a465427b918a887b10f48f44c2b8ae6296a611d1691d810b9611b82e498434ee42468bfc983f45fc8c184f322ed292e5098a4b06452de642d8b791295307600b94510c1a515251bc24105c604843864a35946a28dc2518c0a946b12942508a3497830a246084395804e15641ca4bb1805e01ba57cca7527fd28c65188af916920bf45034b4d93ee27e40a88a0694eb4c4453a4a79969a038c073841a94eb2f049dc86032b45136626c8a9e94c706d40db8ece94772ec41a683351f0518ee31d8a7c9017298c51d8a348b7729cc53a8a7f0b7629e2359c6b30db9136640584d91823215417442e585ca1c3248dc91b192d2afe1828c1094832afc5894a3b94ca28ec0a88a4098333ccc0788eba98232a5c17c8a7a981f0c1417c8bd697030834171823705122e025fed38f23fa4ffa5f9c27707264ffa072c48b091203949744bdb81e23bb25e0d3112772202cac182e8953f0ba40f681f1153d2e569c6810496630f4c5984b51866e3d422d7c5af1d412cc61e48a72901f128c2508a028cf3170c407455981c2356a2a5d3b70bf107ce33c81f30ab2152c63e41c5838a07da597c6250dd608724f2caaf094a2792594d23116911b7636e8b28964b057c2a087198f4e1c620c0d1bf064e05640c04b0d864a2d443664b07960e2c3419c8cd0961b43a419a904a960f4554863833d20451c663d687b30e3119e60f9867895fb40947a681b31dc50ee61dc8b95207e0d447a84add8cba2162538c59f14f1096e12d87cc947f28fc1a583331ef928fe7d583312195) (ReplayFast.packedGroup 6 0x4eac9f288a2825b091c21380230ade057c9988105028a01148e692550c0610045078dd68217057c011921301b61e1c6c882bb0a862c9c1449375024215143d387ad0f66145c43140d9804612d42b7815f084e091c06c810102160d74180812d1b22150a085c0d9020205e401184b50ade057c31e80c5084e091c0858a1724b636442e3410b896a3054249925b07f220c438383db1426257c359828b021612dc7ea833121d9036601184b50ade18f40628247084e545c082814501ae03641208539242a201c378860b008a0a72120c463048e18f4062810501b2090401184b5084e0514095856f095e124c2a38c1524b610041fc87bb0e0e0f0c1ed84df12be1acc14585bb096e2054896908721da06341af8b0e8d8f4ed4342c6052109109e1ce84268c83106c20c80132b49109e01193e502fa18f4062810d092647d416c8383048e18f460a838f24b60f6c085828a848f4dac34280dd01b6036406b81f10c7a01f4011839902fe47d42b7827d008a1bc48e6921504f609249dc8641251d06ee0dd8ae0833b4b54aba412380fa01dc105812301b64e3421393ab1ca20672091c07d041601c46c88123048e471430686410d361512091c07d0416008c90a854302461e3468e469f881e46f430295d68d37008c6c887948c7b363c31e8c1500fa07aa2a1c543242918f66c78011182a2f341cc827d0c27008c9f245e5982a2f322bdcaa92a322daa29dc57b21de414419d8fd68a734c9c3d0856e88e32e8c3268ba487cb57940c540b181fa2e1411680b0876f0edc61743bb90da2b4a05fc6fd2ae102d605a80bf238d0df6008818b0c9a2d9a195cc1503d50a5e2af815f0305089660a8399073a07ae0088bcc8377259c56a419d86f20df432092f4830320dc3a14139852e182c29c410b87ca042c3288653193230f40f18c928217257c59481e3109e2c6a04cd40f00831ff447089148047010406180410292008c04c807100ee13a41f380230082042c2e1801e821730540118041013201f403b8071029214544a48d968133052408581870a2a2922020c3bb00ee01f402080990c56031411240998082031460a8023077601f40208099129201c409c80b5182d04e660a807d00ee02d40c18949238d026602080c5182a0eec03e8041129201c407e8077016a009c0918041016a0eec03880fd02e615ac60a807d004606ec04c8c2501750266451861280830eec03e84092646060402083bb00e20b4c50b8a4c80830264011818302ba057c09c8c15077601f43a28041030201dc038955908c60b4c294832b033a228c23840998272008c1dd81810a2a15a42b5851d0a060264204807703d6042406d85d313563dca0f5c13900460eec0c085150ad215ac28e8503013201dc50b86d0813305cc249810108ae1b3c03b8071142e1c2416981eb185e1ec4091809883d701dc0388a170e120b4c13f807d182a07ac14584cf84ca097c1b541eba4b60a2c5a78a4518b21b84594418183d6050c60a83bb00fa060403b810912924e320f5c1eb0302008c3f2447192961a020f5c18108120eec01181390a2a15ac28e85032986042406e80db182a01f403b85d31252547414588a3124e082c267938d0da236ec9be4181982a0eec03e80230272040423184b508e207ac0af816b02e6057448e874524320602238c4b5095e118c1dd8101182a01f4011813908e21d140c181430a2212546b885e51b7607dc29d83ee8bcb1b1c31e453b9292068a24ad4812a2a1c8c62b44718776040403e807700e2008c09c856b0a3a3054238869b182a249c145447192921ca21ddc3bb00462b0c08543bb804654e408543a98e6a2122085c1850a3a05fa011c10b00ee008c038807d182a218423889488217008c061802302924bfc01185152a2e0eea011c0230296050c0bb853b02164e3460a924501ba1a7c044860f01b205ec29185ed0a2203ac20e8d71071e0e641ce85e512aa256c4ac899f092a0ea22dcc61d0b711d6630f861d0c36414229dc49308ca008c28881770286052c0bd8105172a037410682090112285c13991bd1ae225c44ba8041071e0e641ce85e5133e0ea44aa4099813214ea31ec793076618f45838c5d130e480c4e7463d8f262dac55c9193232a1dcc8a84023804605f43ac810d008618f43158e288c7b008c0be8759021a010c58592450216140c0ba863d049609a410584cf2afa4e323acc02302fa18f41259283071e09a423295172426133a31ec0230a0605f40ba856b0c7a0e3c1cc9283018a484c082951701ae102c50b87e90ddb26ac4bc829c8c7b30541cc8613802254722f9c6ed086a10a473545a78366169a2dcc72f0dd116de0088ad28047008c4618a0c804701f4941839d071e008c03e863d0a1201dc038813908c616dc2e0846924ce090411683ff145e004416c87a7143a2f1c2dc8925097223222dccbc716b5008e03e928300fa18f428487590be618f403e8171027230541ce80230b720fa40c0cc6d0d01008e284807d182a008c1f7894900ee01c40c086d1034620c2011c85b0c26008c3c380c52109216e284807708c6031436845f3871e01f40388171182a284c3b68241073a0fdc0fb9333106217cc07e8b0d07b60ebc60a80eb237a2f1c57440bb80fa4eac9558abd0eda182c05d468190b60a2a31ec07d073a4a0c09c8529182a0e3c90c828b0c2b)) (q (ReplayFast.packedGroup 6 0x26403980a921ba10bc21290e9219a073c62340b1804655da054c07320be0264804824d08ca115c8778f0521a6020e355893480e756b48778083219a01cc21290dc8107020c86e807380e6434c32e80992012097c24080a8810701cc86980992012097c008923511ae126c470407380e6115c86e80f708be3c12039d0ef06e23a2c02d822b013240246d18da1007a01fc13790c300e6020c054c4651e09020e355825f0c3e0044019921d1d120d9c240882510421ccc39686590cb61fec41f87a3015202c441c808305c101ce86e84af21a601cc21290cc80e70dc4745826f21de1aac02d80992012097c30f80110416190c20f921527fe2be416d809d061620f440f921d042e1c04782832d1f120b2c03989c2895f43bc04c900904be004491a842511ae2384866849ba3ca209c9dc94df08da001a1b8c37121a643bc04c9009002251d40a9c1531041109e16582ec8777016c01b807e8757016c03f43718866115c86e409986e2477c14f82cd059243bc78290910cbe0eac745802b01e202621d5c37123be43bc16490910cbe0b347828811122a417c46b866123c220121b8c37107f10e4623286b486e30dc474590ef0c3610cc21a90dd21d2477c9f2822308ae1194231829f09d6147487190d31e0a43b43558f8902260e244ae437184e2028c0be90e9085243321b3d42f0902207c2fd941c850b021441987f724520a1405683cd28810d9604d89fa86bb248c58a8f9a86af4c9ca89875e86570b8c168430d80fa07da180c03327ee068a15dc62506921bac10d42b58e7a30a2149d3d726de5102148c7351129091e303860329a5040e0ec810301fb03f45448247151a0a4454787d71bb6506a148c0fd1512091c54686a100464cb41b240fd902603f443f8a8c81fb03f42ad8290848f176c123855505230a4c54282b505210a4e1498c8d151d0ad61498a8f0f960a52149c2b51b0a0a4a15ac0232a4d0a4e01186a105222a1414988ff06c90a4e01189e10d422a02148ca931b1e2a4401189e103fa2d54541413d8d82044409e4247951a03f607e84a3182a2782122c2450f8e565a122cb410f862d0a120c54b12d508c653886dc83bb30540ee8225140d07763b2844d182a4da46c78c8d13ea28145a683db03b90896226925b1bb5086600d801500ff008c03f41c586ce0dc436641a3806646a20cfc4a31435066e00b801d00fd03a602b80e8825307b40944197882e20aa091c429086a3ad2084c7710bf250fc8ee41058f4e1b5a080c7c50201040e081926d1415040e7d28f2103664542080c7c7175103fe39f82b481fb128454740dd88d21e4a06dc433084a3ac206cc4331005035e75f842d22cd034e61a8c3e818740fc8c482c51e6d03062168f28816b067c57c40b18d560c2a044c4630a5101f629b8acc80a7100c16e8053046101de31a823280e34d5c0c140238112030c05a80770112008c038816b028203643da8609258d01c605a807d0182495c0448071298602c4aac8183021201dc0118db10336363c94980d30ade0044091875f11460eea069c0dd01b6520418082730a66137c3f44071816a01c404480230202034c2ea83ab03861c72069c0b500e2022403b84e9020202c403e8023182a03044a481971b2e27ec07f8d8f061903060448bef016302d404481710162022405a817d01a6142c0bb807d00ee008c08494c301ae036c0e992c727ca180c30285c513a2030434f838f073a066c12083ba818303045fc40d3816a05c403e8089182a040c4188197142e252205ac0890186043405a808901a6051c0a08023276a18245ca40d9839a20b40e240d38112545c23181d281770ebc61740b581860222059c4ed09f245f2044c0b501a601c407e80db00ee036405d82db011210c401080b300fa008c2eb818302ba036c593810905260a446e840b385b60224059926681fb034c07e807d017603640118c15276203fa07ec0d3016a008c9f292c7018a181408240bb81a603f416d808902e21db40d180db04320894606838f0175089607e80b524cd03f61ce80d3043201f492b8177016a0364011822501fa26cc96384690c06181c30486270bda4d2c0d18bbb0c2a16dc00882418ec212e2112c0d3043202d4084807d24ae01dc0118c150d3e2f3210cc0b501a6008c9f280c5258e181493381058212035c84240d381a602d406c810481a7034c112410b8c46492ca174105ab760612069c8cf016b02d4069807d1b1e0caa07fc74503d5034e05a810100ee0364082802301a6057c2eb818281a7041405a81010c263bdc01180770bae0364069925b1b1e1c1a069c18302ba056403e8077132a30543a2929308020f6c3d483230e1a4eac12240b5820a036407f8079030a042c06980b48217041406c9302820b008c9f2839901b23054082810102ee05c496381f7095e12d430386090c4e086434d81a3177635c41ce86811e9e126a082c02301fe119408580470482041423293e501b61a7a120c39901fe0e742f240ff80464f9406c839101ae036c46180ff0d8d04b695281251ae1042e97f80d981b218f406292670c7a0364062810d0046042406b93e50d0a4b1a06ccd8f0c7a091c21380c5095e008c25a856f0216057c06c812d0a720d5c90a91a50416150c093890126ea4cc40a28045172904b631e8247084e03142578023096a15bc08580d9025a) (q (ReplayFast.packedGroup 6 0x13d48c64125804655dc09285d88baf06d40d88f408b932aec27e84fb22b1171e3978fa486b70d6c1ac8383136903960728a468b6700f41d545938e5e16e42fe86548b13528430193f289bf007400b807e89ab2ddc8fe8326895b1e942c443e5904a00d41a98808837f188c0df412d8ac604b21bac017143906ee30681ba852b008c552424387be1722112cbf304f9075e1258abe8377181c26a41a9858e1c920bac5b301922c420aac22d03ad04be0a489e681db500c9b489a701da05c40aa40ed991a269c226824301da4a0c13440ed8d6a12cc076812f191a4da44d3940302ea113434886b50fb24b9c9418465035200440dd41a987b621e2076c6b508ca269c646844d04864a0c13481dd0d2206a4461812f0d6a124c3ec92e728060e0c6c793691bb61c0c1ed81df05a61a4c13f84b301da257c5bc8a450c7607f436c884f16be2cda0d4c9a726d2500c0b68155a506113435a87d925ce0a541ed866508ca0b4a097c7d9025e4e2414a412fa6d204bc1ed8298825f113435a9395025e157c62b89db15ea16041ba412f889a057c3ec92e70cca055464686910d1e4e54a0184df11ee164c2a3817b025e08940d489a71b1e1c1c94191f2844b269c6c793690d42062c11285d68353496c14a412f8a8e1ad44d3844d0d221a3c3ec8d8f26d250f402a801b003a06a42e385fb24b604bc9c284ad237a0f922fdc18b0d42175e1f7829f0ca61a222e3c6b5089a1a44a1e801b003a1a3c02a81a9134e4da42e3846507de113434687d925ce4a0c84245c78d6a1134348868f00aa062464689a704864da41e18d8f0fb2496c0979385095a09a48de8a6b15ca2b849308ada8b27276c9cb891728791606023851125dd036606c80d68aeb15d4212866e8aeb1d1c8154519884a10cc74640f381e6450a266d043099a3d6c27a9044899b13cc27f8f528997004408144c995fe295c78981b11f2d12a61069391281a1c2220ec5410a7e18fc20e4417855a42721ffc315258d0bc634c84890c860bc424683ff0952105c1cc8274882f180ca5f851909510ffe34c91e903e2122420b82f1091a132494186b50c06182c3078643014609a426584111b1e127c26683ff07d20f6c5188ab1144205441c78536899b0e3c24f85370e261f6c4a584b10f9e28c41fb83830c1a180c510870515ce552c0bd88fd07722274250930f1665132e5dc86b50a6e10041fc85bf0faa0f6c518849f1562054451044c987321a648f484890c8613240f8860304ea060c2a1857e89934cb434c8489082e4dac1cc856f0c8609d49ad82cd11a112a6057955687e7111c600846b0eba010c67481a118a109ce1e28c3084671094806419fa902158c52340f58ae256ca077c0231411018e0778ed908ca3f0c031842f1fa1018e3308e5f01de3b647eb8fc30d5203d41f984691faa3ee401e85d704e64b1c3018609084a3ebc9f993f11f961c242b9819f14b605f4031823287e73f0c02e84251f5d09ce2818fc301ea3ee40778ed908d23f547e585730cc2397c01e84251f5e01741f985830e1216040f682730f5e48aa1f9cfc301de3b647eb86a90bae067c52d83150467128c643419f8bae03140088b9c81eb03bc22f8ed881df008c3308e5f0b8e3f0c0778fb9033e3d6c30f869b0ea903be7eb80ef08ba3f52077c6611cbe067c7ad825f0b8e3f0c35486611cbe067c7ad82c5006600f4a1784250902207441288211f5e17fc32f865b0cb2474444587fb111248a402e8f790cfa10bc106809d0ede3f44013810f01de4b1c30193f127e614ac7e584cd0b261322077c5ff0bf613ac2818fcb127a1324265846d0a56165c2c7857509524e3c05680ef01ea3dac00483f30465171e31e86611cbe067c7ad8fd70d0a50bc40e91e5058a187c2e3468580461a6a0dfc087285e1a140df469b8cc2397c0cf8f5b0496094c2f48f6a8d0b197416283010b2e042a340c61f10f6479441388d729be194491946618cc23b6421984651f8519867eb86ab0c3603c4015801112e63ee422b84331f85175e35085d71cbe3f5c00883911db200ac07886b50c36115c4b98fb88c7b115c7dc45d78c7a067c7ad861f00220e4476c921d103a479435a85d71fad001e46b88e123ca209c00394de8c7b067c12f8f5a8c2b0b6c5fe45e5807a01fa238ce3911ad067e7eb819f0c2609c41fc82cd059217920cfd2570c2a0044138826d1f36008c6c7929325ee11c43d387cf28e618f44ea8a1f033e198432681948cc32ea450d8b730e6a07f45aa8b66833f0044357819e8c7b0bfc25d8fc28c2b269c92b46138c564c8a2f2ced90d56186c0088f79286e235c8f094ab0e720b6c3308f6a88b3116468945d788ae3ee42e3c65d010e0c04085844508c6165c7ea45bb865e01ca060c0c11c8d16de8ae842d1d6d152e78681b31f2101b603695228a93167452c4543a3be14e694182cd26b514de52089f68a2f14749f242a185421502285c39f0e8913b629087de897348cc04393d8895f008c00c8549249902560119307012a03a224dce9b067a3a1220fd0f30e62452a0b3c16709cd0dc63549010865b2d8c36f8b6a819f1afc06742e1a47a20943fd881d23ca00cc32e8087088a4d0c056857129d509360f88182839f4e6c0f941698c4e146c67440a982d22be204cc0330692098415d85ff268501ce05490dd00e610cc74540738046) (ReplayFast.packedGroup 6 0x6cc0188621074604f42ff898910e619dc14f9461059d15f6162857d131e13fc0d9946d06a627722bec71d1152131448785110afa1984462471d898a243c27c8e23116a22c4459882711ba23bc37b942d0e3a0b3c4c1870f131115f62be8429115115f60bc842d1319141e22081a7129a1314487845d0a1224fc28385d1088621ec41387fd098a243c01982c528da4fb4399898e898b131449f85a108ba262a262c5d1088621dc44784c509d61924283d3e512d911062be8441034e1ce439e845708c637dc3b88e23116222cc46e88ef285a35e4283812b0e4a088c6f9872f280217e46c983510e1e370a283c1a7088215f439c846308ae37dc71188b311de22c446e87710e7a346428893e50a0e350c6f982c513a616e2392cd431bee3464711872528d91cf639c857d0882069c22b8def098a22344578e2308c637da39cc57d034e110423185d1088621dc4588e23111e13143108e1b0e72354c9f285111a5200c42ec8dcb23be174422191e511ae21ec41a865d053e0b248f3867b1b060bf447947398ba2110c43d88270ffa00cc162946d27da34a4399c1ab0b011926221887b104e1884162932081331cc404c457d8c9213ac22081a727ca1ccc37384630ba2354c91e881d23ca110c2be47338882069c310864909d64f942e8846308ae354c3998df68c9313ac0d384410c4217443b884f309fe192428393e508ae352c3998dee8c9313e43b884eb0c4217449f284571a9e1ccc6f945078882069c3b886210ba219249f285071a12115c39c4507a7ca174422b93b50c0e141c69f87331b9d19263b8862108ae4f942e886491a121ce668c8733858a4762324d3e50ba219246a1801123b119262e882c523b205e42168cb8888317442e6873309d64f946ab84571bf6021c32484408e5b021c2e885cd2b921cb2399c4571bf61ccc31587eb1aad1cce04381a70ba217342208877111e22c42628e1f1b3234b439684631c6515f622b8df6861b15f4186472d8b9a172cae747298b9a172c65c8caf19911c9641388b4834f38ec48684651a0a186c00886ab121a174422b81a71bfd1c8e008920a86cb025c1b2471d8ee213e43cc4719888a313456845c98b92111237dc73128261bea070c0230032051c0b589ee80e3008c00c81f100ae0384038407b8046006403d807513dd1c4e38c80ed00461c4c5134719a65a2bc40768023144e0c145e5471397961c4c5e483990046289c25183f900222d4c92d83db17de2ecc5e78bbf03c62a52389c30515e11bf63119341235109ce37e82731f8e018a386d22924691c1680790130ae6405a1b5c013123106461b5819100c61c0e19d807283230cf40c846fd84e630c403184f31f891bae3cd867c8dbb52ec13082591fc11b5e13082591fcd1b463eb84b30b5217c228cc51915691b3e28d93588d8f0d2403145bda4d216f454e83e90fb64bdc0f546b3901e28042528b408d3f05e42224339888e344a19bc3370672018a34dd3610ca91a4e00a869288631054218469380422f02134c02301da288212bc25704be0994125826901461a4c9418b7a8d2710a47ef928920c509a6a8082688cef0b1c469424784d6091c11345c7970e0602147c2c926b508ee53b823b051d11162228f4d1f52171c5c886771f4e1a4c7d0869b1d9606fc22b8f9e8d371a4c2328fa08d27171c34d46778d263e8422285c717223ea435486768d273ea435584450b8e2e447a68fa908ae3e7c32e846509023b2a33bc4451e9a3ea422e84691f3e24d476545c7888a3d340118fa90d3e3e8435485c708ba11a47cf8ecb0cba48dc24088d70496479462386930885171e2228f4d0046171c7d484451e9a188c7d386b31d96117c7cf865d0d3e3e8435486c700c61dc433b88d90fc623744718793007a08b42128f9d00ba164c7d2858902fa332c38489271811164e27c85928d8f1a7c3638fa08d673ea434f8fa10d5211147a6862300660b14359824b235220849148a5d00c61b1e21793c11f491ace34f8fa10046311c2128f9c8d3f11147a680231f52119422b84631d963e7c7d381bf0b8f092c12985e91ec1111634f8fa1088a11947654445888a395c7d4861b002200ac22b83c51f3d11167d486ab0c360044315802308ae327423284631f3e3d84765865d2466021c12b863511ae23648f287e3088a1954665939f2942171c031469f8c561a6c9ad93228d3710cc72b4699a3c24744141469388de3e721fad31d1435063e03a817e81a34d34007c493062a003c16d86990f0a129424c8692801f1a6424992eb00d20c5401184a5093227945e58c4107ea03448fc84932aba31bc3c28c7118c6165c3a8800f031e242c5fb83d32531063e62d87db18c6063c0fc81e902ae31dc60d469989260c540118a4f092655743268a508d272f2c6208a79242d029e53d80a715c51a3e0118a46851f0a3c14689908d130a445b490148d0b01d403d87d28cdf1cc403146659046238c0674661a76a181c283465988ae124231fc023097518f61af8331175d18ee03a807b004d06c60d880fc8c1f14cca11460b8ab2122a304c719113d11ce2878472836306c47d48ed7036e3f4a09bd4f3026d07760ee8a028bf71544a3b45d9858e197404388d326de130a0d8c5d9036a06c479f45d99e4a06cc8ab45d78bae45621e2c6ab01e225ca084c621021109ce13983c509fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba61f184651f211956011801887c7124c1f142b99cf60ae2219cf990c36115c2318f8f1f2e1974219824b037e3d2c9f2826d1ebe1aac48a863511ae23648f287e3285619547c9939f0a06018c3978f9488673e642318f9708ae3e3c01185e904ae06fc9418f4a87c710cc72a803d07c6092c1d5c3ab04ad0f8e2198e551f221abc0118f990d6a1ba422e845f1f2e3b2407b842f084a3e547c693c10b12018c7c983e3041e293a374cf991f221abc0088f8f246a109446b8f8d23ca1c7c76484691f2e1ba421784991f2a52d42c48f928e3f3e3c7cc861b1f2202843aa846b1e9610bc0e58f948dd33e3c7cb8019007a10bc2128f951f1a162402e8f930e1230aa1f1c6bf080e10bc7ca861b0d5e13ac28a8f9703520af43b88f8b11ae238446e882711c650bc3748f4b0c8e477c16483e31edd10ce2198f9083d7363c38f86a103d51c7e008828101da2b8a140c0ed0046363c32982808e3b15a40c146eb8dd607143db46eb9cce517472746c7a30a1dcc8c346c5a9e248d2340c15d1ad9183e27994fe8b8f188432a88d52452387452e44058cba101430e86350406206c3f3881d0dce1f222e2c045265649940a744ed8a4e011c3658bff0b8a13b215ec011127107d620087cf1b1e0fe407680232526183c15e93af12fa4aac12b81f50651133e01186b28653555c1ed853683eb008c4ea81f5033612ec2e342bd857a10043d383f901da008c34083db099e4a8496c934b0c1a066c19444cf87f203b434083db08021f3c6c780230cee133c29bc537093e28c40a88ab08d03008caab42bd804610043d482bc8cef008c525460f88021e9c30744cf899e4c8c4cd82568c1f16cc950445988b212ea2e8c0230032057c923928b0306017438f86c48b9b07147ab834b209d172e02b849080030004375410385b2040a2d2c62312d61dc43c845a3823e359a0d8c01105b207640d845a1a292408478e867505c244ea2cbd1472296450c0f290208a93146c28a9198883b222c490422f845e1c020f2c03503c90fae1c487f527d90ece1f5854914be1644532420f89e613d403141e592d6209493d881d11160d4c1f881e50b2e48020e2c3470d8d017e02f91c90de2009c0fb9215023a18bc073841c82070ecc081411f80461b2c1ef8329002e1b3c3c486cb07be1e0c10781c50652047ca6381828afb41f4853918110223cc2107c20f0d960f7c19480210f1633142be44dba02a44948938f11037e442a107c6cb0c4e1e2410784da8a97152c88b457d8c4e15f4107908f28961684235445188a211aa2d0c5bd097515f61ef86cb24ca0ca41f4894e82df05240f9416d982a0064961407982da05ac0b78078827b04f45764507827a4ea20f4c13d03d1131609e88cc888305ec0bc827c82c31bc40b041d383a629240f6807b25710fd61fa84a3094a2e8a1f9d12d202e0cf485f43cf8d563cd21d1c01101f90d4620e841a807f05b401f42cf80221ee2131c5050c1d069e13d83cf15f104f613181a708ca069c234898b0ba2117c09e894d127e52d48ed83f284c7069c1678262811f057c33f408d811a023c4fd413d827a189c0d38ce908ca143c487426388ca263a0d3c1a7027a4f443138351131e0e8c9d893e5081e2634262896d002e10b44548263118a183c487850713161174220894c8a0f13d40d985cd0b96168c45a8827285e25321d1c13d0b9a172c27585210a1e262caec890e86a304f49e8846308ae0d449d8939f09d6141c1d185a51a59141e2e685cb1bee3464aec8dee87470e8c6984351827a4f442838d19194a34b41a884351a121b946924507827a118c2be85070e5216942d0867700921b3c6f9872d1c4d19de6a9872d1a851696719872d1bf516862e685cb06a255046fb8825036622cc2d1457d827a189c27593e5081e005c2be8df71aa60d44719457d89d604f427d84f50afa169436484e50cee14cc2d0842d199a0d4465c46779be60d4471545a59bde0d4470f45a19bc60d446e7457d827a32a46a78d4b085a1b2427285331a7d141e09e93d1086a329422b8728898b10d44c64441927e0d444b643f389ea572a1d1c65d23ca235c48a43518ba2110c8f288d710f6209c3fe8623058a50bc49b830524650b3e9e8813c834f04f40d393d119a9069e0d384eb027a143c67a95cb111a21d41678ced1bce3402167c45712d1069e0d38ca1005a25a422b93e519da33646808de700221a020d3d3b1027b04f41678351034e118c67e41a7827a0d441d18cd51a020b3c0d384ff1156115c67643a386a204f41d18cf51a020b3c0d384630b4233f21d1c3a3027a0d4468082cf034e118c22b8cfd115633b21d1c511027a0d4416781a727ca33641d18ca108c633f427c817919f10e8e09e8351059e14440238d01034e17342e5845708c633b467e8de70ee221ec43b882711624bec2d28ce103562ffa1a8c465059f0b3c09e846912d10b3e4c5894d034e1dc4310813d12d2117c49f86ab1a4104f60d38441129a13144878507131615f44b6813d09f2088c454413d8882069c4a684c5121e141c4c58771027a263c288857d12da18ac10485d10b9a388c45888dd285a260c3ee82cf0f2606dc6228c6707e62aca09ec57d12da1dc42e584ff0b4e22c446e942d130604f41a891df05920b3a09ec4ff0e5a24fc3b885cb0b4e22c446e942d1306027433488b311de) (ReplayFast.packedGroup 6 0x131625d844b092111ce2ac865886870684717428f8c6618c43438883098909b629193b4843b189c239411d823a1b242e241ad9262305a072c25701ca54b2097c38307d63672083c3450686018a041d5790315017e105805b0bca09b4041860300824f443a28463007a001423284090b5605ac02f82d30ec2285425593b92549017e1058415086207b417180950956017c0f9408380824f442f2824b08c600f4232840f1b32115c2d584eb0e1208740418a4d05a5020e3a28005020e020c946910f225644842b98b9e810750bc04185992791041e1488705173d001600286ef1d2a041c09781ad00b60a3c2f2824b09b50a3e01d88c0835b06b4083827503d506b63778e95020e0014a5f412f8d6a008c88a81070dde3a54002801107fe0fd2083c023025e1bbc74a810709b6092c2f486b8820f04bc80a91270c46006414f86ef1d2a001488a86b515d6041c05c845f221654944708425104e43fc380805d258e305c1f1412f825e0a3c2a18106825f483c9109127035a04bc84b41ad8c361bbc74a8005245a235c34c81ad20d10a3e89386b5182a1a8414f86ef1d2a001422b8041193a442c9e88d9920d244a4414911c825f1bbc74a803b000a0a3c11341079e221bbc74a9115000a1abc07b81070046280c9918aea820f092ca3d8023222a1bbc74a803d000a041c499840e820f11b488a86af1e2203dc0088a1b0dde3a5401e8005081e0ffc5308107221612342fb8a2d202a327433188f4820f1bbc74a803d0896111c22e812f14b6041c892471faaba291a377c6ef224e186c00884572216119438f8f108ddf01ac98444db88ca118c22b84da8dd317fc59740a981524e3a19cc3390975126e213916101e23bf419e8ee0884f126c73341e988020fe43d48426835f06bc439865b03d11b5616c81ea8d37502c4b5435188fe0d422e3cf131e1e3c5c0f28ee08b772514ab695530d5646240f2917a8b270b2c0f5452d8d22470a295c17b166113a6107919109fe3f2226ac01d09c913261a6834f00c5131e01a82c3069a4fea05ac36f01690fae1a485ba875b00c40168e44861f1894310904c8507460481c85cf230502ce059917909de461a061c6210bf21bbc3b886bf22f102b610895af1e6e00cc06194df23122084914952522e611748c48f37230e084406180332b5e537c35588251042120493d87fb2452197c33e90ad0eee452c1418063026e06cc06980ad001a04d438793b28507084406191891e6e56bc01994df104a1fcc3fd830f27920844ad7828302f231aa187cf371d7e2fb43dc800917610a0e0bb8282826f1fec93d81b3026d0a0e8c486ab1e6e50bc410883f17da0c3a114c415150d07a60c681e910ca0eb208fc25f0c3e1a6a070c0e109d1013e027943681d7188c1628300808300f41f185930dd2118c36793b1273e11942758457023e0874018804100221b52020d39f007a0f8c0209109221a004408981b30d5603ac48a867d268a1ddc51c90f081d700c4a34404187c600c401e865d0082004430d86ab122a25cc46b88df01d647848e887fb193a4fb483584c9050608a41649098843b3c4c7858f151e1e3c4432e8573122a235c8f284c7296a14ac296846d29023c2208fc5930dd2115c9d884eb08ca4e7c23183e30b56171c01a86d50c460fac051824b0e022084914811f2a4a3c2a08fc3e30b261ba4231939f0c4e11949d884eb08ae16ac2e380350daa188c1f580a304961c044109229007a1b3c10e833b069a1c9485c90f1023e1b2c6b384d5271e4292392c6230d5648ca36acf15221e448489581130e650fae2c986e908c64e7c23293b109d6115c2e3803d0d9e0fac7898f0b1e1e3c4478485730a5a131c46b952487d7164c3748463273e11949d884eb08ae171c31185ab07c60fac4bb872922110fae2c986e908c64e7c3138465276213ac22b85c707c616ac10e834d067600c431181130e4a1cb41f590b90daa43c2396d10d0e53097c180472587c60cec31384c9036642fc36ac11f1b1e359a10ec3e30062188c10e8825136e26bc4bb45c78e4a404a2c9c6d908ca164c14f91df0b55164e22b84650dd20f8c2c98f15221e00c4231872d225606cc9f687f90ff6238c41288a72032088c89394012182049c36a928312220c9c13693268b27118c374846507c61cb431085931e264434018865d0b8e405c1a986ab10b1171e32e822318ca1aac48a897311b203ac3f18c9d04ae553c83545938b263c2c2e387fd11c21ca22e3c1b3006213fc48280ad01d600342e3900f06a64e2a2e3c03d0c56088c64e859904ae419435586350b8d164e3b8862123ba237c47088dd11b21fec41388e30fc6229c2c981b300624fb22c9c7710c423b841118f110d5654042c9472d87c61cb47879121223e25dc884801112dd1cb61f1811309ee1cb48958f15221e004439cc0310e6706cc1f5472d87c613dc39685ab11f61c92396c3e3115a18843968f13221a1aac018897301d63274414906a8e5b188435f87710e5a3c2c8ee88911ae51cb63b8862109ee044c01881b30526488c8ef872d071243c416490928e5b235c394c6ab14b91c961f181130b56405c770882f201e00c41f546e987c6118c896912f08ca115c78b9111008300c40d9865d002201049f644338b66095a1f1c6e91d920f8c7c884571f1e3e6400884330c36395438fc02b0789)) (q (ReplayFast.packedGroup 6 0xb5e199834b1e910b061308f508553018c0398331032109661d984a500d9068600c8493148e102422381a11326102c62841ff86e240620cac1ff07d6065477641df83be2d0c12c806914f909660ef8b43035609641548b4684b3077c5a182c115ca096425a830284b3077c5a185bd16960b0457289c50b522cf4339825885830b045a581df1686008c03480ed140a29f45a381f90f7e062c16b8b2d0f0217d458d42d783be21fc5a142c183be36e45a141df8582077c17f8b4b14fa0c2458d82d7168e0964562818a85af077c53e830916360bfc5a5829f12ca258435087d905ae3632184d37b15ee008c50282fd01da2d1a17fd25b05832b9407682c1168d0b5e60a8a05092612748f78b228583008c18141df83be07aa156c0c90af1077e0ef8023093e062c1f381df168e49945a5937b16361d4c1e48023140a19e45a58b2d096e2422154c801165a29f425986d125d64e6c59e8b4b0a8e158c59a9317097e229444b8985031509660118a04845b0f6c1fc42298e1a20820ecc34b06923d620ead2c10e4253120e7c2db061106ee1f586f301e22f6c0cac3331dbd063629b826882e300440ca416fa89e444a0b6c3eb03f5058e5c180190c15052e00c84730975052631386cb02d904be09783f2823f0e640f540b78f0e052c60b8143045102563a989a9236d024e0c689d680b315eca97400f801e024c290852700b2076422293c107f24a2436a82d90022132c12580fd03622bf43118701104248a42229525085e025422b8f1b036644f202cc02308ca0164049800f0a1e4f0424a831502aa02da049cedb004649a40a483f92512016400784eb02aa047c25d84650126113208fc445154240848a583b918aa00d4008811f0bfa4bca0aac493077905260be83f8816f27348a2405980b2115c05b84db007a055205bc05908da003c11687b30f5211f423c869108c202dc232908f08c612ac35e81bb0642058c12e9289055e052409291571e4644dc89e90710c3618cc32e844304064d720a4c1492741058e02c846501250496036864d123502de204800e81270b646ed405980b2117c4f4803d01262f8c03f409380b2003c049845f0249024e02c8093001e08b401e846908be27a421e8489072a14a426980b681270164007803d045a4f049e8939f0c4e148422f89e900e20bc49f88c570f6608b40498395113e18240b193710d2d016602c80a5a5120fe202cc00f08121ad4052800f09d601649e085030a3a11140b8845d0daa092c0b785968383249c51a416f80220b64081c02307e90296007856900b300f40b8844708ba003c1168103014601fc3ad805900b61ea434892ad211e029426885eb039e07049d0816f2269073e8a88b65129507060368553174106b63118366820705c422e800f045a040c0cec0750359040e16c8095085e040a0b8c03d13d205569ad807e824b12242af80b785e24fc204ac1d914c60e8a038cbb709161b243658128801f008c0e085e902aa02540be80b700e24ec49f281250b9205c43b4892501aa07cc00784b3033905c63c98b0117f64bc45b28771280d049601e81c100fe055404a817d02e202dc03893b127ca118c22e812513d214fc38c800f031628cc5f4849918a9003e49283b9039e003c0f941c1873202520aac0950732028a05bc095016e04c61cf80a2816f01c49d893e5012a0e5c01e840f0c0e02dc19387690262118c2348aa10d6a004416c8b668263025401e840f0c060e5c697807127624f9430380b7064e1da40be839f033256dc2e48b0117e241bc5fa40b7873e066a04ac071007a103c30193b127ca02543a281c1016e44e4212914908c611940d840b7807a103c301809527621d140e093e500e211143958131016e117423193e502aa294c81041c18b1221349f84155a7621d14234846327ca01c449381551e0e43cc28690f082ab11a401e84630e5601c4222840f0c0e18649f2826100ee05542d091430ac24c520aac6a9084a0d9c12c8f18816f01c422293e52762249c04a8455007a103c302860305821cac098815521ee02dc81241558ee213fc5fd4131a2b643ec81480b7a792265a04ad3e500e24ec44938445007a103c30286190316163404a846508be11a4046841f02622a9c0ea92b502aa456c81480b7055a42842da8dd082ab4f949d8803d081e18640388445124e025422f846901ba062c232841f02620044196413183160a7c05b81310c9a05544708827114e0d848054155a466297489e40b7a2b640a48a086a9006a2b7204ad3b127ca01c4493818b016e05542f48741012905569f293b100e2249c0c580b70496025616c809482630d8487c40b7a33e1cc41c04095a7ca249c2228b63016e0cb45b58f2722b640a404a80eb01fa450422e81d8812b04c42cf8094816f4f943c985310b7a118c22e85a1087e0fd204ad15b0bae40a422e86470c9a50a48a085ff0ead01c601e93b127ca01c40bb81790b1a1d140a7811b0dfd01c61168071038202dc297935680e34ec401e840f0c0e4f94038807f00ae0c5a038c023007a103c30393b127ca08b40bb817900ea01a40b583170b1a1d1403886b102aa062c04a846316620b5c15482fe862f05dc0bc8a190b1a1d1437f4259a7823c9c2c48f1f0d3e01de332896a801721048e8835f04b20c5c005807681c3004410b407180e2038226dc05d0b95) (q (ReplayFast.packedGroup 6 0x22ec3a783551626212c924872706b612040de409390fe2d0404a81df0ab6024c5a4887f1682029c04a81df017e0e0c58486e103a22c641fc83db019502fe43f8b4101262d24053809503be51fc58440a783d6050453d409581262d2443f8b4103d6025453d85c302ea03241f38525236646b459d8b09090a2c640a3858f16260f240a6409583d6024c5a4887f1682025458481e316320f6c3bc409590fe133a049c09303d60fa405f4093a4ca008c43f81df1682156c5848a03048a4e0c45c885f14f607ac2e08eaf0b7e090c3a5838f1632024c589407990fe025405e807907aa16f45a44079965605740ef81ab0046280c04a80a703f216f45a487bd0b3e1b7c0c98b3b16121c1c09980630b5201e48ac82f31e8105762de95b7012a2d2458485671656167c05e83d50356008c50180a7026606f440688a10b522cec98b82951665025693487db0046280c0fc83c307d20f6c5a48b091632363c0ef87bd02a21e045898b2b071e057497c871d0b1604ac04a41dd971203c41e740f981f225140ee42ab8ac6385caa342a987761b72127c06917fd07de9e0827c815b02b481f40c5a50609c41fc80c505920b3494182710b7e4a4c5f7825d0076082400f8d8f25ee01d43d293e5049e009c2d681f7054f117428a852310ce060a127d3e50412008438a81cb044616140fbc1f7024a0cdc84341f7824a42ca0dac55b1131059e40588db05fa2ada096d083066e42b2065c0110179031600f805380221aac05e401f803e0314828825d0076422412b8011004605e40be8063225e0fe49498d8f01da4ce406587a70f9e27549508053017a19340b8405381da363c0118209059a0b241ed8f43216a063401882dd0442014c617863d00e5014e7a180850ab2043c029916b08fe120c2e940cb804612ec3479188818b059c23291890196305406280110d5e02f2065c01f02ce117c8ba84692332187c096803d00fe092c00c8179011a018c013817d021e44bc0e28d3d00520e9440e81ab036a16548f280cb22b64fbc16590b482cf187c0b3918903ee10948b541f7803e05e430f816723123d0c096803d00fe092c0fb919908ba0b7a0fbc01f0b124644031811303ee4b1c303860302ce3d0c096803d00fe092c108858b09d206cc23587f11aca4fd48ad81c50a764c2c345912e83ef007c2c491911e8604b401e807f049613ac28e854900c606ccae381c502fa44ba0b3c45722ea3d0c01e801f08c64664096807f049608440bc806303662724180412183ee04840b3412d825a01748b5842508ca4622096c2a900c6016c844805d00ae004c00f8f43004605f44fd8075225e093c0e2831b054e06cc30f8eeb08ae46448c494a10a060a04303812d15990a9e15480631e860c6c0d9858b003a006c108801f22ea021c37a821523220a7c8cf82ab2942140c85a86050c0e0ed4153858686374664231845d2312187c16fc75522e90aa60bc801e8503124c359852d0f99007e0119197085245ac0518399232e10a48b5842f2312115c8ba80a300ba00f400c801f20a20a047a1921d103a479413a938f2772057c236847f0862022c85a4281a32e11942179188803f465c140827106ce1d14315803b085e10a48c4916b08ca115c02e8463233252fc99693e5003e08241fc82a905af0b2443342a9a4b6121c97b891b1b3212b2140d197014610a48b54247838a13320fdc4190836183426a414f82361474034814e8333091c0098c1c820306641ce85d0817b02f45d1932d03d502f608f81fb01fa49945d587c1017a176c0f58b67004604040348a1b07ea0a5c0fe9383172e22e442f936b07f24bdc5d483c307ba1e9c5aa871116fa2dcc2838c252a520c445ab82df2b9907ee08081eb12fe25ec6c7839907f24bdc5d483c30f9e2eac2ae859d117623b45b384e32532196c3a686470c960d8446341019b1e07ea05ecd8f03d60e645c78ba90aae0404154828103d625fc4bd802307f24bdc50d83c30f9e07f45d593830dbe42bc1aa88bd11761d343a78753109623e49248b7d0c8e192c1ee881b0c022d9c07e881d1086417409980bd037a50bc18d83588553166c57741fb8ab62ea20b6c1fb02da558a0c8c19105520d2416b4107820e28fa1b8c38f25250cde32f89150d32235a091c123084618442e7881885db460c81c834f228902ce0598c1e855b32f4aa641cd8aa2432495f85fa83870cdc19f8444828f16d4617414197de0e6406492830af101a60a082ad00d24a0a0a0c06903d5033606692a080d30e640a0814700d221549ad8401039a07240e187a90d6e0bb43ee827c80d301a40e4935a80d30fe41bf8371134e05040a38069039a070c257827d0baa24c43d5846a86ff2fbc8ef437186e24d6a1bad18922e640fc0758f3683ab07541bf437186e205045f783dd08824d943038dd886e32fbc0e1817908824d94301862f04f50d9e9468ac700090d86914891486bb008c0b843318e6240fa0f2c3eb1c69024e1e3809280170ccc005418f89e607920adc15b031d041e083835c865b140c3304321805e1c8a0f6c1ed076d01f60f8807c804b00941ba411d8a260472140c24b050106962c581a485631d145cd429385660a4a142c2b10509014e31c8052827b1a9c09e43178dae1a720cfc023033d0c2643e8b5c8247048c61143038926317a106c20d14990bfe1f79391130d) (ReplayFast.packedGroup 6 0x18840bb8eb92a0e40e412186b516da0c840298b6f10422ff453a883f05b60b2c724830a816745948b180b322bd02be03480af0e56151c02393d118d6090c096840f0276180c0c28d7124b207ca0c2d3f5184104b62a3812d073214f2096c523108e0e644a540af840e077c1cc820703be02bc105812d0a8e01a402393b51b32148c4238bfd24a20e040d28184841702bc09680af2a7608d411b8069041609f431582c9250e4f942bf8af90a46211c60b844f0702246c92840afa7a2151c02380e900b605ac0578235041a0dc460386f10cfe26aa106c0110a8e376c05b92590ec102be011820d015e05c2106d3d102d603a40238371049e1bc4106867f05a5081e9e885472179080eaae854e825b18ac13e408184fa077a005c297001602049e88547086a04b40bb81af8d6a09dc5c48078825b1d14635811984ea077a040d3d10c564d941649283250e090c35a808101d2046419b84351d79046621a8e7e8103420c83d908120a63bc439786ab09de1afc4dd83550a4641fa026c61b2079002e0058081009a4f448c480ad04ea164c096408182f64f448c1404d81d218ac9b282c9059a145c026400b852e002c04080e9277e18ac94382c902f6013683e91811d72392402690a6810305ec04040b389e62502040c081037a090c36c907d21ae40e48bb91811256187431a86c1080e02cc0bb8eb925f6207440d865d08ba45b2059d1770db245fc05987710da60fc48b6803308be3cc2040c17b20fa40e40408635040605ec8c0824322ee011c0bb80691d722ffc017852322fe1b4c8b6845f1e620b1432684c08103247c1ce81de80171b64023800b029e0d7c3a28c6b000a01466f5903880171b6414b800b0392090c1af837102da14748cd846908be008c0bc81190b0635bc13c8b01160a29bc2ca822c80171b6414b824306be05b400581bd20b642ec8008f0121aa187439886350066101c35f82bb0df6086c40e881b0cda436a005c6d906be05b41b882430786081c360800b1b5a419c8088f0d222618d43128033080e045410d9449103a20845c583631082206c914860522320c6432f865d058a0e8484a9107010211740048051222e06bc10a400b86661cc418a818b06f60a3c778803300150d7e074840c862b0ccc36c873103161d141bd851d051e4f947f0428f8db20ccc398818b0e8a14741af8afb27ca09d2005c6c10c4a086c41188e3104a1fec40e8731001650c415d8d691de242043b882c50ed61d9c0d6907f0d46117483c87570c920a3c49b42c1a30645fc8c08f311376429a14bd501052d0a9e16083e2852f54b414ac24b0865082602386f0824b251c34c883a81d303a4010856b27c903a635a80230c565304010825d076e0bac8ef8bef0b7e4c8c9f2831503960ed4024820907f2031414a94af0ba604941b284470c7605cc07486a4852b068451a8295069644ac835833721310a565c583a2824b18aca6091df17de16fc9f28315004209740e583b7024a08b683f9185066e42a2010c02327ca0124104831504ba095c01082810d6a291c5f18075072a050c0ac84868043097401083b7214e41f419b9180832f0da40cb908f0891008635a93e5076e18aca608049041208b4051805d26b64bdc3ff94af0f520084153839508d6106c4988296845b18aca6091df0b7e2fbc01193e5062a0ed43a283b70092082412e83f9045a52bc99182a708021ffc23584510f4e00842258931089e27c44ed8a47052a0c8c2a982f5222d0ede8ef82c901490ed63158049081e54243159323062a143c29085272782477ca608049041216fc5f7935b147252bc35a8023090e363c14b87ff10ce112c499857d034a251418443a58c3600ac00883c4827304e42d843a39fa63dd419b8f6683a701a40e9439f8bc640621cbc347065e3e1a1c0c27d0b7e477a1bfc1bf0b310dc63a28c6b02da062a1b0c1771b7509665088027007a09e20d0c1a104b10d6e011832904d10d66801833320950baea9a82ea812344648088beb058a0244786430182261ce20adc91702b50b7e6c780cb18de2fdc1808aaf24b631c41ac937b05be30b40f1815118d20dc460d435986b201e40118a4f05f21c4a1acc0cb06ab0d5492d8c7086ab0b7c1808aaf137e2704996935b18d20f6c1798c2c8637105416943018282032a16fc0d105bd0bce0088d8c85bf31a401184a3149d0a5614b8886829b0c0c0a6424380d216020fdc5030a6607ea0dec201040e40020c9c02301c905d661b819714f105767d6842d1cb1053675084350fd9051e68e82568267166c2ca8c028203008c51a40bf90ea56ca053c417225d025620a863a8127547c4ea82eb09761ea42f74079814e024c5958023140607e46c781df012a2c6403c8b410b36241c45d9249133a2c2204ac0791b1e077c0498b2b16121b8c0998095166615340118a0303f22d04122859b120e073445e88bb070a225c4768b130a02475425e84bf16922cec31b88570f3e10e422388811641025603c8023140607e40498b2b1682166c04a8b49161202fc08081df048a241c37188bd117623e492487cf24de2c641ef91d507fa2c4c1c1953e8203159438d8100812b025458440bf9682024c2aa8b2a812b2d040498b2b02be02540ef884d097a15542ae8695130902560498b2b0dce04cc1e9859b0046280c0fc879d120e42bc2ab8385117a)))) (q (q (ReplayFast.packedGroup 6 0xf2c78e8f0d23be541c79a82c91de20cdc77c411f808e053a086cf371e6a043414b80091d9e25ac1a9882311c6208491495251e5a117479987710d3617e42ff864d0b4904360048ecf09fe3ccc79a829712d611740a98f2c81ff03cc14b802d10de2084914806b01821b3c00b82631e5e13d4799845d1e5a549479a40e582260394797939f01f23cc429980c081f310d472340f3852e004421d40e5821e044c5bf8f2e805b04ac625802d01d2391a070c43508523ab205fc00902b902a69c7864301522be415c8540810b021474640ad892609f407286b2810b11bc74740778c4a01da009c39d0025005637682d3051a50d2009c0130e8a4f442908627258e061a009c4630aca15ac0098085002a2f9c07c8cbd0d9e11741b54085a78232f4079401597164f44301845d197a55ea009c463039611a400985650ad61904056902b1dce10b405f8e6c802715b40118019010a1f443a4954d1876221415681490d1a0abc3678627056e004c00a80170bc2096412d40ad88c615942b5864108d202b478690fd017e10b474840ad88c611a42b2856b0c8202b4794842d1c8e4f0407040ad8ada118c0e58469001215942b58641017e11740568f2a817f4f0405f40ad858a05741a380ac81c315ac2b28cbd01c2118c07980f988ba47a4abd8be70c062e2a079d2c708c61174ac540e1997a072c2b5856508d2008c395864108c655340428009052e27b462580e1258e117430c80bf1d9e3cd47738f291e6e3cb44b584d70c660804201865d103a3cbc40d92bb0d823c0205fc56b258e181c30c845d08c6072c2348023197a55340428009189627b42b286410e5603cc7a8903d205640fc819863309ae100c043865d206e4aec27081bd08ea15c405f88c681e715ac963861908c6072c2348023197a55340428009189627b414b872b01e60ddc88c40f3839600244f6846918960a5c437872b279103862b2856b0c8232f40e5856d08d2008caa685190aea184404282f708ba030416280ac81af011c0b040b392c61df2012c55f004902be0f9856f0009027e5c98b8c81331e9c29a83c0810b124c38f40738f56027a02ac5712a36226c2c88a7e807f1aac895402f861a139a015c64d0ca2077a004c00b052e4f44004851d17164f9430186190c0e14ac015802f007e11a422e8675010a00fc3b9903f1e6e45cc1ba806500660b840d583cd103a208414285a923ca42b49598179088645f4236944700e64f4c02a80d6805f0a5c00580090a3a4f449f2852b005e11a433a80ab0a3a11a49f2845d010b3cd481e9171010e084c0bc9530805f00ac004851d27a24f94295802f08d619d404c80af2312461481e86f7036e208c10a8869010a0f5c85583a105b24a6a057c0090a3a4f9401780ab8d6a0b6402940999dce3cd41e78952805f00bc004851d230a4f948f193d1231200ac2958b8b0c32004410b882311c6224c8bd832d22ca10b40bc8ebc805f002428e93d100564f942958b8b0c3200bc81f801108be40cc81d91dd11ba238c04c903709e64a4204cc32d205610b40bc8e6c805f0b0c35589528057002428e93d127ca14ac0078ea120424524a468821245200ac0178f1d08be549489d402fa2920b1455089528057002428e93e520424f44295800f1d4252344109229104a1fec40e91e5005e45248a58dc71716181c30c812b0ee2451c234845d0b423c7433a913b0b5203aca2c80872b6648cc95981f901e615dc35f81b90eae2034318813c80134f44015800880df004435593c680a30d3c9af402b873200ac9e8928324b21de40ef805118a63154176907d230640e48c085cf05861dcc36d8953080a1a848b68b2908ba1e4a028c1df27a213ac291879300a20a0c034855b1195014662a81de807f268c363402b805600fc0bb93d10a2213aca83811f05b2117c6108122807f00ac01f839b002200ac023840f0c0600fc037938f27a203fc0bb95070b5e01440348469159e326c11840518e56080c028406f86e6090c4a1405185da460c75c903923023cc401787730dd2042a01fc02b2a0e00fc35a81eb00f20b645b684690bda314a01fc047081e180ca838023007e0b6408f403f80d2466c48b803f129e0e4c195824880574f44004c00927ca0ac2004d3d10e8a4f445cd93d118d603a40288543001210d475f4009a7a231ac291805101d2002421a8eba80134f44635805101d2144427580090eea1dc48a4400981323a848a18f1d07a21afc01585b911de1fcc3fd806f00120b3a04cc01101323c3488990a3036e1afc05587f911c616e204cc3450bf223c43f7838a80a3148c2759145230600148bf83450eea17e4478886b0a863cc40db801107b1002e14b800b015e4f440968099000a460c02884eb0a4614448bf91770d7e31ac0599181270e23c441394af23064604310903906920382059c0af230645dc35f80051e62004405990390692214a059c7dd0581014605793d10132460c096800527ca31ac3a28050815b15d406082e10b6d026612180470a3a1ad49f2812d27a202640e4846908be2ffc0b6817904fa01e468e9553171200bc06b842d0165026609680990a3a1ad49f2812d08ba05e413e80791a3a1aac79540998a3a4f949e880ad171618640bc80110d6a09f408680f900f256440ee83cf2aa627f473c84f30b3e02648bd412d82f602bc9e891832302) (ReplayFast.packedGroup 6 0x3ce93480c584d203b407981eb07ce0fa41ed81c3027e03140ae82fb01f103166c781af0dc2044417d816702a203141c7816725260d5c095819d02850446370818502a2053c1c7929306ae0534088819d8aa2074209fcd8f035e1ef43708387060a0be40eb81f9178605443c08bbd05be07e417c83051b1e06bc3de838f033a4a4c5e88c0f0b3a0732079c1eb027e03b403c83e701e504fe076813e833b157c556413f9b1e07ac1f483db042e070c1c78d8f03be1b84103807925260d5c0de8ac5033a0742079ca6d05fa05b200ec323064a0074a2f40cf985e0b9c3664077836e19c2037c297003211a48c2903b061e25ac4109229128a117c00880f280070064001825504b60962001c01913da000c03b903b207e40dc30e80cf11de23a4475927b0fc648a4385802d207a1dc403780c38032092c15440778032000c01a89ed0c3e01dc130911309ae446a03bc61f0032000c06989ed027e00d4437882311c601dc061917a8007034c4f680631f7e3eec7a882a70c3a183c47388f11116209c43780031896078422f85731f61096e069801913da187c09f87312226063c88b413f827e45f212cc66f07c50956198901084931abcaad40a58d6a251403c40238046029207ac65501e902b601180ac832f19540cb40958caa02520bac65502e908f632a863a8477195463041218caa0482116c02305010556011815480e31954038414b8046052a0e0c0230381089e01184588437008c19c421780460ca210ac0231265084e32a823a841b19546cb420b8caa1c52094c6550251081e0118ab0840b008c12a420380462d320e4c02308a5070e0118a30837b008c25841b98caa10820dbc023160506d60118a20835f008c24f41a58caa185a0d0c65513cd067601189fe83371954847419980462a9a0c6c655182d062632a91c6830b008c51240278caa009a0b8c02313e505b601189de82cf008c5214161804627e20aec02313c5053e0118a22829b008c515414380462952095c02314c104960118a008223008c51440ff8046281a07cc02313d503160118a3c814f008c5344093804628b203dc02314c901d60118a5a80ab015459f889b167101ce053901a80772aac1cb839e80434f44020401980e61b9401d861326b601cc0be825d25ee1e9c95087cf265a4dac4d3802100460064062807b01260d2c19980f905d600444d3824b00ea02945f783db064a0c8c0b386bd2b7e0d2c30e873101fe1aac322956d1eee3da423d82dd040a3eda07fcacb14ce326461e84a303c503e616480ff022102960b886e1143d01ee309936b014900660398613134e05f40b9807b26b64bdc3e78023003227ec34283ef018a0b2412e87a72542284c9b5824b004201d4052c18b0e62024e010807302fa03e203ac09307c60cfc860908b00ea415a049c34b06663e1c7ae8f6d00eb1aac0924073814a363c010803b04ba008c039958104e2272c0cd8257182203b434083db07d20632039c543004200ec0118019030618ac8e782d70076008c010824d01da4a4c8d5885d030600648e384010f5209741af84770989008601d825d02f205dc76d825701da008403f9503044e18a41b080570592181c174878f06b500860768edb078605dc0bc80690046150c0b5812b0076097400c807500421f742318d8f08ae18ac9f291df0a22124c0a680930e12050c3ff8be3029e4a4c1ed80730296062420885bf25ee1eec011806b02ce057421b8871117e177c9c183b282bb154c40a81b4829f0a84592414d80ea03b476d81770046150c0b5803b04ba0064640837903aa0c7c3d383af049e1bc4985819d116e01ca0a4cea90d56004430d81491c8a04c423184571d4e3a7c32e923311ae237c8f287fb28563a8c12184451c7e0eb49f64045808a093a0a4c465026104f614c80bc8263052409e8e87026239a4750814d1d521ad40088053043e0c0c11181cb0d9e145c7518ea71d56070c2f3414d82624a0c73441499d421ab4754413d827a047c0a6413d829a3a840988e69009218ac8ef86b5119e4f940e586e52ae23a9cab48c43034104c609e814904be3a8410881af053e3aa43548303103211a40b486671d4e3aac75181310bcd05269bc813d8d6a014c754413b8d6a01e2098c00f06a60cf4222811f1d0d04b622e8e8e8247014c897411180a63e1a086c10d1dc61194810800f092d0436813810d20420284354801105b21ad405e410d801e39a422b9027074a407a07fc29b239d03e602080e881eb00e421840f3a46645ba070c0e116dd039620e88d68183189c2d1404d8c3e0132055c26b033100b600b8f31005a3cdc3978f3500123b3c0168f37052e02ac773896b104a49ec56b80171e6213f468681111e02003441188e3103a47941f28f2f0bf21dc4799845d0a123cb407a8e82815703a47238017086a3cc2016c0171e6200b407480f8805b3b9c0048ecf0156039401640ab9dce189c0048ecf002e3cc41a3833b069a3c347808f1d0b4610d42148e4702623ca2016c0091d9e005c79880f309d64ec407c401780123b3c01693c101823cd40868ee71d9e00b428d86270d9e005c1318f2f022603fc78682b51e020cec07984f51e66511405540ff9d9e00b4367801704c63cbc089810d1dce4f04723834701fd043676786e5005b3cdc0868ee70c3a03a4723802d0396088c7998f2f047a)) (q (ReplayFast.packedGroup 6 0x4f0402f8003852e000a02fc05f0abe211c35a817907c61a3c17893f102020d4c119405fa78205e4020803d08d6017c12580c30146137c068816302a9017e9e0803d00061aa416f934d134e08b2020c6bb07c50086018804102f200c400f805f04ea00843a2800508c6119422b806703be0a44059837f0155019e02f8256808b0d4c1f1401f808a446400f804b885e0012024c05d007a4ef49cf862726b2093424a81971231007e018804522324f0400f81790092028c2129102809340641f18353006a092c4b5882524f6109488185892a1e4482022c031008205e4018804127a2017c3a28367062e0462018ce9900963a44045804507c6021c733804b1d22021474780311d26019c27a81108063012c0438e67014200c474d8e9108c60122018c0851d1e01141f18031010e399c0258e910c4217640a484631d2e2f4c0d982930fba39f2022c04b1d2203a40438e670c56012c74884631d2e150c721865d27a23a6c04b8e85008a4d94288829f1d2611c44394097810e399c315804b1d22118c74b8517000a4f4474d84f90cba150c7218d991d260a8ca15408784224cc40258e91010e022e2328e42810f012c74880851d1e06fc03340858096115c748406788c63a5a025c4931d321aa4025811c809f186c11491a88097012c3ee80c68097012c74c84930d520472025ce991cfa021c249862b00960f8c2a18e432506428c12586ad125e0a942358e7705b6109474693ff00ce06e406b809b012e114439b80a88097031c0438e971d32012c5e98e9b2972390c30d86a9036600c4027404b810e3a5c74c80851d1e012c46f87fb0116117c721408b836600c4a5e404b818e3a640458e9b2972012c7214085818e021c2498439010a022c74d94b908d5022e74c8087057a3a5a042c439018e021c74b88d711be4794459808b27de11b404285731d2607ec00285dd09f6169ca578e42818f124c04380c708d63a643548543023b09f4998813a818f05240438e971d32124c354845f0246390a043c12d08d2390c04383e300623a64354861b0926428c0088972810f031c043814900260f82043c0c708ba3a3c2768e8508d2390c74c80871cce0cd428640c788d204740238523024a04ac12780c6825704947338e431d321434096412591ca047623483e31d323a6c31084931c8600c422e8e8f21460044356897280a70a6402940499d2e390c08e83e3036600c430d804900221aac25c804f1d1e39f422b8a390262048e85181a8822322b418040e988ae3a3a043c2c70c56124c074845d1d1e021c91a88df0ff6130c13683e2820705640c1409582e60252030c1f100c102663d9809881ff189c1fd401f803e3b0a07ecbe3018903e61258192809f0acc02740f5806204da073c3cd03dd033e1a9869a80c301841a840c78de6109a05ec493042902de034820c802b0b4c067801480b311a40b48792807f07ac1cc81eb26d603b46dd837d07f203e46ed81eb00224a4c01f854700aa2f1c3b0823702be02dc243403f802202f407c81eb00b22e9c5d288ff0dc22dc456f838507ba048c002870724ea141417f803e80b3004405e80f903d603f4063805916da1cec02a863f044e08dc0739311271e057c92380f5090d016607e80c7002202f43e380f903d60154081822b046a177c45e88bb10a223b43268b7501fe01642af8b990e2e055c9bb833306d903fe1e180530efd03f600880bd0c9a2eb2063c58b01f2376c0f580110b3a03f403481d30a86522c0e380c704fa06844fd80e7020618fc0fb89ec81f3004407680bd1b1e19341ae40778392128403b40e3a57205fc619818881bf0bd488d90bb067e0f8a06ac00503ca0d62066c9bd038a3d5205dc191020102ce5648735063902ae1d48c6480ef128c07c405584ea006413d401b818a07ac055827f050e006c16580df00f201dc58e8aa108ce116c355812b22ad006e02a86b500f2133c05580b300aa07ac062828704fe006c3388b1d03d6031414381dd154203340a181f480ab07ac06280ab050e09fc2498671163a0c446c781df01be01e405980bb014601545a2813f0a8e154406a8b3680ab01e40f580c501560a1c13f84930ce2363c0ef8055162e044453940559b1e077c055827f03d6031414384930ce21b840518245163a0c443a995cd10be240c3bd821b00a902ce0f580c5050e09fc092816d01fe02cc0b040bb8156124c06f81eb018a0a1c03c827f0ce22c7400d80e3019a05344cc8be7017505360f580c501560a1c0a1c3f7071e033a09fca7f074e2d12066c0c5008e1bc408d8c07031208fc1c780cc81c7052435580f11e49037e98d80c48157006c06281eb01be4c4c8fb80e3041204fc16980ab00322f9a09fc39101bd04ae118805501e72c7c1a140df80f2363c015401b818a07ac06f828926224c4c31680c501be07ac144801b0d26244c989931114ea18fc10c80e1023e2662062c0ed018a49a46c781af01e607ac0a0925b038606d40958079037a0bf40b686af022104ae0f581b524b6070c095838f028203cc06282fb05f2095c07c93ab25c60f4c4d6412b818a0fe2079c0ed01e60314934812b181e0532095cd8f035e03cc095864f012504ae06281eb036a496c0e183f9070605046c781af01e6213c0eb40f39b1e07ac0ef817101e62bcc0768079094e06d40a0925b14da070c088c6ab2a79) (q (ReplayFast.packedGroup 6 0x2a643268084804716740fe87c1018a009401180c3012e1b849ad83db0122078c07b80e6804700942538ac50eca031402b80230dc2014202bc6ab0f2d01460178bc4809b0b6ca064005819a0012022c0fb009e11aca4d83db001900a61d881d5180d006e01f800124b6363c28f817b07f20f6c2009293008e01a48e68179004a145c220933100be006c0148203032a041403d849a80131cac0044043820e009200fc01f203201148974027832200960138025265a02a2014c141005101061cc8054804f009c128402f87b64d6a014c01b1849009e32680af002204f40138029011600bc040807707b60f9c05082f3014d00be0138011027a00a4045935b010201dc062937b01420bcc0a080a68053004492d813c804f363c61c8098804b1f6ca3e400d80a20b52004c6530195000e00180012072117c214902b01460e6402440038012554c81f80371ea20a5c0008079207213f4063842900de40ac2c5805d108e14a428580b109a6023c013400188ca003414b845f08d200442a1800309d6146c28e8503009a16ec0128001207649748c28e5b22dd000614b845f00523ec47a88fc11f761dc42608573000100a614b845f0052478c819903701ca2972014c035031e13048bd4025a2e640fc8c4822f00c5000e232800d052e11a400181eb014a03240b4802507d20372012c9c50461000e1cc854300221194006829708be11a402186cf001227b40208ce90c061864303800300fa0e34012806b011a1624005803f005e03246c7856f0316485456c825504b2019401a882524f6015c13a815b047a3bcc090810f0052137416d82e3026a04cc422405780fe031402b81e8804b363c94981448007002414b800301a60092020c009052e13ac2818003004b16ec08e400d8a86033c006845f08d2119402186cf00b20554246802502f205f405d4025818a01d41128094801b010c232846908be150c01f80b902d2033c00680b702aa02b402080ab238209dc05a8c4f015d0036035817902aa0034357848d05e205f411e8ef3001603f48e0957b0b12076c01280c7048e02ba067c46508d2271204ac61101b21dc406d407b81e206ec8df86ea80eb01ec25184a500e901ee04a84a100f5032e0158078801b03b4006402381da008a056c0ed0159031e07682de80f303b403c40c381da032a05ec0ed029502ee07681c0816f03b407c40b381da02f2036c0ed00d902c60768308815f03b408040ab81da133a054c0ed0515029e0768a9a814303b45f2409b81da30f204cc0ed1815025e0768bdc812b03b4053409381da024a048c0ed1785022e0768c12810f03b45eb408581da2a5a041c0ed184d020607689a080ef03b44d2407581da3252039c0ed17bd019e076807480bf4cc4040401d86de0072028c53905a1013e076863e809704bc08f85cd12a101062a1804b2aa60102025c00901da150c12f86af088201e2020c17b0239008608a83891039007e0e281d920a1005e777833b1d89004e16c803e800f197412f8011000e2452005c031003200c400f80210026012c005400d80fe27a4347400b80260a5c0058009220e1974808800507c600d400b81ab009e537c40e800d0e5631ac028911309e20102028c0ff0eca1bf2020d107000a01249cf816521fa444c49d9116801b40441f18035220e005c0d5804f29be20748f2865d0c360014020842921fa028c024850b223627b404193c511f604240069113222e1424a268e82809f404414f82c5012206640164041807a13ac27e93592235005e1f19011000a03ac0168041002e13ec2349116802f4044075802d07c6013c88d80170ee201ba027d01107c600d430d805f00221c02020d01101d600b41f1861b000a1cac635862708d2445c26384fb001e168c85d818127d5002e808829700260014005911b08ba445c02083e3006a13ec027805100bf079c089939f22250146a17845f0059013e22f854a8083004c00593d12235002e30d9011052e0014397845d222e1dc427c8017001643cc1618050802f1b6480883e313da0902009c013009e0104808845d00120f8c14b91170ee2033c2ff845f0216005a020c04f0082028c2d9845f0d521094119845d20c6094c03340418d520d949e0803d0496109422f845d00ce01740bc858900be02dc01383e30082043c2e387e1134e01dc0d9901680cf08cc7849101058a255a02fd3c102f2162402080d0809f4f0401e911b084a117c22e91051e2e44b405881790b12269c0e983e3224606cc10780d100ed004e9e080132236013c2129104809f4f0480d817907c6444488d805f1e2e11a489684c7001e023401a803d016201742c4824b134e05cc027819f053e01cc2468205075e04e202fc65d0d520b1424086c50496028c882401382f20f8c02f8013052e4044883815312d5004e28194a10c0e16240bc93c1007a004c01786b50d1e058c09380ba805f17c415587a5057d004e2348589046605e41f183530d5200bc125896b104248a49e087590026019c0148aa90b5619f2033c5032942181c301858927821d6401e809502c6026427293451dea3fcc33d86a10d1d00bea5086070a06137c2f28057005d017e0bc83e3007a017c234851502e6004c033808503fe404c27b80d105be02bc4428545134e02c2042c353010a44242868f0e810b16ac47d4067802e05bc808405f82f2) (ReplayFast.packedGroup 6 0xfc0008d8f0006002c133826504ae496c4be8005000e00c49d6838f07d9001e00280030012363c0158077005e026c005825704ce0094998801d071e005c1898082800b000c14a800a8003000c9418001004a003400182d9000a006c0bb806900f6015c03b80dd08ca117c0038147163900160008025001a363c001876900ee001c00e8257019500060019283001e000c000801b00f6090c5ea825700f201dc01a806100090006007800d000601dc008800100f6230c92780650e1e0012000c00f0022003400089ab07ee0e3c00a4011804a363c0018e5d0195003e012800d000600640be84df02ee028c01e838f009100360068003250500366c78003001a011c00d806f03be0eac02f400d804a363c001800d2662032a006c1f500074d6c001801b001a010400780190442004422b82c9280a14e4023823a801f010400680030036011c03d817702d6016c012824300420144105853f27a2363c06a929303e50036001801b00820034164806504861852006c0410006006c02382430c2a0194165800e80074d6c00193e5001a143c009821f044200646c780c1004e004422b801f0b7a1be4027819b0252124200fcd8f001a030400182c927ca087c110801f04d6019c01c8022804f363c00680c100060b2400c8065034e00e41f4802387ee0c1a00fc0030032061c009c00d0dca000a006c399000600640c383990006087c1108539003209ec9f281cb0446007c011800d0086004c0038213272200e4022881717ce123a009c0030a72088410f801f0ba6008c006809d0cd24f9402181cb003209ec0268013005207b403981a480470f6c00182c9003e4f94012801900460194019851901b202cc1a580be8047000c29c8025043e007c9f2801904f6266407180530166037a00fd35b00060b2400c821f0a724a4c071804e800b00ec8e5802c80070e6400f802504fa009c00180370002001431383ff004500162178004804f09f400f80272782059408189d90479009e13e803d004a0b4c02a801f004e27b44d5842f000a10ac02e804d0cd6016200fc39908ca09f401e80551b1e0b641698be3009646ac00f939f018226e40318615252602f200fc04b004a0b4c16c801f004e1c3c35580750112031a025c02505a60b6413e803d00aa016c23181f70856012c0e9801f004e1c3c02e80590d5601ac3028c430b7e01b2024c92d24320c8c19389ab0c0e11a4a1040238c4e4f04232845f000601240388154801f003c0114007877e008a001c007000501ee00385f280ef0b6c0624075800e027a039c175004501be003868880d70b6c254406789b2008a032ca750045018e172802280bb2e04011405985b60a7202bc0070219014e16d941080772754011403985b603f201ac0072aa500ce9888022805b0bbc01140298472008a00bc0071cc9004e11a8022800f097c003800a802303842178b6e800f001c1088aa2801f0b4c171811705c9002e6c780ca800f002c0088025000e00a41088013001e4f0423293fd085e1d8a003c02d27a200440168017278200f4108935902ca00cc232845f01e60094008800f069a55b401a8039085e10a47d88fad000e11b424a40399f7a3f147e68fb5000e15cc24c8066806b018c7e7403385b2014c0d8402d8052002e008802500d6003c1a081770015004e0088211002500a600880250992003a008c21100220084012806b27a205dc1f5800a804305ac0bb8028802f363c10e40118422097c0128057278200ec01c801708ca4e7c01e8011004255b40328079027a09bc1658a9f00463d942178f71066e3d8a010c61f0422097c0128057278200e400b846508be004419d870100b2208402986ab24520b2c91994372119005e01d805700724f0401e9359273e05942758035005a115c012825f00421aac03c826f002e48740d68935103a3e047da8fb311164f0a00bc61f04023b1c00b8ed11daa3b3431a84070d86510c32e93988043084476b8f8718923edc7e48021243900b6108802500ae4f0401c803500ca00b4019805d243900b6016842f1da501965da8063885e3f0201ac057042200e401e935909d605949cf8011004a097c19d803508ae018c3118701104248a441295251dfe03d486740639e064384624830121a100d6012833b006a015c10880392782004412f80590c461c0402ec8212452188c02b821102ca014c355891513b2195c12f8211039e421202ccbb5085e436a02bc03b004a097c108861f00ae14ec02986ab00f209bc02c8063067a3d7402e8ec705960cdc341405d804a004412f81a3035a2084370898080b30d4c38140578076009412f805700b21194234805d00f20e4c90c852904e6031a02ec24906a655b202cc03b042200fc4d58399071e19da02bc17d0077015c12f8211004a00ec355807900a601ac005832f038a4f041a38f850e6a040c11e81ad01723b1a02bc02500d6002c0e280399b1e0302014c02900a200fa014c11b0072093c00d818d095e016c014405188260c6a017d37b0047363c017805700a2008a02bc0c5265a021c3268bd88047008c5f04051804600bc3268072805f1f3c97b80c48047008c017801101dd00be0118093018a05040ae802f004a061425081e28047008c028814100222d62028c0230c9a050406140238046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35980 : (runProg 6 (evenMask 217) (s35980,get4 s35980 0) p35980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h52 h76 h88 h90 h96 h98 h100 h102 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35980 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,Z7220,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4780,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z5575 u90 90),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2524 49),Z6628,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3684,(R Z7381 u118 118),Z194⟩,⟨Z1025,Z5073,Z1025,Z1025⟩,⟨Z2015,Z5860,Z2015,Z2015⟩,⟨(R Z2779 u38 38),(R Z6791 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z386,Z3868,Z7656,Z386⟩,⟨(R u24 Z1195 24),(R Z5228 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2159,(R Z6095 u118 118),Z2159,Z2159⟩,⟨Z3008,Z6964,Z3008,Z3008⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4305,(R Z7825 u118 118),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1393 u95 95),Z5362,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,Z6332,Z2342,Z2342⟩,⟨Z3203,Z7099,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7241,(R u65 Z28 65)⟩,⟨Z903,(R Z4799 u90 90),Z903,Z903⟩,⟨(R Z1817 u97 97),Z5643,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2546 49),(R Z6668 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z247,Z3733,Z7443,Z247⟩,⟨(R u24 Z1077 24),Z5125,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u36 Z2047 36),Z5955,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2859,Z6832,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),(R Z3919 u90 90),(R Z7676 u118 118),(R u65 Z447 65)⟩,⟨Z1277,Z5289,Z1277,Z1277⟩,⟨(R u98 Z2179 98),Z6147,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u127 Z3057 127),Z6987,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4409 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1447,Z5411,Z1447,Z1447⟩,⟨(R Z2369 u38 38),Z6445,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3239 63),Z7121,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,Z7278,(R u65 Z67 65)⟩,⟨Z964,Z4845,Z964,Z964⟩,⟨(R Z1893 u38 38),Z5820,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2635 113),Z6714,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z287,Z3762,(R Z7576 u118 118),Z287⟩,⟨Z1093,Z5185,Z1093,Z1093⟩,⟨Z2095,Z6007,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z6877,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z486 76),Z4178,Z7711,(R u76 Z486 76)⟩,⟨Z1299,Z5307,Z1299,Z1299⟩,⟨Z2238,Z6200,Z2238,Z2238⟩,⟨(R Z3119 u116 116),Z7033,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z702,Z4663,Z702,Z702⟩,⟨(R Z1499 u95 95),Z5450,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u102 Z2391 102),Z6500,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3267 63),(R Z7156 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7332,(R u65 Z127 65)⟩,⟨(R u52 Z985 52),Z4898,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨(R u102 Z1959 102),Z5843,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2719 49),Z6748,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,(R Z7621 u118 118),(R u79 Z341 79)⟩,⟨Z1155,Z5204,Z1155,Z1155⟩,⟨(R Z2130 u97 97),Z6051,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2978,Z6905,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z550 79),Z4245,Z7777,(R u79 Z550 79)⟩,⟨Z1344,(R Z5332 u90 90),Z1344,Z1344⟩,⟨Z2274,Z6248,Z2274,Z2274⟩,⟨(R u127 Z3166 127),Z7057,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4752,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1534,Z5508,Z1534,Z1534⟩,⟨Z2476,Z6588,Z2476,Z2476⟩,⟨Z3319,Z7181,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7226,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4784,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z5580 u90 90),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨(R u113 Z2529 113),Z6636,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3694,(R Z7397 u118 118),(R u1 Z212 1)⟩,⟨Z1052,Z5081,Z1052,Z1052⟩,⟨Z2024,Z5864,Z2024,Z2024⟩,⟨(R u63 Z2824 63),(R Z6816 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3876,Z7661,(R (R Z403 u80 80) u88 88)⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z5232 u90 90),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R u98 Z2167 98),Z6103,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3015 u90 90),Z6973,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z618,(R Z4314 u90 90),(R Z7832 u118 118),Z618⟩,⟨(R Z1418 u12 12),Z5397,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2347,Z6348,Z2347,Z2347⟩,⟨Z3216,Z7106,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7247,Z35⟩,⟨(R Z915 u90 90),Z4807,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5685,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u113 Z2576 113),Z6676,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3741,Z7470,(R Z270 u38 38)⟩,⟨Z1081,Z5171,Z1081,Z1081⟩,⟨(R Z2054 u38 38),Z5963,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u52 Z2871 52),(R Z6837 u118 118),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z455,(R Z3994 u90 90),Z7681,Z455⟩,⟨(R Z1286 u90 90),Z5294,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2185,Z6155,Z2185,Z2185⟩,⟨Z3068,Z7002,Z3068,Z3068⟩⟩,⟨⟨Z669,(R Z4414 u90 90),Z669,Z669⟩,⟨Z1469,Z5415,Z1469,Z1469⟩,⟨(R u102 Z2376 102),Z6460,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3250 127),(R Z7126 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3564,(R Z7285 u118 118),(R u98 (R u65 Z71 65) 98)⟩,⟨Z969,Z4880,Z969,Z969⟩,⟨(R u102 Z1900 102),Z5824,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u52 (R u36 Z2657 36) 52),Z6726,(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩⟩,⟨⟨(R u102 Z293 102),Z3769,Z7584,(R u102 Z293 102)⟩,⟨Z1107,Z5189,Z1107,Z1107⟩,⟨Z2107,Z6015,Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z6889,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4190,(R Z7716 u118 118),(R u76 Z498 76)⟩,⟨Z1303,Z5311,Z1303,Z1303⟩,⟨Z2243,Z6208,Z2243,Z2243⟩,⟨(R Z3123 u116 116),Z7040,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z714,Z4686,Z714,Z714⟩,⟨Z1507,Z5490,Z1507,Z1507⟩,⟨Z2401,Z6507,Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z7161 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z7338,Z139⟩,⟨(R u52 Z990 52),Z4902,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R u102 (R u98 Z1968 98) 102),Z5847,(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u113 Z2745 113),Z6753,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z349,Z3843,Z7626,Z349⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5208 u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2135 u97 97),Z6067,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2986,Z6912,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z557 79),Z4254,Z7790,(R u79 Z557 79)⟩,⟨Z1364,(R Z5338 u90 90),Z1364,Z1364⟩,⟨(R u76 Z2281 76),Z6265,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3183,(R Z7066 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z741 15),Z4764,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u96 Z1541 96),(R Z5559 u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2497,Z6600,Z2497,Z2497⟩,⟨Z3325,Z7187,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7231,(R u1 Z18 1)⟩,⟨Z864,Z4791,Z864,Z864⟩,⟨Z1765,(R Z5584 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z6648 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,Z7422,(R u65 Z226 65)⟩,⟨Z1063,Z5086,Z1063,Z1063⟩,⟨Z2029,Z5868,Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6822,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,Z7666,(R u1 Z414 1)⟩,⟨Z1235,Z5243,Z1235,Z1235⟩,⟨(R u98 Z2171 98),Z6120,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u63 Z3024 63),Z6977,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4342,(R Z7842 u118 118),(R u15 Z630 15)⟩,⟨(R u96 Z1427 96),Z5401,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2352,Z6416,Z2352,Z2352⟩,⟨(R Z3227 u118 118),Z7111,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7264,(R u1 Z40 1)⟩,⟨Z940,Z4812,Z940,Z940⟩,⟨(R u36 Z1836 36),Z5694,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 (R u49 Z2596 49) 52),Z6688,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩⟩,⟨⟨Z275,Z3746,Z7482,Z275⟩,⟨Z1085,Z5176,Z1085,Z1085⟩,⟨Z2065,Z5980,Z2065,Z2065⟩,⟨(R (R Z2906 u116 116) u118 118),Z6852,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z477,Z4030,Z7697,Z477⟩,⟨Z1291,Z5299,Z1291,Z1291⟩,⟨Z2214,Z6167,Z2214,Z2214⟩,⟨(R u52 Z3086 52),Z7017,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨Z1479,(R Z5423 u90 90),Z1479,Z1479⟩,⟨(R u102 Z2382 102),Z6471,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3255 127),Z7145,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R Z7292 u118 118),(R u1 Z100 1)⟩,⟨Z973,Z4887,Z973,Z973⟩,⟨(R u102 Z1907 102),Z5833,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u52 (R u36 Z2666 36) 52),Z6732,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,(R Z7610 u118 118),(R u15 Z308 15)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5193,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2112,Z6027,Z2112,Z2112⟩,⟨(R u113 Z2955 113),Z6895,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z4198 u90 90),Z7723,Z512⟩,⟨Z1307,Z5315,Z1307,Z1307⟩,⟨Z2248,Z6216,Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z7046,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z718 u80 80),Z4713,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1518,Z5496,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6572,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z7166,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3656,Z7349,(R u76 Z172 76)⟩,⟨Z1010,Z5060,Z1010,Z1010⟩,⟨Z1980,Z5851,Z1980,Z1980⟩,⟨Z2764,(R Z6762 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u24 Z365 24),Z3849,Z7635,(R u24 Z365 24)⟩,⟨(R Z1181 u95 95),Z5215,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2140,Z6075,Z2140,Z2140⟩,⟨Z2990,Z6925,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z599 76),Z4282,(R Z7801 u118 118),(R u76 Z599 76)⟩,⟨Z1371,Z5348,Z1371,Z1371⟩,⟨Z2295,Z6280,Z2295,Z2295⟩,⟨Z3194,Z7075,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z751 79),Z4768,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5566 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u80 80),Z6608,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3345,Z7193,Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R Z7236 u118 118),(R u65 Z22 65)⟩,⟨Z887,Z4795,Z887,Z887⟩,⟨(R (R Z1812 u97 97) u100 100),Z5634,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2541,Z6656,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z3713,Z7430,(R u65 Z237 65)⟩,⟨Z1072,Z5100,Z1072,Z1072⟩,⟨(R u36 Z2037 36),Z5872,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2849 127),(R Z6827 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R Z7671 u118 118),(R u65 Z437 65)⟩,⟨Z1260,Z5255,Z1260,Z1260⟩,⟨Z2175,Z6139,Z2175,Z2175⟩,⟨(R u127 Z3049 127),Z6983,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4358,(R Z7851 u118 118),(R u79 Z646 79)⟩,⟨(R u96 (R u76 Z1437 76) 96),Z5406,(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2360,Z6431,Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R Z7116 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z7273,(R u65 Z63 65)⟩,⟨Z950,(R Z4824 u90 90),Z950,Z950⟩,⟨Z1871,Z5702,Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z6700,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3758,Z7570,(R u102 Z283 102)⟩,⟨(R u24 Z1089 24),Z5181,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2076,Z5999,Z2076,Z2076⟩,⟨(R (R Z2910 u88 88) u116 116),Z6864,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R Z482 u12 12),Z4046,(R Z7703 u118 118),(R Z482 u12 12)⟩,⟨Z1295,Z5303,Z1295,Z1295⟩,⟨Z2224,Z6184,Z2224,Z2224⟩,⟨Z3109,Z7027,Z3109,Z3109⟩⟩,⟨⟨Z694,Z4634,Z694,Z694⟩,⟨(R Z1494 u95 95),(R Z5429 u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2386,Z6479,Z2386,Z2386⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7151,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,Z7321,(R u65 Z116 65)⟩,⟨(R u52 Z979 52),Z4894,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R u102 Z1952 102),Z5839,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2701 49),Z6741,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3811,Z7614,(R u79 Z331 79)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5200,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2119,Z6035,Z2119,Z2119⟩,⟨Z2965,Z6900,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4222,Z7729,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1313,Z5325,Z1313,Z1313⟩,⟨(R u36 Z2256 36),(R Z6228 u118 118),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3153 127),(R Z7051 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z723 u80 80),Z4722,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1526 u32 32),Z5504,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6580,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7175,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z179,Z3668,Z7370,Z179⟩,⟨(R Z1020 u116 116),Z5069,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2006,Z5856,Z2006,Z2006⟩,⟨Z2775,(R Z6777 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u24 Z372 24),Z3860,(R Z7641 u118 118),(R u24 Z372 24)⟩,⟨(R u24 Z1188 24),Z5221,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2148,Z6083,Z2148,Z2148⟩,⟨Z2997,Z6939,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z606 76),Z4298,Z7819,(R u76 Z606 76)⟩,⟨(R Z1388 u95 95),Z5356,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2318,Z6319,Z2318,Z2318⟩,⟨Z3199,Z7081,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z760 15),Z4772,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R Z5570 u90 90),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2511 49),Z6616,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3376,Z7201,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z7222,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4781,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5577 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),Z6631,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3686,Z7382,(R u1 Z195 1)⟩,⟨Z1046,(R Z5074 u90 90),Z1046,Z1046⟩,⟨Z2016,Z5861,Z2016,Z2016⟩,⟨Z2806,Z6792,Z2806,Z2806⟩⟩,⟨⟨Z392,Z3873,(R Z7658 u118 118),Z392⟩,⟨(R u24 Z1198 24),(R Z5229 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u98 Z2164 98),(R Z6096 u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3012,(R Z6969 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4306,Z7826,(R (R u76 Z614 76) u80 80)⟩,⟨Z1394,Z5390,Z1394,Z1394⟩,⟨Z2343,Z6335,Z2343,Z2343⟩,⟨Z3210,Z7100,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7243,(R u65 Z29 65)⟩,⟨(R Z911 u90 90),Z4800,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u36 Z1823 36),Z5647,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2548 49),Z6671,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z249,Z3735,(R Z7459 u118 118),Z249⟩,⟨(R u24 Z1078 24),Z5136,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u36 Z2048 36),Z5956,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u52 Z2860 52),Z6833,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u65 Z449 65),Z3978,Z7677,(R u65 Z449 65)⟩,⟨(R Z1282 u90 90),Z5290,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u98 Z2180 98),Z6148,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u127 Z3061 127),Z6988,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4410 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,Z5412,Z1452,Z1452⟩,⟨(R Z2370 u38 38),Z6447,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3247 63),Z7122,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3559,Z7279,(R u98 (R u65 Z68 65) 98)⟩,⟨Z965,Z4846,Z965,Z965⟩,⟨(R Z1894 u38 38),Z5821,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2636 113),Z6719,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3763,Z7577,(R u102 Z288 102)⟩,⟨Z1094,Z5186,Z1094,Z1094⟩,⟨Z2096,Z6008,Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z6883 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z489 76),Z4181,Z7712,(R u76 Z489 76)⟩,⟨Z1300,Z5308,Z1300,Z1300⟩,⟨Z2240,Z6203,Z2240,Z2240⟩,⟨Z3120,(R Z7036 u118 118),Z3120,Z3120⟩⟩,⟨⟨Z703,Z4665,Z703,Z703⟩,⟨Z1500,Z5451,Z1500,Z1500⟩,⟨(R u102 Z2392 102),Z6503,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3269 63),Z7157,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,Z7334,(R u65 Z128 65)⟩,⟨(R u52 Z986 52),Z4899,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u102 (R u98 Z1961 98) 102),Z5844,(R u102 (R u98 Z1961 98) 102),(R u102 (R u98 Z1961 98) 102)⟩,⟨(R u113 Z2738 113),Z6749,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,Z7622,(R u79 Z343 79)⟩,⟨Z1167,Z5205,Z1167,Z1167⟩,⟨(R Z2131 u97 97),Z6052,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2981,Z6906,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z551 79),Z4246,Z7778,(R u79 Z551 79)⟩,⟨Z1355,(R Z5333 u90 90),Z1355,Z1355⟩,⟨(R u76 Z2275 76),Z6252,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3175,Z7061,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z732 15),Z4753,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1535,(R Z5519 u90 90),Z1535,Z1535⟩,⟨Z2477,(R Z6595 u118 118),Z2477,Z2477⟩,⟨Z3320,Z7183,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,Z7227,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4785 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 (R u98 Z1756 98) 102),(R Z5581 u90 90),(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨(R u113 Z2530 113),Z6639,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3697,Z7411,(R u1 Z213 1)⟩,⟨Z1053,Z5083,Z1053,Z1053⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨(R u63 Z2826 63),Z6817,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3878,Z7662,(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1205 24),(R Z5233 u90 90),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2168,Z6104,Z2168,Z2168⟩,⟨(R Z3016 u90 90),Z6974,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),Z4318,Z7833,(R u15 Z619 15)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5398,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2348,Z6404,Z2348,Z2348⟩,⟨Z3222,Z7107,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z7258,(R u1 Z36 1)⟩,⟨Z917,Z4809,Z917,Z917⟩,⟨(R u36 Z1827 36),Z5689,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z6683 u118 118),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3742,(R Z7472 u118 118),(R Z271 u38 38)⟩,⟨Z1082,Z5173,Z1082,Z1082⟩,⟨(R u102 Z2058 102),Z5964,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6838,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨Z459,Z3998,(R Z7683 u118 118),Z459⟩,⟨Z1287,Z5295,Z1287,Z1287⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨Z3071,(R Z7007 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z671,(R Z4415 u90 90),Z671,Z671⟩,⟨Z1470,Z5416,Z1470,Z1470⟩,⟨Z2377,Z6464,Z2377,Z2377⟩,⟨(R u127 Z3251 127),Z7127,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7286,Z88⟩,⟨Z970,Z4881,Z970,Z970⟩,⟨(R u102 Z1901 102),Z5828,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u52 (R u36 Z2661 36) 52),Z6727,(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩⟩,⟨⟨Z294,Z3771,Z7587,Z294⟩,⟨Z1110,Z5190,Z1110,Z1110⟩,⟨Z2108,Z6016,Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z6890,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4191,Z7717,(R u76 Z500 76)⟩,⟨Z1304,Z5312,Z1304,Z1304⟩,⟨(R u36 Z2244 36),Z6211,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3124,Z7041,Z3124,Z3124⟩⟩,⟨⟨Z715,Z4694,Z715,Z715⟩,⟨Z1509,Z5491,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6519,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z7162,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3604,Z7339,Z141⟩,⟨Z998,Z5057,Z998,Z998⟩,⟨(R (R u102 Z1974 102) u118 118),Z5848,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R Z2750 u118 118),Z6755,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z353,Z3845,(R Z7628 u118 118),Z353⟩,⟨(R (R Z1177 u88 88) u95 95),Z5209,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨Z2987,(R Z6915 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z593 76),(R Z4258 u90 90),(R Z7796 u118 118),(R u76 Z593 76)⟩,⟨Z1366,(R Z5339 u90 90),Z1366,Z1366⟩,⟨(R u76 Z2284 76),Z6268,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3188,Z7067,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z747 79),Z4765,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 Z1542 96),(R Z5562 u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2501,Z6603,Z2501,Z2501⟩,⟨Z3326,Z7189,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z7232,(R u65 Z19 65)⟩,⟨Z875,Z4792,Z875,Z875⟩,⟨(R u36 Z1770 36),(R Z5585 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2536 113),Z6651,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,Z7426,(R u65 Z227 65)⟩,⟨Z1065,Z5087,Z1065,Z1065⟩,⟨Z2030,Z5869,Z2030,Z2030⟩,⟨(R u127 Z2841 127),Z6823,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,Z7667,(R u1 Z415 1)⟩,⟨Z1236,Z5244,Z1236,Z1236⟩,⟨Z2172,Z6127,Z2172,Z2172⟩,⟨(R u63 Z3025 63),Z6978,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4346,(R Z7844 u118 118),(R u15 Z632 15)⟩,⟨(R u76 Z1428 76),Z5402,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2354,Z6419,Z2354,Z2354⟩,⟨(R Z3228 u118 118),Z7112,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7265,(R u1 Z41 1)⟩,⟨Z941,(R Z4819 u90 90),Z941,Z941⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5696,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6695 u118 118),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩⟩,⟨⟨Z276,Z3747,Z7485,Z276⟩,⟨Z1086,Z5177,Z1086,Z1086⟩,⟨(R u102 Z2070 102),Z5984,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6854 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z478,Z4034,Z7698,Z478⟩,⟨Z1292,Z5300,Z1292,Z1292⟩,⟨Z2217,Z6168,Z2217,Z2217⟩,⟨(R u52 Z3089 52),Z7018,(R u52 Z3089 52),(R u52 Z3089 52)⟩⟩,⟨⟨Z689,Z4505,Z689,Z689⟩,⟨Z1481,(R Z5424 u90 90),Z1481,Z1481⟩,⟨(R u102 Z2383 102),Z6472,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3257 127),Z7146,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,Z7300,(R u1 Z104 1)⟩,⟨(R u52 Z974 52),Z4888,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1911,Z5835,Z1911,Z1911⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6735,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7611,(R u15 Z309 15)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5194 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2113,Z6028,Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z6896,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4199 u90 90),(R Z7725 u118 118),(R u15 Z525 15)⟩,⟨Z1308,Z5320,Z1308,Z1308⟩,⟨(R u36 Z2250 36),Z6219,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3128 63),Z7047,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z719 u80 80),Z4714,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1519,Z5497,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6575,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7168 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z173,Z3661,(R Z7351 u118 118),Z173⟩,⟨(R Z1017 u88 88),Z5061,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2001,Z5852,Z2001,Z2001⟩,⟨Z2768,Z6763,Z2768,Z2768⟩⟩,⟨⟨Z366,Z3854,Z7636,Z366⟩,⟨(R u24 Z1183 24),Z5218,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2142,Z6076,Z2142,Z2142⟩,⟨Z2991,Z6933,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z600 76),Z4286,Z7802,(R u76 Z600 76)⟩,⟨Z1375,Z5349,Z1375,Z1375⟩,⟨Z2300,(R Z6288 u118 118),Z2300,Z2300⟩,⟨Z3195,Z7077,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z753 79),Z4769,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5567 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u80 80),Z6611,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3357,Z7195,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7237,(R u65 Z24 65)⟩,⟨Z888,Z4796,Z888,Z888⟩,⟨(R (R Z1813 u97 97) u100 100),Z5635,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6659,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R Z7432 u118 118),(R u65 Z238 65)⟩,⟨Z1074,(R Z5112 u90 90),Z1074,Z1074⟩,⟨Z2038,Z5890,Z2038,Z2038⟩,⟨(R u127 Z2850 127),Z6828,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7672,(R u65 Z440 65)⟩,⟨Z1261,Z5256,Z1261,Z1261⟩,⟨(R u98 Z2176 98),Z6140,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u127 Z3050 127),Z6984,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4362,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1438 96),Z5408,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2361,Z6432,Z2361,Z2361⟩,⟨(R u63 Z3235 63),Z7117,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,Z7274,(R u65 Z64 65)⟩,⟨Z951,Z4834,Z951,Z951⟩,⟨Z1885,Z5703,Z1885,Z1885⟩,⟨(R u113 Z2632 113),(R Z6711 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z284,Z3759,Z7571,Z284⟩,⟨(R u24 Z1090 24),Z5182,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2081 u100 100),Z6000,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6865,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z483 u12 12),Z4122,Z7705,(R Z483 u12 12)⟩,⟨Z1296,Z5304,Z1296,Z1296⟩,⟨Z2229,Z6188,Z2229,Z2229⟩,⟨Z3110,(R Z7029 u118 118),Z3110,Z3110⟩⟩,⟨⟨Z695,Z4638,Z695,Z695⟩,⟨(R Z1495 u95 95),Z5439,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2387,(R Z6487 u118 118),Z2387,Z2387⟩,⟨Z3264,Z7152,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,Z7325,(R u65 Z117 65)⟩,⟨(R u52 Z980 52),Z4895,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u102 Z1954 102),Z5840,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2705 49),Z6744,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R Z7616 u118 118),(R u79 Z334 79)⟩,⟨Z1129,Z5201,Z1129,Z1129⟩,⟨Z2121,Z6036,Z2121,Z2121⟩,⟨Z2968,Z6901,Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4230,(R Z7732 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1314,Z5326,Z1314,Z1314⟩,⟨(R u36 Z2259 36),Z6231,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3154 127),Z7052,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4723,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 Z1528 96),Z5505,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2454,Z6583,Z2454,Z2454⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7176,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3670,Z7377,(R u76 Z181 76)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5070,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2007,Z5857,Z2007,Z2007⟩,⟨(R Z2776 u38 38),Z6778,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z375,Z3861,Z7642,Z375⟩,⟨(R u24 Z1189 24),(R Z5222 u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2149,Z6084,Z2149,Z2149⟩,⟨Z3002,(R Z6944 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z607 76),Z4301,(R Z7821 u118 118),(R u76 Z607 76)⟩,⟨(R Z1389 u95 95),Z5359,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2319,Z6320,Z2319,Z2319⟩,⟨Z3200,Z7095,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z762 15),Z4776,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5571 u90 90),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2514 49),(R Z6623 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,Z7215,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,Z7223,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4782,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5578 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),Z6632,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3690,Z7391,(R u1 Z200 1)⟩,⟨Z1048,Z5075,Z1048,Z1048⟩,⟨Z2019,Z5862,Z2019,Z2019⟩,⟨(R u63 Z2811 63),Z6806,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3874,Z7659,(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1201 24),(R Z5230 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2165,Z6099,Z2165,Z2165⟩,⟨(R Z3013 u90 90),Z6970,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4307,(R Z7828 u118 118),(R (R u76 Z616 76) u80 80)⟩,⟨Z1398,Z5393,Z1398,Z1398⟩,⟨Z2344,Z6336,Z2344,Z2344⟩,⟨Z3213,Z7102,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7244,(R u65 Z31 65)⟩,⟨Z913,Z4801,Z913,Z913⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5648,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u49 Z2550 49),Z6672,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z258,Z3737,Z7460,Z258⟩,⟨(R u24 Z1079 24),Z5167,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2049 36),Z5959,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u24 Z2863 24),Z6834,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3982,Z7678,(R u65 Z450 65)⟩,⟨(R Z1283 u90 90),Z5292,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2181,Z6151,Z2181,Z2181⟩,⟨(R u127 Z3062 127),(R Z6990 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4411 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1465,Z5413,Z1465,Z1465⟩,⟨(R Z2372 u38 38),Z6448,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3248 127),Z7123,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,Z7282,(R u65 Z69 65)⟩,⟨Z966,Z4847,Z966,Z966⟩,⟨(R Z1896 u38 38),Z5822,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u52 (R u36 Z2653 36) 52),Z6720,(R u52 (R u36 Z2653 36) 52),(R u52 (R u36 Z2653 36) 52)⟩⟩,⟨⟨(R u102 Z289 102),Z3764,Z7581,(R u102 Z289 102)⟩,⟨Z1095,Z5187,Z1095,Z1095⟩,⟨Z2104,Z6011,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z6885,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z492,Z4183,Z7713,Z492⟩,⟨Z1301,Z5309,Z1301,Z1301⟩,⟨Z2241,Z6204,Z2241,Z2241⟩,⟨(R Z3121 u116 116),Z7037,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z704,Z4667,Z704,Z704⟩,⟨Z1505,Z5452,Z1505,Z1505⟩,⟨(R u102 Z2394 102),Z6504,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),Z7158,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,Z7335,(R u65 Z129 65)⟩,⟨(R u52 (R u24 Z988 24) 52),Z4900,(R u52 (R u24 Z988 24) 52),(R u52 (R u24 Z988 24) 52)⟩,⟨(R u102 (R u98 Z1963 98) 102),Z5845,(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R u113 Z2739 113),Z6751,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,Z7623,(R u79 Z344 79)⟩,⟨Z1168,Z5206,Z1168,Z1168⟩,⟨(R Z2133 u97 97),Z6056,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2983,Z6908,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z555 79),Z4247,(R Z7780 u118 118),(R u79 Z555 79)⟩,⟨Z1357,(R Z5336 u90 90),Z1357,Z1357⟩,⟨(R u76 Z2278 76),Z6260,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3177,Z7063,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z734 15),Z4761,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1536,(R Z5529 u90 90),Z1536,Z1536⟩,⟨Z2478,(R Z6596 u118 118),Z2478,Z2478⟩,⟨Z3322,Z7184,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,Z7229,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4786,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 (R u98 Z1757 98) 102),(R Z5582 u90 90),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨(R u113 Z2531 113),Z6640,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,Z7415,(R u65 Z221 65)⟩,⟨Z1057,Z5084,Z1057,Z1057⟩,⟨Z2027,Z5866,Z2027,Z2027⟩,⟨(R u127 Z2834 127),Z6820,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3879,Z7663,(R (R Z405 u80 80) u88 88)⟩,⟨(R (R u24 Z1207 24) u32 32),(R Z5234 u90 90),(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨Z2169,Z6108,Z2169,Z2169⟩,⟨(R Z3017 u90 90),Z6975,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4322,Z7836,(R u15 Z621 15)⟩,⟨(R u96 Z1425 96),Z5399,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2349,Z6407,Z2349,Z2349⟩,⟨(R Z3224 u118 118),Z7109,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,Z7260,(R u1 Z37 1)⟩,⟨Z922,Z4810,Z922,Z922⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5690,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2594,(R Z6684 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R Z272 u38 38),Z3743,Z7473,(R Z272 u38 38)⟩,⟨Z1083,Z5174,Z1083,Z1083⟩,⟨(R u102 Z2059 102),Z5968,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u24 Z2875 24),Z6849,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z465,Z4002,Z7684,Z465⟩,⟨Z1289,Z5296,Z1289,Z1289⟩,⟨Z2191,(R Z6163 u118 118),Z2191,Z2191⟩,⟨(R u52 Z3080 52),Z7009,(R u52 Z3080 52),(R u52 Z3080 52)⟩⟩,⟨⟨Z682,(R Z4418 u90 90),Z682,Z682⟩,⟨Z1471,Z5417,Z1471,Z1471⟩,⟨(R u102 Z2379 102),Z6465,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3253 127),Z7138,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z7288 u118 118),(R u1 Z91 1)⟩,⟨(R u24 Z971 24),Z4884,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1905 102),Z5831,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u52 (R u36 Z2664 36) 52),(R Z6729 u118 118),(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩⟩,⟨⟨Z300,Z3773,Z7604,Z300⟩,⟨Z1119,Z5191,Z1119,Z1119⟩,⟨Z2109,(R Z6023 u118 118),Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6893,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z503,Z4194,Z7718,Z503⟩,⟨Z1305,(R Z5313 u90 90),Z1305,Z1305⟩,⟨Z2245,Z6212,Z2245,Z2245⟩,⟨(R u63 Z3125 63),Z7042,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z716,Z4701,Z716,Z716⟩,⟨Z1510,Z5492,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6532,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7163,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3613,(R Z7341 u118 118),(R u36 Z160 36)⟩,⟨Z999,Z5058,Z999,Z999⟩,⟨Z1977,Z5849,Z1977,Z1977⟩,⟨Z2755,Z6757,Z2755,Z2755⟩⟩,⟨⟨(R u24 Z356 24),Z3847,Z7629,(R u24 Z356 24)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5210,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2137,Z6071,Z2137,Z2137⟩,⟨Z2988,Z6916,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z594 76),Z4262,Z7798,(R u76 Z594 76)⟩,⟨Z1367,Z5340,Z1367,Z1367⟩,⟨(R u76 Z2287 76),Z6272,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3189,Z7069,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z748 79),Z4766,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1546,(R Z5563 u90 90),Z1546,Z1546⟩,⟨(R Z2502 u80 80),Z6604,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3327,Z7190,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7233,(R u65 Z20 65)⟩,⟨Z885,Z4793,Z885,Z885⟩,⟨(R u36 Z1771 36),(R Z5586 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2538 113),Z6652,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,Z7427,(R u65 Z232 65)⟩,⟨Z1070,Z5095,Z1070,Z1070⟩,⟨(R u36 Z2035 36),Z5870,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2846 127),Z6824,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3883,Z7668,(R u1 Z426 1)⟩,⟨Z1242,Z5245,Z1242,Z1242⟩,⟨(R u98 Z2173 98),Z6135,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u63 Z3036 63),(R Z6980 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4350,Z7845,(R u15 Z634 15)⟩,⟨Z1429,Z5404,Z1429,Z1429⟩,⟨Z2355,Z6420,Z2355,Z2355⟩,⟨(R Z3229 u118 118),Z7113,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R Z7270 u118 118),(R u1 Z43 1)⟩,⟨Z948,(R Z4822 u90 90),Z948,Z948⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5698,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z6696 u118 118),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩⟩,⟨⟨(R u102 Z277 102),Z3749,(R Z7488 u118 118),(R u102 Z277 102)⟩,⟨(R u24 Z1087 24),Z5178,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z2071 102),Z5995,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6855,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z480 u12 12),Z4038,Z7700,(R Z480 u12 12)⟩,⟨Z1293,Z5301,Z1293,Z1293⟩,⟨Z2218,Z6172,Z2218,Z2218⟩,⟨(R u52 Z3091 52),(R Z7020 u118 118),(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨Z690,Z4507,Z690,Z690⟩,⟨Z1482,(R Z5427 u90 90),Z1482,Z1482⟩,⟨Z2384,Z6475,Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z7147,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z113,Z3579,(R Z7305 u118 118),Z113⟩,⟨(R u24 Z976 24),Z4891,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1923 u97 97),Z5836,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u52 Z2669 52),Z6736,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u15 Z320 15),Z3795,Z7612,(R u15 Z320 15)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5195,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2115,Z6031,Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z6897,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z529 15),Z4202,Z7726,(R u15 Z529 15)⟩,⟨Z1310,Z5323,Z1310,Z1310⟩,⟨(R u36 Z2253 36),Z6220,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3136 63),Z7048,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z720 u80 80),Z4715,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1520,Z5500,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6576,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7169,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3665,Z7352,(R u76 Z175 76)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5066,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2002,Z5853,Z2002,Z2002⟩,⟨Z2771,Z6766,Z2771,Z2771⟩⟩,⟨⟨Z368,Z3858,Z7638,Z368⟩,⟨(R u24 Z1185 24),Z5219,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2143,Z6079,Z2143,Z2143⟩,⟨Z2992,Z6934,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z601 76),Z4290,(R Z7817 u118 118),(R u76 Z601 76)⟩,⟨Z1376,Z5350,Z1376,Z1376⟩,⟨Z2302,Z6292,Z2302,Z2302⟩,⟨Z3196,Z7078,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z755 79),(R Z4770 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5568 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6612,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,Z7197,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7239,(R u65 Z25 65)⟩,⟨Z889,Z4797,Z889,Z889⟩,⟨(R (R Z1814 u97 97) u100 100),Z5636,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6660,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z7433,(R u65 Z239 65)⟩,⟨Z1075,(R Z5113 u90 90),Z1075,Z1075⟩,⟨Z2039,Z5918,Z2039,Z2039⟩,⟨(R u127 Z2852 127),Z6830,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3895,Z7673,(R u65 Z441 65)⟩,⟨Z1273,Z5257,Z1273,Z1273⟩,⟨(R u98 Z2177 98),Z6143,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u127 Z3051 127),Z6985,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4366,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5409,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2364,Z6436,Z2364,Z2364⟩,⟨(R u63 Z3237 63),Z7119,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3546,(R Z7276 u118 118),(R u98 (R u65 Z65 65) 98)⟩,⟨Z952,Z4835,Z952,Z952⟩,⟨Z1886,Z5705,Z1886,Z1886⟩,⟨(R u113 Z2633 113),(R Z6712 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z285,Z3760,Z7573,Z285⟩,⟨(R u24 Z1091 24),Z5183,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2083,Z6003,Z2083,Z2083⟩,⟨Z2912,(R Z6867 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z484,Z4126,Z7708,Z484⟩,⟨Z1297,Z5305,Z1297,Z1297⟩,⟨Z2236,Z6192,Z2236,Z2236⟩,⟨Z3113,Z7030,Z3113,Z3113⟩⟩,⟨⟨Z696,Z4658,Z696,Z696⟩,⟨(R Z1496 u95 95),Z5440,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u102 Z2388 102),(R Z6488 u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3265 63),Z7153,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3587,Z7328,(R u65 Z118 65)⟩,⟨(R u24 Z982 24),Z4896,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 (R u98 Z1955 98) 102),Z5841,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u49 Z2706 49),(R Z6746 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3814,Z7617,(R u79 Z335 79)⟩,⟨(R u24 Z1130 24),Z5202,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2122,Z6040,Z2122,Z2122⟩,⟨Z2972,Z6902,Z2972,Z2972⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4238,Z7769,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1341,(R Z5327 u90 90),Z1341,Z1341⟩,⟨Z2271,Z6232,Z2271,Z2271⟩,⟨(R u127 Z3162 127),Z7055,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4726,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1529 96),Z5506,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2465,Z6584,Z2465,Z2465⟩,⟨Z3317,Z7177,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3680,Z7378,(R u76 Z184 76)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5071,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2009,Z5858,Z2009,Z2009⟩,⟨(R Z2777 u38 38),Z6781,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z380,Z3863,Z7653,Z380⟩,⟨(R u24 Z1192 24),(R Z5223 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2152,Z6087,Z2152,Z2152⟩,⟨Z3003,Z6959,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z611 76),Z4302,Z7822,(R u76 Z611 76)⟩,⟨(R Z1390 u95 95),Z5360,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2328,Z6323,Z2328,Z2328⟩,⟨Z3201,Z7096,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z767 15),Z4777,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5573 u90 90),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 Z2515 49),(R Z6624 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,Z7216,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R Z7225 u118 118),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4783,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5579 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),Z6635,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3692,Z7394,(R u1 Z201 1)⟩,⟨Z1051,Z5076,Z1051,Z1051⟩,⟨Z2022,Z5863,Z2022,Z2022⟩,⟨(R u63 Z2814 63),Z6807,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z401 u80 80),Z3875,Z7660,(R Z401 u80 80)⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z5231 u90 90),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2166,Z6100,Z2166,Z2166⟩,⟨(R Z3014 u90 90),Z6971,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4310,Z7829,(R (R u76 Z617 76) u80 80)⟩,⟨Z1409,Z5395,Z1409,Z1409⟩,⟨Z2345,(R Z6344 u118 118),Z2345,Z2345⟩,⟨Z3215,(R Z7105 u118 118),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3496,(R Z7246 u118 118),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z914 u90 90),Z4806,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z1825 36),Z5650,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6675,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨Z261,Z3739,Z7469,Z261⟩,⟨(R u24 Z1080 24),Z5170,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2050,Z5960,Z2050,Z2050⟩,⟨(R u52 Z2870 52),Z6835,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u65 Z452 65),Z3986,(R Z7680 u118 118),(R u65 Z452 65)⟩,⟨(R Z1285 u90 90),Z5293,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u98 Z2182 98),Z6152,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u127 Z3063 127),Z6991,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4413 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1468,Z5414,Z1468,Z1468⟩,⟨(R Z2374 u38 38),Z6452,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3249 127),Z7124,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3563,Z7283,(R u98 (R u65 Z70 65) 98)⟩,⟨Z967,Z4879,Z967,Z967⟩,⟨(R u102 Z1899 102),Z5823,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u52 (R u36 Z2655 36) 52),Z6724,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩⟩,⟨⟨(R u102 Z291 102),Z3765,Z7583,(R u102 Z291 102)⟩,⟨Z1096,Z5188,Z1096,Z1096⟩,⟨Z2105,Z6012,Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z6888,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4189,Z7714,(R u76 Z496 76)⟩,⟨Z1302,Z5310,Z1302,Z1302⟩,⟨Z2242,Z6207,Z2242,Z2242⟩,⟨(R Z3122 u116 116),Z7038,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z705,Z4678,Z705,Z705⟩,⟨Z1506,Z5486,Z1506,Z1506⟩,⟨Z2397,Z6505,Z2397,Z2397⟩,⟨(R u63 Z3272 63),Z7159,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,Z7336,(R u65 Z130 65)⟩,⟨(R u52 (R u24 Z989 24) 52),Z4901,(R u52 (R u24 Z989 24) 52),(R u52 (R u24 Z989 24) 52)⟩,⟨(R u102 Z1965 102),Z5846,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2744 113),Z6752,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R Z7625 u118 118),(R u79 Z346 79)⟩,⟨Z1171,Z5207,Z1171,Z1171⟩,⟨(R Z2134 u97 97),Z6060,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2984,Z6910,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z556 79),Z4250,Z7781,(R u79 Z556 79)⟩,⟨Z1363,(R Z5337 u90 90),Z1363,Z1363⟩,⟨Z2280,Z6264,Z2280,Z2280⟩,⟨Z3182,Z7064,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z737 15),Z4763,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u96 Z1540 96),(R Z5530 u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2479,Z6599,Z2479,Z2479⟩,⟨Z3324,(R Z7186 u118 118),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,Z7230,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4787,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z5583 u90 90),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2533 113),(R Z6647 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R Z7421 u118 118),(R u65 Z225 65)⟩,⟨Z1058,Z5085,Z1058,Z1058⟩,⟨Z2028,Z5867,Z2028,Z2028⟩,⟨(R u127 Z2837 127),Z6821,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3880,(R Z7665 u118 118),Z406⟩,⟨(R (R u24 Z1208 24) u32 32),Z5235,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R u98 Z2170 98),Z6112,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3018,Z6976,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),Z4338,Z7839,(R u15 Z622 15)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5400,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2351,Z6408,Z2351,Z2351⟩,⟨(R Z3225 u118 118),Z7110,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R Z7263 u118 118),(R u1 Z38 1)⟩,⟨Z939,Z4811,Z939,Z939⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5691,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6687,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩⟩,⟨⟨(R Z273 u38 38),Z3745,(R Z7481 u118 118),(R Z273 u38 38)⟩,⟨Z1084,Z5175,Z1084,Z1084⟩,⟨(R u102 Z2060 102),Z5979,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u52 (R u24 Z2878 24) 52),Z6851,(R u52 (R u24 Z2878 24) 52),(R u52 (R u24 Z2878 24) 52)⟩⟩,⟨⟨Z476,Z4018,(R Z7687 u118 118),Z476⟩,⟨Z1290,Z5297,Z1290,Z1290⟩,⟨Z2212,(R Z6164 u118 118),Z2212,Z2212⟩,⟨(R u52 Z3085 52),Z7016,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨Z686,Z4458,Z686,Z686⟩,⟨Z1478,(R Z5418 u90 90),Z1478,Z1478⟩,⟨Z2381,Z6468,Z2381,Z2381⟩,⟨(R u127 Z3254 127),Z7144,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,Z7289,(R u1 Z92 1)⟩,⟨Z972,Z4886,Z972,Z972⟩,⟨(R u102 Z1906 102),Z5832,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u52 Z2665 52),Z6731,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u15 Z305 15),Z3774,Z7608,(R u15 Z305 15)⟩,⟨(R Z1123 u88 88),Z5192,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2110,(R Z6024 u118 118),Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z6894,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4197 u90 90),Z7722,(R Z510 u90 90)⟩,⟨Z1306,Z5314,Z1306,Z1306⟩,⟨(R u36 Z2247 36),Z6215,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3126 63),Z7044,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z717,Z4710,Z717,Z717⟩,⟨Z1517,Z5493,Z1517,Z1517⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6571,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7165 u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3620,Z7348,(R Z162 u12 12)⟩,⟨Z1004,(R Z5059 u90 90),Z1004,Z1004⟩,⟨Z1978,Z5850,Z1978,Z1978⟩,⟨Z2762,Z6759,Z2762,Z2762⟩⟩,⟨⟨Z357,Z3848,(R Z7632 u118 118),Z357⟩,⟨(R (R Z1180 u88 88) u95 95),Z5214,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2139,Z6072,Z2139,Z2139⟩,⟨Z2989,Z6919,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z595 76),Z4266,Z7799,(R u76 Z595 76)⟩,⟨Z1369,Z5345,Z1369,Z1369⟩,⟨(R Z2289 u100 100),Z6276,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3191,Z7070,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z750 79),Z4767,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1551 u90 90),(R Z5564 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2503 u80 80),Z6607,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3328,Z7191,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7234,(R u65 Z21 65)⟩,⟨Z886,Z4794,Z886,Z886⟩,⟨Z1808,Z5596,Z1808,Z1808⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6655,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,Z7429,(R u65 Z233 65)⟩,⟨Z1071,Z5099,Z1071,Z1071⟩,⟨(R u36 Z2036 36),Z5871,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2847 127),Z6825,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,Z7669,(R u65 Z434 65)⟩,⟨Z1259,Z5254,Z1259,Z1259⟩,⟨Z2174,Z6136,Z2174,Z2174⟩,⟨(R u63 Z3037 63),Z6981,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4354,(R Z7848 u118 118),(R u79 Z645 79)⟩,⟨(R u76 Z1430 76),Z5405,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2358,Z6423,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z7114,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,Z7272,(R u65 Z62 65)⟩,⟨Z949,(R Z4823 u90 90),Z949,Z949⟩,⟨(R u36 (R Z1840 u34 34) 36),Z5700,(R u36 (R Z1840 u34 34) 36),(R u36 (R Z1840 u34 34) 36)⟩,⟨(R u49 Z2608 49),Z6699,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3756,Z7567,(R u102 Z282 102)⟩,⟨(R u24 Z1088 24),Z5179,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u102 Z2072 102),Z5996,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6856,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z481 u12 12),Z4042,Z7701,(R Z481 u12 12)⟩,⟨Z1294,Z5302,Z1294,Z1294⟩,⟨Z2219,Z6176,Z2219,Z2219⟩,⟨Z3094,Z7021,Z3094,Z3094⟩⟩,⟨⟨Z691,Z4510,Z691,Z691⟩,⟨Z1490,(R Z5428 u90 90),Z1490,Z1490⟩,⟨(R u102 Z2385 102),Z6476,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3260 127),(R Z7150 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,Z7320,(R u65 Z115 65)⟩,⟨(R u52 (R u24 Z977 24) 52),Z4892,(R u52 (R u24 Z977 24) 52),(R u52 (R u24 Z977 24) 52)⟩,⟨(R u102 (R u98 Z1951 98) 102),Z5838,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨Z2700,Z6737,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),Z3810,Z7613,(R u79 Z328 79)⟩,⟨(R Z1127 u118 118),Z5196,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2116,Z6032,Z2116,Z2116⟩,⟨Z2961,(R Z6899 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z4206,(R Z7728 u118 118),(R u15 Z531 15)⟩,⟨Z1311,Z5324,Z1311,Z1311⟩,⟨Z2254,(R Z6227 u118 118),Z2254,Z2254⟩,⟨(R u63 Z3140 63),Z7049,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z721 u80 80),Z4721,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1525,Z5503,Z1525,Z1525⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6579,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7172 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3666,Z7369,(R u76 Z178 76)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5068,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2004,Z5855,Z2004,Z2004⟩,⟨(R Z2774 u38 38),Z6767,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u24 Z369 24),Z3859,Z7639,(R u24 Z369 24)⟩,⟨(R u24 Z1186 24),Z5220,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2146,Z6080,Z2146,Z2146⟩,⟨Z2994,Z6935,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z605 76),Z4294,Z7818,(R u76 Z605 76)⟩,⟨Z1381,Z5351,Z1381,Z1381⟩,⟨Z2313,Z6316,Z2313,Z2313⟩,⟨Z3197,(R Z7080 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4771,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u96 Z1645 96),(R Z5569 u90 90),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2510 49),Z6615,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R Z7200 u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7240,(R u65 Z26 65)⟩,⟨Z902,Z4798,Z902,Z902⟩,⟨(R (R Z1815 u97 97) u100 100),Z5639,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6667 u118 118),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩⟩,⟨⟨Z244,Z3724,(R Z7442 u118 118),Z244⟩,⟨Z1076,(R Z5114 u90 90),Z1076,Z1076⟩,⟨Z2040,Z5934,Z2040,Z2040⟩,⟨Z2855,Z6831,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z3911,Z7674,(R u65 Z446 65)⟩,⟨Z1274,Z5288,Z1274,Z1274⟩,⟨Z2178,Z6144,Z2178,Z2178⟩,⟨(R u127 Z3056 127),Z6986,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4374 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u76 Z1440 76),Z5410,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2367,(R Z6444 u118 118),Z2367,Z2367⟩,⟨(R u63 Z3238 63),Z7120,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z7277,(R u65 Z66 65)⟩,⟨Z960,Z4836,Z960,Z960⟩,⟨(R Z1892 u38 38),Z5818,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2634 113),Z6713,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3761,Z7574,(R u102 Z286 102)⟩,⟨(R u24 Z1092 24),Z5184,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2084,Z6004,Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z6868,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u12 12),Z4130,(R Z7710 u118 118),(R Z485 u12 12)⟩,⟨Z1298,Z5306,Z1298,Z1298⟩,⟨Z2237,Z6199,Z2237,Z2237⟩,⟨(R Z3118 u116 116),(R Z7032 u118 118),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z697,Z4661,Z697,Z697⟩,⟨(R Z1497 u95 95),Z5447,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u102 Z2389 102),Z6492,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3266 63),Z7154,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7331,(R u65 Z126 65)⟩,⟨(R u52 (R u24 Z983 24) 52),Z4897,(R u52 (R u24 Z983 24) 52),(R u52 (R u24 Z983 24) 52)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z5842,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u49 Z2707 49),Z6747,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3816,Z7618,(R u79 Z340 79)⟩,⟨(R u24 Z1133 24),Z5203,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2125,Z6044,Z2125,Z2125⟩,⟨Z2977,Z6904,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4242,Z7776,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1343,(R Z5328 u90 90),Z1343,Z1343⟩,⟨(R u76 Z2272 76),Z6244,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3164 127),Z7056,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4751,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1530 96),Z5507,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2475,Z6587,Z2475,Z2475⟩,⟨Z3318,Z7179,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3683,Z7379,(R Z190 u100 100)⟩,⟨Z1023,Z5072,Z1023,Z1023⟩,⟨Z2010,Z5859,Z2010,Z2010⟩,⟨(R Z2778 u38 38),Z6786,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z383,Z3866,Z7655,Z383⟩,⟨(R u24 Z1194 24),(R Z5227 u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2155,Z6088,Z2155,Z2155⟩,⟨Z3005,Z6963,Z3005,Z3005⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4303,Z7823,(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1392 u95 95),Z5361,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,Z6324,Z2339,Z2339⟩,⟨Z3202,Z7098,Z3202,Z3202⟩⟩,⟨⟨Z811,Z4778,Z811,Z811⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z5574 u90 90),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2518 49),Z6627,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3393,Z7218,Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35980 ok35980)
