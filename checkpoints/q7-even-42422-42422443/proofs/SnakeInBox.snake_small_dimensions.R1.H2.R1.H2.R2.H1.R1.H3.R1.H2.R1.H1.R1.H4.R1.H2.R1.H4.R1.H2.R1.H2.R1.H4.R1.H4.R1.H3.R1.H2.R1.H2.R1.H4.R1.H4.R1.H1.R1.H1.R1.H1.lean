import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s30366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 81368424316948) (lf 57349)) (node (lf 1318945) (lf 14228676704) (lf 1318945) (lf 1318945)) (node (lf 14832722061) (lf 94569275064364) (lf 14832722061) (lf 14832722061)) (node (lf 8255332403) (lf 122604942032908) (lf 8255332403) (lf 8255332403))) (node (node (lf 92919001325701) (lf 3219847) (lf 1044953867785797668) (lf 92919001325701)) (node (lf 102816082649227) (lf 864785690750451728) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526963769431) (lf 9150404810258172526636) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943288) (lf 134153237332004) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 963877532842246168) (lf 972888576092618812) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 963862689435271192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 876645) (lf 9298276001523035996206) (lf 876645) (lf 876645)) (node (lf 1153060609204256988) (lf 134153237332036) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84122774184073) (lf 878301994572759086) (lf 84122774184073) (lf 84122774184073)) (node (lf 516151) (lf 774711505353801756) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 1117010369560117334) (lf 16712016103) (lf 16712016103)) (node (lf 3490073) (lf 1098953083654275080) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3359063) (lf 8560262109091584475156) (lf 1597575)) (node (lf 319523) (lf 1135026965952036954) (lf 319523) (lf 319523)) (node (lf 50033618214931) (lf 100066833203254) (lf 50033618214931) (lf 50033618214931)) (node (lf 1675405039932162148) (lf 105013292859412) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1155085) (lf 14228676643) (lf 93462515351594) (lf 1155085)) (node (lf 59926403964965) (lf 1116988373152940048) (lf 59926403964965) (lf 59926403964965)) (node (lf 1117012018962530456) (lf 963886880033259564) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 2056315) (lf 1044940128319766570) (lf 2056315) (lf 2056315))) (node (node (lf 10268876947) (lf 116561320050716) (lf 1062958370958917700) (lf 10268876947)) (node (lf 31339772796967) (lf 7084333434206809341976) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 981884780768084022) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 1004423676739420234) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1135014320159031342) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 8043555121041219354652) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1117010363385905238) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 1062926485121433612) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 108856349229092) (lf 4630683653)) (node (lf 100617059377319) (lf 864774695634010128) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704738771155) (lf 11275075662) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443547861) (lf 1099000914557960212) (lf 16443547861) (lf 16443547861))) (node (node (lf 774704907278172292) (lf 107214061027344) (lf 4563894328) (lf 774704907278172292)) (node (lf 15839109290) (lf 119860995244048) (lf 15839109290) (lf 15839109290)) (node (lf 9224371956382669815962) (lf 1135001672419770412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 122609640030264) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 105564391104576) (lf 1099005860212703300) (lf 1677910023)) (node (lf 1405158271937331224) (lf 7896044216647034552344) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 7315693605) (lf 116560715710522) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 1044956066809110620) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 963877535123947578) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504384708614) (lf 954863187030097948) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 12818571332) (lf 16980484331) (lf 16980484331)) (node (lf 3195187) (lf 891789696731414540) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 115454224400420) (lf 11208351879)) (node (lf 15570641062) (lf 1134992876326060048) (lf 15570641062) (lf 15570641062)) (node (lf 65426915254355) (lf 138549740404848) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880247) (lf 122608834625572) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973577) (lf 136352529055760) (lf 1044953867785797688) (lf 1140973577)) (node (lf 1071961176664260750) (lf 6420169582758764707864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16980353181) (lf 864786792409727022) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419772) (lf 111063492804676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7896026202252887867526) (lf 864785697394393132) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 1135023664531472408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 105560633245760) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 74770549080072) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489035404) (lf 1116998271643877440) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829979639883) (lf 1117009266290393116) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 74773166587912) (lf 16040943791) (lf 16040943791)) (node (lf 3277117) (lf 8707836057283482812428) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 909808493555843092) (lf 548869)) (node (lf 6509830173) (lf 136353670520952) (lf 6509830173) (lf 6509830173)) (node (lf 1941645) (lf 819750800967778350) (lf 1941645) (lf 1941645)) (node (lf 16443662547) (lf 105012756250636) (lf 16443662547) (lf 16443662547))) (node (node (lf 756688309476966532) (lf 3441021) (lf 1062970465587003428) (lf 756688309476966532)) (node (lf 6862972516324592599178) (lf 981879282806915088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1549304248956297302) (lf 837764096207568940) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775554777) (lf 122606687027238) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013756563) (lf 107212585173016) (lf 1062964968028782652) (lf 12013756563)) (node (lf 12550824083) (lf 1134999475275661336) (lf 12550824083) (lf 12550824083)) (node (lf 942183) (lf 9150422830154240180278) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 1004413780866187334) (lf 2105591) (lf 2105591))) (node (node (lf 119307280490633) (lf 878307492130979886) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564855) (lf 864783497901375516) (lf 1564855) (lf 1564855)) (node (lf 136904835899561) (lf 1117012568583372890) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440925) (lf 666609715228344332) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3277145) (lf 990883183660941348) (lf 1335443)) (node (lf 1400995) (lf 138551552344160) (lf 1400995) (lf 1400995)) (node (lf 120410953392339) (lf 864793394311331898) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114419) (lf 105013293023252) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887580933094851559428) (lf 138551552344099) (lf 1062942977796046890) (lf 9887580933094851559428)) (node (lf 4094009381) (lf 100063074762768) (lf 4094009381) (lf 4094009381)) (node (lf 51133398278171) (lf 1117009267364134956) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615675) (lf 105015306387506) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657349) (lf 107212853477404) (lf 1062960569982206020) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 783709905562746904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925283) (lf 1135007169977778230) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 1099000918181838922) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 107214598160438) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 9297933718055750565916) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 119854284406874) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 8707610877302113878028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3260771) (lf 127550328602660) (lf 10000375941)) (node (lf 127005875314855) (lf 83569326358544) (lf 127005875314855) (lf 127005875314855)) (node (lf 134704470319253) (lf 14228455536) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147495) (lf 122606955348004) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154255887) (lf 107214866432016) (lf 129749620326456) (lf 3154255887)) (node (lf 15839109260) (lf 138552693194768) (lf 15839109260) (lf 15839109260)) (node (lf 68725718605853) (lf 954863188238057518) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 134155384815672) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838659603) (lf 119859855032410) (lf 8707908156658962727000) (lf 5838659603)) (node (lf 33539064487979) (lf 7896071238244798824472) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906709733) (lf 105560633098304) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 1062977062656868447) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280084) (lf 102265521045562) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1777863) (lf 7084387479601361141788) (lf 1777863) (lf 1777863)) (node (lf 139104127590573) (lf 1004379691844468744) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326259) (lf 1062926485121630220) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 129749620391972) (lf 13356032135)) (node (lf 15570641032) (lf 102265856147472) (lf 15570641032) (lf 15570641032)) (node (lf 65426781003847) (lf 7084333445201925619756) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 122609640030244) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 878287699444989976) (lf 1099008059235991608) (lf 10035172900632860393480)) (node (lf 7583686701) (lf 7895909108658213191704) (lf 7583686701) (lf 7583686701)) (node (lf 778331) (lf 116559910273070) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 122609640030276) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48929945346069) (lf 963877534184423468) (lf 48929945346069) (lf 48929945346069)) (node (lf 33539064438813) (lf 9150548914451132366872) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781927) (lf 9298276011418640646208) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 990866690986508296) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 117660831105102) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 9150548916650155622428) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211053) (lf 1004413776705437704) (lf 7584211053) (lf 7584211053)) (node (lf 3440961) (lf 81367887282196) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 891794094777991188) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 117658683834454) (lf 4362346513) (lf 4362346513)) (node (lf 43435743043599) (lf 95668786692142) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 1004418175020449804) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 3383707) (lf 1099008059235991588) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 1135001672419213328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441764505) (lf 8043645201829859950636) (lf 119311441764505) (lf 119311441764505)) (node (lf 136905641238745) (lf 1004418176765280294) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944596496403) (lf 774708756574732316) (lf 1098997064119550012) (lf 15944596496403)) (node (lf 16443138197) (lf 774702704026288152) (lf 16443138197) (lf 16443138197)) (node (lf 106994141370981130044981282) (lf 9150449851752004452406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 1004423676470984774) (lf 2056439) (lf 2056439))) (node (node (lf 972861642219094152) (lf 981891932828155950) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543137) (lf 92369446502428) (lf 4362543137) (lf 4362543137)) (node (lf 1925227) (lf 138552693194848) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 76969572335628) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3178845) (lf 972870983906312228) (lf 872488965)) (node (lf 10773348923200854310916) (lf 138551552344176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410819158163) (lf 1135009371954053178) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028053) (lf 105013293121556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9887652997286160605188) (lf 11275624464) (lf 1062942977796112426) (lf 9887652997286160605188)) (node (lf 7315365933) (lf 116561117970448) (lf 7315365933) (lf 7315365933)) (node (lf 67626072629275) (lf 9150548925446248644652) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599027) (lf 1004418177570586674) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108257235077) (lf 1116999920441557020) (lf 990910671452045380) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 954863186761662488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8929278100447367282850) (lf 954868686601584698) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 1098993765584617535) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 107214598307894) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 783712102304301084) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 136347495825504) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162411) (lf 7969759128750899150860) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 108856349261860) (lf 2617319431)) (node (lf 127005338427527) (lf 92369445945360) (lf 127005338427527) (lf 127005338427527)) (node (lf 134705007206549) (lf 117659019378774) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986798647) (lf 14965735460) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154239495) (lf 14228676624) (lf 120952453627960) (lf 3154239495)) (node (lf 7449468971) (lf 119853210615824) (lf 7449468971) (lf 7449468971)) (node (lf 14832853205) (lf 9297978763947629002798) (lf 14832853205) (lf 14832853205)) (node (lf 70926889558109) (lf 122609103093820) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10268893319) (lf 11275206723) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 9298023787849274884120) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 116561118363712) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 630578717038575624) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 107215269249088) (lf 88521223348365) (lf 88521223348365)) (node (lf 14564253833) (lf 864776896805077020) (lf 14564253833) (lf 14564253833)) (node (lf 1957999) (lf 74773166325768) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 972854491232108556) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 972886377069330468) (lf 13745036271621)) (node (lf 90068884478223274941366282) (lf 119858042454032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215052822) (lf 9150368781461153497132) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926621122665) (lf 120959097602084) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 878297595049787416) (lf 120952453627964) (lf 3422724115)) (node (lf 4362444817) (lf 9150287705672744402968) (lf 4362444817) (lf 4362444817)) (node (lf 1827031) (lf 963865984212058158) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 120952655151172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 48929945329673) (lf 94565516541987) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311917) (lf 9150566928849641881624) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642343) (lf 117654187327566) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 74770817679368) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 13087146062) (lf 1269911) (lf 1269911)) (node (lf 15772377291) (lf 9298275991627431346204) (lf 15772377291) (lf 15772377291)) (node (lf 8657969257) (lf 1044909887320743944) (lf 8657969257) (lf 8657969257)) (node (lf 3178821) (lf 972858889278357524) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 1044916484390289428) (lf 1335429)) (node (lf 12953329821) (lf 119859854442586) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339945998) (lf 837769597523804214) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 1044957718492545036) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 3539327) (lf 990883183661187110) (lf 11476787339)) (node (lf 3020251149) (lf 116559909863440) (lf 3020251149) (lf 3020251149)) (node (lf 16711885013) (lf 9298023798844391161900) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315284696) (lf 860285396771553322) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1243006692703223812) (lf 878304192388087836) (lf 909835981346619460) (lf 1243006692703223812)) (node (lf 16376021140) (lf 774702706307989528) (lf 16376021140) (lf 16376021140)) (node (lf 1876163) (lf 1117009268035223606) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 1004418179181199434) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 107214061568046) (lf 3959660571) (lf 3959660571)) (node (lf 140750441922720) (lf 6420241642551826022428) (lf 140750441922720) (lf 140750441922720)) (node (lf 8255266891) (lf 981902372954128470) (lf 8255266891) (lf 8255266891)) (node (lf 3522847) (lf 945832893064970252) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 97860293378084) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 774702701744422928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043744303020015894674) (lf 105564391473216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 1004418175557320724) (lf 16712114389) (lf 16712114389))) (node (node (lf 95118293049477) (lf 94568939094032) (lf 8707836073776157229098) (lf 95118293049477)) (node (lf 59926403915789) (lf 105560632983568) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029675210) (lf 94565516967980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 14965768248) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408773) (lf 107214062026798) (lf 1044956066809086020) (lf 14295408773)) (node (lf 35737953558553) (lf 9150404799263056248856) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258181) (lf 9150449853951027707962) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 1004423677678944344) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237069837) (lf 1135014320695902262) (lf 51129237069837) (lf 51129237069837)) (node (lf 56630687883271) (lf 783712103512260636) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429734148749317144620) (lf 122605479125012) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359023) (lf 76970377805836) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 127550328635428) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 837755296490422288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1098999269653364884) (lf 11275206752) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 14965768228) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 10939531280) (lf 972886377069330488) (lf 11745222791)) (node (lf 131403384971431) (lf 136347495825424) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853149) (lf 837765195719196718) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366077) (lf 129757338239036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 783720897659125804) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 963886878691082264) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274535) (lf 963875880890449984) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 666607514057605128) (lf 3260681) (lf 3260681))) (node (node (lf 8117288054694580748428) (lf 105564055797824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1908873) (lf 1116978477548552220) (lf 1908873) (lf 1908873)) (node (lf 7449960527) (lf 1004400582565707784) (lf 7449960527) (lf 7449960527)) (node (lf 3391803) (lf 1098955282677530636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188963496839159812) (lf 3449251) (lf 972888576092618788) (lf 1188963496839159812)) (node (lf 129204361732267) (lf 138549740404752) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798002144061571222) (lf 954863188103839788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024345) (lf 127558314950692) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5570453523) (lf 878307490654584856) (lf 909835981346619452) (lf 5570453523)) (node (lf 1369129474180087824) (lf 819747501359153176) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 106390194929471084095537184) (lf 1116988373153349678) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606975724) (lf 127558314950724) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84626873552489231146975240) (lf 1116987276527599660) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11658900736126696767532) (lf 1134990677303361560) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1621357445551800420) (lf 136347495694414) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293461) (lf 909801896486141960) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 119860995842138) (lf 1564823) (lf 1564823)) (node (lf 1810635) (lf 864785697729937452) (lf 1810635) (lf 1810635)) (node (lf 7852679251) (lf 1099000913752653832) (lf 7852679251) (lf 7852679251)) (node (lf 3293509) (lf 765693304540315668) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 990873288056438804) (lf 90117)) (node (lf 2214830105) (lf 14227996707) (lf 2214830105) (lf 2214830105)) (node (lf 15906463885) (lf 94569275195436) (lf 15906463885) (lf 15906463885)) (node (lf 7718199347) (lf 860280996711710732) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268778629) (lf 3375485) (lf 1062968266563715108) (lf 10268778629)) (node (lf 129205167055019) (lf 94563234840592) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332287348761) (lf 9297978762848117375020) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950812216) (lf 134148203995172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161191059) (lf 981891931351760920) (lf 990902974870536252) (lf 14161191059)) (node (lf 12550856883) (lf 92369178066968) (lf 12550856883) (lf 12550856883)) (node (lf 942181) (lf 7084387493895012302902) (lf 942181) (lf 942181)) (node (lf 1007679) (lf 134148203995204) (lf 1007679) (lf 1007679))) (node (node (lf 119307280507029) (lf 837765199141748782) (lf 119307280507029) (lf 119307280507029)) (node (lf 516143) (lf 783718704608559132) (lf 516143) (lf 516143)) (node (lf 136904835915945) (lf 1135024768069632086) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522841) (lf 9003001974662858768392) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1204363) (lf 3424599) (lf 8707836061681529323540) (lf 1204363)) (node (lf 352291) (lf 10939662432) (lf 352291) (lf 352291)) (node (lf 12470512453668972421186) (lf 100066833334326) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1675407238955417700) (lf 122605478903828) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 15944059559947) (lf 119859854393379) (lf 1062942977796014122) (lf 15944059559947)) (node (lf 33538124898317) (lf 1135002771930857488) (lf 33538124898317) (lf 33538124898317)) (node (lf 1794139) (lf 981901278542774316) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 1062954526829281322) (lf 8389615731) (lf 8389615731))) (node (node (lf 117108257235091) (lf 963877533110681628) (lf 1098987168514752580) (lf 117108257235091)) (node (lf 31339772796951) (lf 954858788715085848) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892515) (lf 9150566945342316298294) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 1044946171204460618) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 878304194132918326) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 774704904257503260) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1135024762163822678) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 1098955282677268492) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 115454224302116) (lf 4630814725)) (node (lf 96218610196615) (lf 116558433288208) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311307530389) (lf 117661972627542) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298276040563618513108) (lf 105014500835364) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1171471) (lf 100066497314832) (lf 118753161871416) (lf 1171471)) (node (lf 129753983303820) (lf 14227865616) (lf 129753983303820) (lf 129753983303820)) (node (lf 1810525) (lf 9298276000423524368428) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 118760074313784) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 107215269986368) (lf 1099008059235991620) (lf 3691192343)) (node (lf 1405189058732695606) (lf 837753101091291160) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 7852564549) (lf 1135023666813173818) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 1062970465587028060) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 981891933633462330) (lf 51131384569869) (lf 51131384569869)) (node (lf 15503909063) (lf 819740900531290140) (lf 15503909063) (lf 15503909063)) (node (lf 139104127639725) (lf 122608834625599) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227955) (lf 945832893065166860) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 118753161936932) (lf 13355835527)) (node (lf 127554691580040) (lf 94569274638352) (lf 127554691580040) (lf 127554691580040)) (node (lf 48934106587159) (lf 1135043456814514296) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 111063492804644) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143082815497) (lf 138549404860432) (lf 1062970465587003448) (lf 18143082815497)) (node (lf 1071961176664227982) (lf 6715317487938654404632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135028616763703452) (lf 864786793483468846) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658288700) (lf 111057050353732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 878307491996762156) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 8043744270026546003992) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638257863) (lf 1116998268757999680) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 74770817515528) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 1116999922857476160) (lf 221199) (lf 221199)) (node (lf 50033081278475) (lf 1135023664799907868) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 122604673859592) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 9003001976861882023948) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3260747) (lf 945837291111677972) (lf 155655)) (node (lf 2214797329) (lf 138552693776508) (lf 2214797329) (lf 2214797329)) (node (lf 15906611341) (lf 837765199477293102) (lf 15906611341) (lf 15906611341)) (node (lf 16443662515) (lf 76972189843468) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 3506557) (lf 1098999263142838308) (lf 2885787659)) (node (lf 8633913991695816810658) (lf 94564442800144) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1549304248486510616) (lf 864785691690139692) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 136905775456473) (lf 105014501081126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 990910671452045372) (lf 14161240211)) (node (lf 16308986035) (lf 6420241640352802766872) (lf 16308986035) (lf 16308986035)) (node (lf 942187) (lf 954868686333149238) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 1004418178912763974) (lf 2105583) (lf 2105583))) (node (node (lf 720660063086346376) (lf 107214061289518) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564847) (lf 92369446354972) (lf 1564847) (lf 1564847)) (node (lf 15638241449) (lf 1135026967092887642) (lf 15638241449) (lf 15638241449)) (node (lf 3490077) (lf 7969660049559096819724) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1062940778772611108) (lf 1597587)) (node (lf 1466531) (lf 136347495825443) (lf 1466531) (lf 1466531)) (node (lf 133605092925651) (lf 102265856458810) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 122605479067668) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9887652990688889487364) (lf 107212584452112) (lf 972870983906525226) (lf 9887652990688889487364)) (node (lf 3020201997) (lf 1116992771199516688) (lf 3020201997) (lf 3020201997)) (node (lf 67626206978123) (lf 1135023665873649708) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332443) (lf 122607492431922) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537345173) (lf 89620667564060) (lf 972892974139195460) (lf 10537345173)) (node (lf 100617327796375) (lf 9150368770466037219352) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 1116992771199991862) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 1004421478253002834) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 116561320263734) (lf 14698111123) (lf 14698111123)) (node (lf 178127595151426) (lf 6715398554930970476572) (lf 178127595151426) (lf 178127595151426)) (node (lf 15772246187) (lf 1117012562409160794) (lf 15772246187) (lf 15772246187)) (node (lf 3260711) (lf 765688906493804556) (lf 3260711) (lf 3260711)))) (node (node (node (lf 81373256810629) (lf 3309923) (lf 129749620293668) (lf 81373256810629)) (node (lf 127004935774343) (lf 83570400100368) (lf 127004935774343) (lf 127004935774343)) (node (lf 134705007239381) (lf 136353670299768) (lf 134705007239381) (lf 134705007239381)) (node (lf 8121147479) (lf 105015306240036) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 105564055535632) (lf 134148203708472) (lf 5301739535)) (node (lf 1433647) (lf 117654187327504) (lf 1433647) (lf 1433647)) (node (lf 68725987057693) (lf 819750796135940142) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084797) (lf 12818350140) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5838659591) (lf 13087604832) (lf 9003074085033454960744) (lf 5838659591)) (node (lf 67624059232307) (lf 864774697781821464) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443580645) (lf 963886881375436864) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 1099008059235991647) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 107214866874426) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1908935) (lf 954865386053386268) (lf 1908935) (lf 1908935)) (node (lf 15906676909) (lf 860268901815189512) (lf 15906676909) (lf 15906676909)) (node (lf 3359031) (lf 1098955282677465100) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 134148203773988) (lf 7305658333200028598407)) (node (lf 1400875) (lf 105564391079952) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 954858790057263148) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 118760074313764) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 774708756306296856) (lf 108856349327420) (lf 1204243)) (node (lf 4362461201) (lf 8043483061248158040088) (lf 4362461201) (lf 4362461201)) (node (lf 778327) (lf 116559910404142) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 118760074313796) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 48929945346057) (lf 981891932693938220) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723570860077) (lf 9298122867041077215256) (lf 68723570860077) (lf 68723570860077)) (node (lf 15503777959) (lf 117661971955790) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 1062924286098178056) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 10939531342) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 981870487116922908) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211049) (lf 1004418174752014344) (lf 7584211049) (lf 7584211049)) (node (lf 3506497) (lf 891794094777729044) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 945837291111743508) (lf 1106053)) (node (lf 6509830161) (lf 117660831318102) (lf 6509830161) (lf 6509830161)) (node (lf 61028197523471) (lf 95668786823214) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846315699) (lf 1004421473555382284) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 3441023) (lf 7969759143044550311974) (lf 10403029131)) (node (lf 1417261) (lf 819750793317302288) (lf 1417261) (lf 1417261)) (node (lf 16711885015) (lf 864785692898099244) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185305) (lf 1004421475300212774) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944596496389) (lf 783715955829489692) (lf 1044956066809086012) (lf 15944596496389)) (node (lf 1458324) (lf 954857689203441688) (lf 1458324) (lf 1458324)) (node (lf 1892581) (lf 9298023804341949300790) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 1044943972181205062) (lf 2056431) (lf 2056431))) (node (node (lf 972865490711134344) (lf 95668451147822) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 96718788228421268288241696) (lf 92369446633500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 136353669906544) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 76969840771084) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3244381) (lf 990885382684229668) (lf 1409359877)) (node (lf 1315106069256880132) (lf 1135043458626453624) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361377491) (lf 116561118822464) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980582645) (lf 122605479165972) (lf 16980582645) (lf 16980582645))) (node (node (lf 95118293049483) (lf 11274838032) (lf 7969885246033140170794) (lf 95118293049483)) (node (lf 7315234829) (lf 963875879145439248) (lf 7315234829) (lf 7315234829)) (node (lf 104576584825608357357961242) (lf 981879283209945132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 1004421476105519154) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295441557) (lf 1135014318951071772) (lf 1044953867785797700) (lf 14295441557)) (node (lf 1107989974220161174) (lf 7896026202248525037592) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876069) (lf 8043645209526441345082) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 1098993770618060882) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 100066497790006) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 954858788983521308) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 138546787516512) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 8707628891700623392780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 111055640952868) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 774704900767711248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1098999269854716114) (lf 1117010366607327318) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7986667575) (lf 4228349988) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723143) (lf 117660831105040) (lf 127550328700984) (lf 5301723143)) (node (lf 61026049777679) (lf 119854284357648) (lf 61026049777679) (lf 61026049777679)) (node (lf 139103053766869) (lf 7084387489496965791790) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889558077) (lf 122609640030268) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12282175639) (lf 13087604848) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124557991190806554) (lf 963853888912998424) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7449944167) (lf 1117009268706312256) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 630578718649188360) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682645) (lf 116561320345664) (lf 121506840682645) (lf 121506840682645)) (node (lf 15637995657) (lf 864776897878818844) (lf 15637995657) (lf 15637995657)) (node (lf 7584211047) (lf 122604673597448) (lf 7584211047) (lf 7584211047)) (node (lf 3178809) (lf 990868890010025996) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188959098322862084) (lf 3277175) (lf 1062958370958917668) (lf 1188959098322862084)) (node (lf 90068884532266470469812234) (lf 11275075600) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211661586583) (lf 9297942734051098345516) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 120952655151140) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570207763) (lf 878301993096364056) (lf 127550328700988) (lf 5570207763)) (node (lf 7583834157) (lf 9297861658262689251352) (lf 7583834157) (lf 7583834157)) (node (lf 70925010313249) (lf 963865985285799982) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224653533) (lf 122610311200836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 48932092846101) (lf 94568939651116) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311901) (lf 9298140881439586730008) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642341) (lf 1117010363385823310) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 74771354550280) (lf 3195157) (lf 3195157))) (node (node (lf 1269903) (lf 136352529055822) (lf 1269903) (lf 1269903)) (node (lf 14698504331) (lf 783720904437121068) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 1062954524547579912) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195205) (lf 990873288056274964) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 7969903248337021779988) (lf 1597573)) (node (lf 12953329817) (lf 119857707090010) (lf 12953329817) (lf 12953329817)) (node (lf 12322920488879339913230) (lf 864791195288076342) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867123) (lf 1062926485121916940) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476885643) (lf 107212584542232) (lf 1044926379994939430) (lf 11476885643)) (node (lf 7315234859) (lf 963865983540641808) (lf 7315234859) (lf 7315234859)) (node (lf 14564368537) (lf 94564443078700) (lf 14564368537) (lf 14564368537)) (node (lf 1121531563521933528) (lf 105014769516586) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1243008891726479364) (lf 878307490923020316) (lf 945864778902454340) (lf 1243008891726479364)) (node (lf 16376021140) (lf 9150359763266782461976) (lf 16376021140) (lf 16376021140)) (node (lf 1876131) (lf 1135023666544738358) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 972888576562495562) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 1116988376039227438) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 6715389547731715719196) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 981902374027870294) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 972854491231846412) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 972875381952888868) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 783709901133381648) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8929188018558074372242) (lf 1116998271979421760) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 1004421474092253204) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537246853) (lf 94562496643088) (lf 972875381952970802) (lf 10537246853)) (node (lf 59927477723149) (lf 1116998268757737488) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191345281055680184474) (lf 1116987273641721900) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 12818350136) (lf 16846315707) (lf 16846315707))) (node (node (lf 7822122132367603810436) (lf 107214867333178) (lf 1062970465587003460) (lf 7822122132367603810436)) (node (lf 66524816023607) (lf 9297978751853001097240) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258149) (lf 9298023806540972556346) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 1062968266563772504) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129505521677) (lf 878307492936286266) (lf 51129505521677) (lf 51129505521677)) (node (lf 12027736550504854511682) (lf 783712104586002460) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314407980) (lf 14965792804) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244337) (lf 990868890009927692) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3506539) (lf 129749620326436) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 864776894657298448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1098999269854716052) (lf 136350717116512) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16712130775) (lf 12818350116) (lf 16712130775) (lf 16712130775))) (node (node (lf 95667109314694) (lf 13087014928) (lf 972888576092618808) (lf 95667109314694)) (node (lf 131403384971407) (lf 138546787516432) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353237) (lf 9150422825756193669166) (lf 16980353237) (lf 16980353237)) (node (lf 68727329235005) (lf 108864469516356) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 878297596391964716) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 116558433878040) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7986798663) (lf 9150548936441364922432) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 666607515668217864) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084564) (lf 107215269396544) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638143113) (lf 981901277469032476) (lf 15638143113) (lf 15638143113)) (node (lf 7449960495) (lf 105012487716872) (lf 7449960495) (lf 7449960495)) (node (lf 3440955) (lf 8560181039900245147660) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92919001325703) (lf 3506553) (lf 972892974139195428) (lf 92919001325703)) (node (lf 102815948431499) (lf 783720896249823248) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798002144061472918) (lf 7896026213243641315372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621024313) (lf 129755190755364) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 82814444134824463330082835) (lf 107212584894488) (lf 945864778902454332) (lf 82814444134824463330082835)) (node (lf 1369155863667130384) (lf 837761899868667928) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 12987084341976450695200) (lf 1135002771931267118) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 129755190755396) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054144109948558278664) (lf 1116999921515298860) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564735) (lf 1116976278525575192) (lf 1564735) (lf 1564735)) (node (lf 1621361843598311524) (lf 981902380738756694) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326229) (lf 972852292208853000) (lf 3326229) (lf 3326229))) (node (node (lf 1826967) (lf 119860996104282) (lf 1826967) (lf 1826967)) (node (lf 1941707) (lf 94569274916908) (lf 1941707) (lf 1941707)) (node (lf 7852679219) (lf 1004384090159480844) (lf 7852679219) (lf 7852679219)) (node (lf 3342661) (lf 7969759133148945661972) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 81368424349716) (lf 155653)) (node (lf 2214830097) (lf 14227996739) (lf 2214830097) (lf 2214830097)) (node (lf 1941725) (lf 1116987276863143980) (lf 1941725) (lf 1941725)) (node (lf 16577896691) (lf 1004400582834143244) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342520453) (lf 3391869) (lf 1098997064119549988) (lf 11342520453)) (node (lf 129204361715851) (lf 116559775629328) (lf 129204361715851) (lf 129204361715851)) (node (lf 66526426882073) (lf 7084387488397454164012) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 134155384815652) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013723795) (lf 107212585041944) (lf 972892974139195452) (lf 12013723795)) (node (lf 12282388627) (lf 92369178198040) (lf 12282388627) (lf 12282388627)) (node (lf 827459) (lf 954865387798216758) (lf 827459) (lf 827459)) (node (lf 115457138689183988937637950) (lf 134155384815684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88520954912905) (lf 878304193596047406) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581247) (lf 819747501627588636) (lf 1581247) (lf 1581247)) (node (lf 15638257833) (lf 119860995293274) (lf 15638257833) (lf 15638257833)) (node (lf 3375389) (lf 666609713080860684) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3490135) (lf 91263491948580) (lf 1335435)) (node (lf 417827) (lf 13087146080) (lf 417827) (lf 417827)) (node (lf 12470512451469747699730) (lf 1116992774421282870) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407239156768868) (lf 1004393986301149204) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 15944059559941) (lf 13087014947) (lf 93463052255274) (lf 15944059559941)) (node (lf 59927477723179) (lf 864791188308672528) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133398278219) (lf 116559776055340) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 122607492333618) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312403) (lf 981891931620196380) (lf 945866977925742660) (lf 10537312403)) (node (lf 65424633258007) (lf 7895990173451506008088) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990891) (lf 100063075106870) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 1062972121162809418) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 774704905331245084) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 1117010363386036310) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 747674507984289804) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 118753161838628) (lf 9463472261)) (node (lf 127005338443943) (lf 963853888912556048) (lf 127005338443943) (lf 127005338443943)) (node (lf 134705007206611) (lf 119860995883098) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 122606686879780) (lf 2023543) (lf 2023543))) (node (node (lf 1140973579) (lf 107214597963792) (lf 120952453562424) (lf 1140973579)) (node (lf 129753983303820) (lf 14227996688) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725987057755) (lf 6863008546213539004462) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 122610042732600) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 13087604814) (lf 7969939304621831503942) (lf 5838675991)) (node (lf 1405189058262908952) (lf 9150422813661565763608) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 7852564517) (lf 963872581281824826) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 1062972122370768988) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 102265520914490) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14430036103) (lf 819740901605031964) (lf 14430036103) (lf 14430036103)) (node (lf 15906726061) (lf 122609103093823) (lf 15906726061) (lf 15906726061)) (node (lf 3277107) (lf 972854491232043020) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 120952453627940) (lf 11208417415)) (node (lf 127554691580040) (lf 95668786282512) (lf 127554691580040) (lf 127554691580040)) (node (lf 65426915254343) (lf 6715398563727063498796) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 122609103093796) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 138551552344080) (lf 1098999263142838328) (lf 1140957193)) (node (lf 4362461229) (lf 7084252369413516525592) (lf 4362461229) (lf 4362461229)) (node (lf 1826911) (lf 9150449847353957941294) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 122609103093828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 107213927071788) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026781) (lf 963853889584152600) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 1116998268758130752) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 74771354386440) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 1135014321366990912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979607051) (lf 8043744272225569259548) (lf 58829979607051) (lf 58829979607051)) (node (lf 131407344877742) (lf 891817738707189768) (lf 131407344877742) (lf 131407344877742)) (node (lf 3375425) (lf 8707908114877520871436) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 972858889278554132) (lf 155659)) (node (lf 4362346521) (lf 981902379597906006) (lf 4362346521) (lf 4362346521)) (node (lf 129757137682572) (lf 864786797241565230) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577880275) (lf 122604942295052) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 3539325) (lf 1062977062656868388) (lf 5033271307)) (node (lf 8633859947400709554314) (lf 94565516541968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564384981) (lf 954868685662060588) (lf 14564384981) (lf 14564384981)) (node (lf 141303956283625) (lf 122606687125542) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 1135014318682636312) (lf 1044953867785797692) (lf 14161436819)) (node (lf 102816619585683) (lf 6715389545532692463640) (lf 102816619585683) (lf 102816619585683)) (node (lf 876611) (lf 864791190456238134) (lf 876611) (lf 876611)) (node (lf 2105567) (lf 1004421477447696454) (lf 2105567) (lf 2105567))) (node (node (lf 7969714099905612644488) (lf 116561320198190) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 116559508111388) (lf 1581121) (lf 1581121)) (node (lf 16712016041) (lf 14227996768) (lf 16712016041) (lf 16712016041)) (node (lf 3522845) (lf 747674506507878412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 93462246801444) (lf 7158066364012550996100)) (node (lf 1315075282931302404) (lf 136352529055856) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 118211795902611) (lf 102265856589882) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549875) (lf 81368088805396) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887652997286160605194) (lf 89620666875920) (lf 990885382684442666) (lf 9887652997286160605194)) (node (lf 7315234853) (lf 864793387331960848) (lf 7315234853) (lf 7315234853)) (node (lf 51133398212635) (lf 963864884700430380) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266907) (lf 1004411580500721714) (lf 8255266907) (lf 8255266907))) (node (node (lf 117108525703317) (lf 107212853608476) (lf 1044950569250865220) (lf 117108525703317)) (node (lf 135801968418983) (lf 9297942723055982067736) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 1135007169977909302) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 1004423677276291154) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 12550627467) (lf 12550627467)) (node (lf 178125514752004) (lf 6862972507520915324956) (lf 178125514752004) (lf 178125514752004)) (node (lf 9224444023324234301610) (lf 1135026961187078234) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309863) (lf 7305676342096147333132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3342691) (lf 134148203675684) (lf 1105927)) (node (lf 100617059360903) (lf 1116976278524854288) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510599237781) (lf 138552693555324) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 122607492284452) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239499) (lf 107215269134352) (lf 108856349327416) (lf 3154239499)) (node (lf 3154468903) (lf 117655261069328) (lf 3154468903) (lf 3154468903)) (node (lf 1567320846489067610) (lf 819750797209681966) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732019293) (lf 14965833788) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5838921751) (lf 11275206691) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949019) (lf 864774698855563288) (lf 67623924949019) (lf 67623924949019)) (node (lf 16443613413) (lf 981901279884951616) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 1099008066416705644) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 1116999922454822970) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630345) (lf 837755300114546716) (lf 1630345) (lf 1630345)) (node (lf 16980484269) (lf 1004384089891045384) (lf 16980484269) (lf 16980484269)) (node (lf 3424567) (lf 891789696731480076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3277173) (lf 909835981346619428) (lf 1122313)) (node (lf 32438747504683) (lf 14228455440) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215151174) (lf 783720899605282860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393785) (lf 118753631862820) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1543675923) (lf 878296495538143256) (lf 115454224400444) (lf 1543675923)) (node (lf 7583834159) (lf 702645111196188696) (lf 7583834159) (lf 7583834159)) (node (lf 778319) (lf 1117009267498352686) (lf 778319) (lf 778319)) (node (lf 139105067180253) (lf 122610042732612) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143619751945) (lf 94568939520044) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570860061) (lf 981868288093667352) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266164902) (lf 14227865678) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 765686708007419912) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 13087014990) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 9150566931048665137180) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186217) (lf 1004423672310235144) (lf 70926084186217) (lf 70926084186217)) (node (lf 3522881) (lf 909808493555646484) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 972858889278619668) (lf 1138821)) (node (lf 6510092321) (lf 1117010368419266646) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339946054) (lf 1116988376374771758) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 990868890211549196) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 3473791) (lf 972868784883204134) (lf 11476770955)) (node (lf 3020251173) (lf 837765192095219728) (lf 3020251173) (lf 3020251173)) (node (lf 14564384921) (lf 864785693971841068) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 1004423674323501094) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182728842672787832836) (lf 878297595318222876) (lf 1062970465587003452) (lf 10182728842672787832836)) (node (lf 1999026) (lf 7895981166252251250712) (lf 1999026) (lf 1999026)) (node (lf 1925349) (lf 116560447143990) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 1062958370959122502) (lf 2056415) (lf 2056415))) (node (node (lf 972865490711117960) (lf 107214061436974) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953567392) (lf 1116985077034582044) (lf 12953567392) (lf 12953567392)) (node (lf 7315742763) (lf 138552693194864) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 76970377641996) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3277149) (lf 1044928579017981988) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 702645106632753168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410953375891) (lf 963875884648546368) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205973) (lf 1004411578487455764) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537246859) (lf 13087604752) (lf 7969939289228668715050) (lf 10537246859)) (node (lf 33538124849165) (lf 981890277923356688) (lf 33538124849165) (lf 33538124849165)) (node (lf 104576584825608357357895706) (lf 981879284283686956) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 1004423675128807474) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 94569274826796) (lf 1062968266563715140) (lf 10537312389)) (node (lf 1107989974220062870) (lf 819738701508034584) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315726437) (lf 864793389479493690) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 1099000918718709842) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537051025429) (lf 107214598438966) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 7895990175650529263644) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 1135043453861691488) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309867) (lf 801717703512834060) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3260777) (lf 118753161871396) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 783712100156669968) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 990910679573217428) (lf 119858042503258) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 113038991888536552793096246) (lf 12818284580) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5301985295) (lf 119857706909712) (lf 129749620391992) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 7516979216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510733455517) (lf 954865387261345838) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 118753161895996) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429659287) (lf 138551552704636) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 83569326800920) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986815079) (lf 1135023667215827008) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 630578719186059272) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 963877535526600768) (lf 121506572181645) (lf 121506572181645)) (node (lf 1908953) (lf 9150449837458353291292) (lf 1908953) (lf 1908953)) (node (lf 7584211023) (lf 1004393985495842824) (lf 7584211023) (lf 7584211023)) (node (lf 3211577) (lf 1044912086343778316) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188963496369373188) (lf 3375481) (lf 1098987168514752548) (lf 1188963496369373188)) (node (lf 102816082665643) (lf 11275206672) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076798002144061571270) (lf 7084369473998944649260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 122610311200804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422773267) (lf 878304192119652376) (lf 129749620391996) (lf 3422773267)) (node (lf 7583670289) (lf 774711505085366296) (lf 7583670289) (lf 7583670289)) (node (lf 12987084341976450695256) (lf 9150548926545760272430) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139104664527069) (lf 127556167467076) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48930482233353) (lf 94565516730412) (lf 48930482233353) (lf 48930482233353)) (node (lf 68723570745373) (lf 83570400690200) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605860044900) (lf 119853210615886) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227925) (lf 74771354583048) (lf 3227925) (lf 3227925))) (node (node (lf 1826971) (lf 138551552344142) (lf 1826971) (lf 1826971)) (node (lf 129207314768011) (lf 819749701456150572) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 1062924286098661384) (lf 1990771) (lf 1990771)) (node (lf 3227973) (lf 1044916484390027284) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 7969939277134040809492) (lf 1138823)) (node (lf 105563922071704) (lf 119859854573658) (lf 105563922071704) (lf 105563922071704)) (node (lf 1728595) (lf 116560447733814) (lf 1728595) (lf 1728595)) (node (lf 68727597867109) (lf 1098955282677751820) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624500363) (lf 107212852977692) (lf 1062940778772856870) (lf 13624500363)) (node (lf 33538124898341) (lf 95663954444304) (lf 33538124898341) (lf 33538124898341)) (node (lf 136903762026649) (lf 94565516820524) (lf 136903762026649) (lf 136903762026649)) (node (lf 1153058410315186392) (lf 122606955561002) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1243008891927830532) (lf 107212853329948) (lf 972886377069330500) (lf 1243008891927830532)) (node (lf 1998996) (lf 9297933715856727310360) (lf 1998996) (lf 1998996)) (node (lf 1925351) (lf 963870382258569270) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 1004421477716131914) (lf 1958111) (lf 1958111))) (node (node (lf 3959644171) (lf 1116999921649516590) (lf 3959644171) (lf 3959644171)) (node (lf 565315) (lf 7084324429206577840156) (lf 565315) (lf 565315)) (node (lf 109412288176133265261412394) (lf 9150566962934502342742) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195173) (lf 990868890009763852) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4026990628) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 819738698689216528) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929206032956583854226) (lf 1135012670488936512) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549861) (lf 1004423673115541524) (lf 16980549861) (lf 16980549861))) (node (node (lf 11610988677) (lf 107213926793232) (lf 972875381953036338) (lf 11610988677)) (node (lf 130303739125901) (lf 1135012667535654928) (lf 130303739125901) (lf 130303739125901)) (node (lf 9224371956933029675162) (lf 1135001672419639340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 14965833784) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 105564391079971) (lf 1098999263142838340) (lf 1237015)) (node (lf 66524279136281) (lf 7084387477402337886232) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 963886880972783674) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 1062972122102333528) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537050976269) (lf 107214866595898) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027664488512300269574) (lf 9150368772665060474908) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788191944845590572) (lf 122606687084582) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326257) (lf 1062926485121597452) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 134148203708452) (lf 11208302727)) (node (lf 128104447402121) (lf 85768349646864) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 138549740404832) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 14965833764) (lf 16712130743) (lf 16712130743))) (node (node (lf 9346855575561) (lf 10939662352) (lf 972892974139195448) (lf 9346855575561)) (node (lf 855780147877691534) (lf 756690509505986584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832803997) (lf 954868685796278318) (lf 14832803997) (lf 14832803997)) (node (lf 68726792364093) (lf 108858027065412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 878301994438541356) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 116558434009112) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 981890278326222912) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 666607516205088776) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084556) (lf 105564055928896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127557845958792) (lf 116558702313500) (lf 127557845958792) (lf 127557845958792)) (node (lf 7449927727) (lf 122604673761288) (lf 7449927727) (lf 7449927727)) (node (lf 3506491) (lf 8707754992490189996044) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10268778631) (lf 3539321) (lf 1098993765584617508) (lf 10268778631)) (node (lf 129205167038635) (lf 819749693805658128) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798001593970114710) (lf 819749696624312364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 129749620613156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 116561320017944) (lf 1098987168514752572) (lf 10134659219)) (node (lf 1466419) (lf 864783497632940056) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450662432) (lf 1116988373153480750) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609606910172) (lf 129749620613188) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054252200188107210772) (lf 1135014320024813612) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 532543) (lf 1134990677303492632) (lf 532543) (lf 532543)) (node (lf 1621361844068098150) (lf 117661972037718) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375385) (lf 990866690986770440) (lf 3375385) (lf 3375385))) (node (node (lf 1826959) (lf 14227865635) (lf 1826959) (lf 1826959)) (node (lf 1663117) (lf 116559776645164) (lf 1663117) (lf 1663117)) (node (lf 7986896979) (lf 105012755988492) (lf 7986896979) (lf 7986896979)) (node (lf 3162439) (lf 8117333085738890510356) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 891794094777925652) (lf 286725)) (node (lf 4362346525) (lf 14228676720) (lf 4362346525) (lf 4362346525)) (node (lf 1810573) (lf 1135001675372658732) (lf 1810573) (lf 1810573)) (node (lf 16846332147) (lf 122604942196748) (lf 16846332147) (lf 16846332147))) (node (node (lf 11342651529) (lf 3416479) (lf 1044956066809085988) (lf 11342651529)) (node (lf 129205167022219) (lf 963864884028997648) (lf 129205167022219) (lf 129205167022219)) (node (lf 66526963769369) (lf 837764095133827116) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775554793) (lf 1004400584578973734) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 89620399128600) (lf 990907372917112892) (lf 14161207443)) (node (lf 16308953267) (lf 1116985076766146584) (lf 16308953267) (lf 16308953267)) (node (lf 876647) (lf 837769593765707830) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 909835982755938374) (lf 2105595) (lf 2105595))) (node (node (lf 119307817394325) (lf 864786796906020910) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564859) (lf 837761900137103388) (lf 1564859) (lf 1564859)) (node (lf 16712016101) (lf 119860995424346) (lf 16712016101) (lf 16712016101)) (node (lf 3391773) (lf 666609714423037964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3539287) (lf 972868784883023908) (lf 1597579)) (node (lf 1368227) (lf 136352529055840) (lf 1368227) (lf 1368227)) (node (lf 12470512453668770955282) (lf 1135007172930797622) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905641320661) (lf 1004400583371014164) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 24740957921293) (lf 13087146019) (lf 972870983906459690) (lf 24740957921293)) (node (lf 59926403964941) (lf 116560446799888) (lf 59926403964941) (lf 59926403964941)) (node (lf 67626206978131) (lf 116559776186412) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615707) (lf 122607492366386) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295408787) (lf 89620667432988) (lf 972888576092618820) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 783709904489005080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 1116992771199860790) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 1098989367538212938) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 878307492667850806) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 9150359765465805717532) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 9298276023513268551766) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 8560036924712169029644) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 120952453529636) (lf 10000343173)) (node (lf 100616656707719) (lf 981868287690473488) (lf 100616656707719) (lf 100616656707719)) (node (lf 121510330785941) (lf 14228455520) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147507) (lf 105014769303588) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973575) (lf 102265520603152) (lf 127550328635448) (lf 1140973575)) (node (lf 129753983303820) (lf 136353669906448) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332555816989) (lf 7084369475098456277038) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 129757338239032) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691175955) (lf 14228676776) (lf 8560262143176444936274) (lf 3691175955)) (node (lf 1531963) (lf 954868684319883288) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 9150548933142830039098) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 1099000919389798492) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 107214866743354) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575395639430) (lf 9150404801462079504412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 122609640030271) (lf 16980484325) (lf 16980484325)) (node (lf 3309875) (lf 1044912086343712780) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3178869) (lf 127550328700964) (lf 13355901063)) (node (lf 127554691580040) (lf 100066832859152) (lf 127554691580040) (lf 127554691580040)) (node (lf 48934106488855) (lf 6862972516317008347180) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 115461539381284) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731785) (lf 734172511369134104) (lf 1062977062656868408) (lf 2214731785)) (node (lf 3154485265) (lf 954848893110288408) (lf 3154485265) (lf 3154485265)) (node (lf 794719) (lf 9298023799943902789678) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 115454224400447) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759301653) (lf 116561320181804) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723839311931) (lf 963853890657894424) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 1135012667536048192) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 972852292208590856) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 14228676686) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 963856088607408156) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 1004411577682149384) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408193) (lf 81367618846740) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3359055) (lf 990873288056471572) (lf 286739)) (node (lf 6509830169) (lf 117660831187030) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556295) (lf 116559910862894) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 909804096918732812) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 3359103) (lf 1099005860212703268) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 1116987273641295888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136903762043093) (lf 7896071249239915102252) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956283609) (lf 1004413778718703654) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 107213659275292) (lf 1062968266563715132) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7084324427007554584600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876579) (lf 864791191529979958) (lf 876579) (lf 876579)) (node (lf 2105535) (lf 990900776048754758) (lf 2105535) (lf 2105535))) (node (node (lf 972865490711134356) (lf 963877534318641198) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362575929) (lf 981877088213221404) (lf 4362575929) (lf 4362575929)) (node (lf 1117020816129425576) (lf 136353669906528) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359007) (lf 765688905285795852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3490139) (lf 93462515236900) (lf 1089541)) (node (lf 1315106069726666786) (lf 138549404860528) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 133605361361107) (lf 1116994973444538426) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662549) (lf 122605479100436) (lf 16443662549) (lf 16443662549))) (node (node (lf 9887652997285959254020) (lf 107212852920336) (lf 1044928579018194986) (lf 9887652997285959254020)) (node (lf 4094009357) (lf 102262098051088) (lf 4094009357) (lf 4094009357)) (node (lf 67626072694811) (lf 963864885774172204) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255135803) (lf 1004413779524010034) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876933) (lf 1116982328255512604) (lf 1098993765584617540) (lf 10268876933)) (node (lf 855784546461073558) (lf 6863008534118911098904) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1597603) (lf 9298276005921082507318) (lf 1597603) (lf 1597603)) (node (lf 8658034785) (lf 1062972121699680338) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 7084333436405832597532) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 9298276025712291807322) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 7748398199865981878284) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 4563894308) (lf 1006706695)) (node (lf 127005875364007) (lf 1134990677302771728) (lf 127005875364007) (lf 127005875364007)) (node (lf 134704738771093) (lf 117659019247702) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896951) (lf 12818251812) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301723147) (lf 13086867472) (lf 118753161936952) (lf 5301723147)) (node (lf 3154468879) (lf 1117010363385823248) (lf 3154468879) (lf 3154468879)) (node (lf 1567305453124927516) (lf 9150404811357684154414) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727732019261) (lf 108856349286460) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10268893331) (lf 11275624560) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 9150449835259330035736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134156258181349) (lf 116561118232640) (lf 134156258181349) (lf 134156258181349)) (node (lf 3318163) (lf 5460866824533992112136) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 1135014320964337722) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638143175) (lf 954868684588318748) (lf 15638143175) (lf 15638143175)) (node (lf 1135037413930598572) (lf 105012487553032) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506487) (lf 945832893065232396) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 945864778902454308) (lf 13745036271623)) (node (lf 32438747488267) (lf 117659019165712) (lf 32438747488267) (lf 32438747488267)) (node (lf 103367511432038939215151126) (lf 783720900679024684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295481) (lf 122610042732580) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1812111379) (lf 783715955561054232) (lf 118753161936956) (lf 1812111379)) (node (lf 7583686673) (lf 702645112269930520) (lf 7583686673) (lf 7583686673)) (node (lf 1827035) (lf 1135023666007867438) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 120959097602116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 107213927219244) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221912093) (lf 981868289167409176) (lf 35738221912093) (lf 35738221912093)) (node (lf 1908841) (lf 14227996750) (lf 1908841) (lf 1908841)) (node (lf 3391763) (lf 801715505026449416) (lf 3391763) (lf 3391763))) (node (node (lf 1826977) (lf 10939662414) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 1116978477548699676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194665) (lf 1044909887320481800) (lf 7584194665) (lf 7584194665)) (node (lf 3547567) (lf 945837291111481364) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 990873288056537108) (lf 1204357)) (node (lf 10805813401) (lf 1135024766928781398) (lf 10805813401) (lf 10805813401)) (node (lf 12322848423038629232654) (lf 1135002774884286510) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224480056519836713138) (lf 1004423672578670604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 3506559) (lf 972868784883269670) (lf 13624254603)) (node (lf 4094009387) (lf 864786790262095888) (lf 4094009387) (lf 4094009387)) (node (lf 136903762043033) (lf 9150449846254446313516) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410315284712) (lf 1099000915765919782) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1243008891927830546) (lf 878301993364799516) (lf 1099005860212703292) (lf 1243008891927830546)) (node (lf 16376021140) (lf 774702705234247704) (lf 16376021140) (lf 16376021140)) (node (lf 1990885) (lf 116560447275062) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 1099000917913403462) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 95668451278894) (lf 1269787) (lf 1269787)) (node (lf 17181450430) (lf 1134999475544096796) (lf 17181450430) (lf 17181450430)) (node (lf 7449960523) (lf 1135043459767304312) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 891789696731217932) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 1062942977795899428) (lf 4630585349)) (node (lf 1368103) (lf 92369177477136) (lf 1368103) (lf 1368103)) (node (lf 8929206034056162730178) (lf 105564391342144) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114405) (lf 1004413777510744084) (lf 16712114405) (lf 16712114405))) (node (node (lf 11610988683) (lf 94560953065488) (lf 8560262121186212380714) (lf 11610988683)) (node (lf 59927477723173) (lf 105559559241744) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410684874907) (lf 9298140892434703007788) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 1062954527366152242) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295474325) (lf 107213927809068) (lf 1098997064119550020) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 819738702581776408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 864793390553235514) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 990910671653404760) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537051025421) (lf 1116999922186387510) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834057990151) (lf 8043564128240474112028) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 1135043453861691504) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326251) (lf 76969840934924) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 120952453562404) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 819740897712504848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098997070630109332) (lf 1135026964140097626) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130803) (lf 6375833636) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 119859854393360) (lf 134148203774008) (lf 11745222795)) (node (lf 96218744414351) (lf 136347495694352) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353243) (lf 837765194645454894) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 122610311200828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 783720904101576748) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 1116976278525296664) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 963875879816708160) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 8117197971152999383048) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 981891934036115520) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1777801) (lf 963856087936253980) (lf 1777801) (lf 1777801)) (node (lf 7584210991) (lf 860285394489851912) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 1062926485121695756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188963496839159814) (lf 3424633) (lf 945866977925742628) (lf 1188963496839159814)) (node (lf 96218878664843) (lf 136350717116432) (lf 96218878664843) (lf 96218878664843)) (node (lf 8191327264458147414166) (lf 819749695416352812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 127556167467044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570256915) (lf 864780748853870616) (lf 134148203774012) (lf 5570256915)) (node (lf 7583834129) (lf 783718704340123672) (lf 7583834129) (lf 7583834129)) (node (lf 12986944728738600517664) (lf 95665028595758) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445872513900345131228) (lf 127550328922180) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846089) (lf 107213927350316) (lf 48932092846089) (lf 48932092846089)) (node (lf 11658630518499585654812) (lf 1116976278525444120) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 13282196226605860044900) (lf 7516979278) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277077) (lf 990866690986704904) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 117661972848726) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 837764099965665324) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255348851) (lf 1062972116733624328) (lf 8255348851) (lf 8255348851)) (node (lf 3260741) (lf 1062930883167944724) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 8117540251321749930004) (lf 1204359)) (node (lf 303139) (lf 1117012567442522202) (lf 303139) (lf 303139)) (node (lf 63228026216531) (lf 963870387090407478) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681444) (lf 1099000914021089292) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7453250302387237781643) (lf 107215269134371) (lf 7969939287029645459494) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 95665028186128) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711884953) (lf 1116987273641574444) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410180968664) (lf 1004421475568648234) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 86321931657363) (lf 116559172567068) (lf 1044943972181000260) (lf 86321931657363)) (node (lf 1499191) (lf 6862972505321892069400) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 9150548930943806783542) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 990902975072010314) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 1135002774548742190) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 954857689471877148) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 117655261151318) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 1044912086343516172) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 4563861540) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 837753097467133968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8929206034056095482002) (lf 117659019165774) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549845) (lf 1062972117538930708) (lf 16980549845) (lf 16980549845))) (node (node (lf 11611119757) (lf 95668450738192) (lf 8117540267814424346674) (lf 11611119757)) (node (lf 11611226252) (lf 6443089936) (lf 11611226252) (lf 11611226252)) (node (lf 9224371956933029609626) (lf 1116987273641852972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 122608834625592) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 105564391891008) (lf 1062977062656868420) (lf 1677910035)) (node (lf 66524816023577) (lf 954865385784950808) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693637) (lf 116560715579450) (lf 7315693637) (lf 7315693637)) (node (lf 141304157634752) (lf 1099000919121363032) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 51129237020685) (lf 116561320296506) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 7084369465202851627036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314358828) (lf 14965833791) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162419) (lf 76970377838604) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 108856349327396) (lf 13355786375)) (node (lf 11342758024) (lf 85769423388688) (lf 11342758024) (lf 11342758024)) (node (lf 48934106587207) (lf 136350717116528) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 108864469516324) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973581) (lf 13087146000) (lf 990910671452045368) (lf 1140973581)) (node (lf 1071961176664260774) (lf 6346382606463792283672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103053717661) (lf 7896071250339426730030) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419804) (lf 122608834625604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 878304193461829676) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 1117009266021957656) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040927463) (lf 981890279399964736) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 8117233999950018412552) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 107215269527616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 116558702444572) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 105012487815176) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 8117540246923703418892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11342520455) (lf 3187075) (lf 990910671452045348) (lf 11342520455)) (node (lf 129204227498123) (lf 837764092583575568) (lf 129204227498123) (lf 129204227498123)) (node (lf 1777753) (lf 819749697698054188) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 129757338239012) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10403094675) (lf 963859940656201752) (lf 945866977925742652) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 116559508078616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 843877) (lf 1135002771931398190) (lf 843877) (lf 843877)) (node (lf 1139548161054703836) (lf 129757338239044) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84628054252200188107210760) (lf 819750800632234030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 9298275989428408090648) (lf 516155) (lf 516155)) (node (lf 1621361844068098148) (lf 117661972168790) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3424537) (lf 1062924286098440200) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 14228414560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611403) (lf 963864889532268588) (lf 15906611403) (lf 15906611403)) (node (lf 8255332435) (lf 76972189581324) (lf 8255332435) (lf 8255332435)) (node (lf 3211591) (lf 81367887446036) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p30366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4836113920ca3d713c48f5522584524892901c3872405486e1d4921aa4c3084c8ec51e98b3647a28e7c615239d464e1ce9192a473150411a51b7873e46da8dfc4ef237d0b7e1c582de851308a4144428d84520a32145c229051512e627784b887ef0e9c1fb433187120cc219ac38906690cde1c4833686c30e1c1b0435b870e0d6a1acc38706b10966113825884b7089c12d428f84520a3a21fc3a9087d10e61d4843884a7089c129447d89e211f223dc4f108f511e62788478865f0e24197433387120cca187c22b061d0a461148290887b0ea421e447589e211d223bc4f108ed0e5e1c28396872b0e141ca44c189de130225ec4ef097912ee27784ba897f13bc25f43c7874a0f1a911c495247110de1d484368a5f14bc911525f843247728c7c4f1231d465e1c49196a4bb219c310525b82fa496641e877f90f21dfa3c8c79103c9495e02083b2a4ab046c8f183b2a4a703cc1d84825908620923e6c8790f99494613a8358a49f06940eb524d8c420ecc925c7f910dd492607883b0a48f08641cc524584360e62921c77910dd1a7e02e869e878f01a42b583c6a48308ac35b86b1061d48fe06c80d7005948f61c4865d02a60cca91dc4e70e6e13e291cc155244d48de1038365246b06640e45233841221140e4878d8fde1e32918d23114c60bcc53a523185e20bdc6014f778d6e0d6a27ec4e709f93d7e0d0802c9eaf20f443bc87910ed3d4e7a98afd06762be27a9c33f067a306a7a7cf531eae07040e18f4e9eaf3d7c0de8f569eb715942c74f539eb63d4c0df8f76a45f01740238088a45b1efc3f843b1873a010408c91e3076130966128b06a4570ea422b5229834602cc0eb522789e2198c1e1847aa44b0e9c2d58530a4471484010825886bb0e1c1ae522183ce07c40c547b78b2a022c2888271109a1f8c3db4c2598760ce4612521f83de07ec0c5521da40e085c0f881daa437040c21e5219803600840445217808e04ec90ac01f0111484e27884a0a4230c3c0168281241f06b41af520d80ba096221bc4ef09e210da905c5690ace1c82904c27506b50bfe11282fea40f085c0c5520585de339221dc3a9020610ea901c6b706b948061d4843aa3ff215c3adc8370eb50956113856504a90d7e1c3835ea3fb0e1c35b835e85c70e2c17151fb870a08641ca51f98a7215ea8fbc2df23eb178c2f0853084e7088c0458272a3e70f1c1ee51f18a720ec28f7c7110e0e1a728f6c7270dc547ae0aa8478875f00f41d751e98446023c13947f9906e1fe28f3c1e703e2064a8f2d18902311de641b8778a3c71fec3bdc7e30ef5458e2b59162a3c315242b291c2a3bf1cec37e51dd8e760e628edc72b07254766273873309f5475e1ce83af8a7e0eba8bcc53d22f147563df8770a3a7470c39c8720a3a305dc0b89000a0d7023c13847bf90fe1efa0cac1950a8a15048a14195a0d214f48354191832207a40ca51cf821a10fa193c381064d47363aa87f2a39700dc1d747b991221ee28e4c4e709f6071c8e3c83b0f0f221c3c351c582aa064a349c4870d25470e35986b10a61095e1138256a2c7089c8b151c1833612d28dfc6b9085e12f28dec7eb1083210c42051bb809245ec01651b982a6086c0c941e18932160434a41df83be079c0f042338a7608ca8dbc55d00ae0f028dac09b0a46148428e8291035200b28d9c79d0eab22043aa469f80d20f7234dc69f0e121a6a8d8c85f0f3d46be10f8232a35b1b5c2de51ab8e861fc28d4c29522ad0eae1ce83aaa34f17bc2dc474f8e9e433a11ac21f007608d28d2c5930b711d3e8228043043e14cc1d987f90e9e1e8c11943b3873a0eca8d1c217031d468606081cd03a207fa8cfc3af0b7a46763fa885f90e2217a8cdc6d90c4546662f785788e971d2c4368622846b0ae411a51978cce057c1994807900e21fc3f84231807a088c14f8547046146560c2818103fd464e2a1804107654646079811aa31f199c0af8478a31b08240f284f90f1e224441c518b823646263d0877790c21dda8c3c6870d1a1c828c2c781108621ea8c1c1eb03d20b8c38b83348d270e040a1864d06521a143e5889110e91a2e04a80c08b7f1a2c34987208b7716fc28085baa303164c2de517f8a1215ea8bec5310bca181c39047af800e00143d7517b81fe03f40ff47a78ab245f42bd8701a2f61e9a170c38b05c11bfe37f87070e011ebe2fd82fe8ea31d443d74803906e200a3fec87f100d1d0e3a187fca2fb001c0008559047945ee43f884e8f6321fc3d851798db216f28bbc15503fd206e3a5881aa2eb155c1df48518af61d1e3a38850a2e715ec284861e8f8b1d2c3e247ff8e8e1ffa8b8c80910e220623d4c7a911021f028b7c80d0f6945b644087a885bb0e2c16e480d8e9e20328b5c72d0d0545a643f87a68f871f0c3d9c8710f651db641f88650ed9459e0ac815d005945960ad81570059053e0a8814f00590e661c28398a2c701a412c4fb3855a0aac14a8fb2a2c3420c1598f9aa2bf0a64854515d83d207c40ee515b844e0084290825aa2b307ac0f981dca2af087c11851558e1e1c1c0d2835c931345544ef88cd05de26228aad15513320bac46f4a9585da0bdc54a515585da0bdc460515380c201940ff515185da0bdc55043ad873a0eb28a7d14f22a200c401a8f84a2a3453c7ac803b1e9d453e0198039007e3d428a6c2150725) (ReplayFast.packedGroup 6 0xaac8255337a11a0aac7f25335888a13027c5c4851af932de0e081c31f152ea65d08cb7098e2ea25d0c4c509962e828b0d161055a0aac7f053338baa211a998c15f08f94966107925895e71314579532f8d4e49ea0bfc20f02fd4cae325868298f7050c0a28c7a8217050c99541078216041c0ff532d885211d2995c72f041e121c92c5329870e06940ff5327834a0d7a992c1a707e212fa991c7330b6a1a9c26286e4a64302ec09a81dea5fb053497e531f8fb21f9a98ec09526394b7e96f83b2a63b1694146531b89c21bf298cc1a524054c5e0c482648263036412682e28247048c098802ca62b01140604789885211e20e2c4e7090605148e584fc82f306641bf82050f12071406f80e50ede1dfc0bc47898f121e143bf874d01c205e2989c051047d4c462188454a61f0b740fb8336a5e74bcc0e4530d88324c2e408883ea613057c23d530782aa11ea982c2f51809478627c91e10dc549ee394927aa60748fc171530187520e9c25d52ff8ba2078a97ec653064d4bee41c84faa5f30fcc0d784bea5ef0e6497ac7090e164b92979c78b0fb94bc6024868aa5df012406052ed84ee0b82975c37f0fae1d341a7813d25d30bf419952e789360642971c24105be0b7438b92e2a5cb090417192e383ee0cd2970c429231d4b7e2bd92dd8e8e1fca96dc06d046e15bc13352c1870e4b0296cc047239200b296bd1e109f14b563f1819b0d4e079423184b2a5a7208c41e52d1905a20ea953d28f07654a9695382750732079c0f592a4a59f1c4c942474983d60e620a0c821107213f209fc141027e0bfc3e28748a59b09ac950c19925414b2e0d081a300594a861b692a0a593050c0bf51fd834a47f2963c7090e221bf2962c65f0e414b0e2ef8418a5831aec1ae92bf8c1e1c8295ec57b25771d1c3ce52b98e160b8a95bc7eb256b210427e52b38d7e0d7a958c429097a1c4423c52af84ea4a140f991fca55b081495585dd86da1772955c4cb0e5213ea954c73b24894a9e13a87070e160d7c0f99284a54b4a14951c71306bd4a863548350a53f1694145517789e245da08fc129023e00b2938c849104611c20f1c0c303c649c294ec5af0819496627e925902fd47c639991f124c14a6e0369299846e098a94bc2dd05c6178414752958a8e4a4e0219291875646bc947c7a50ff5498e1c9926302fd4a368b28334a517035420d52898d8213022eec6a903320dfc26587290412139c41c883b0fae1e1c4308351069e07240e586e50dc614f404585950bf603c42dc885d0f621efc3cc827105fe19442ee8846a50f054c19952678baa499a942c27505c14a0e3c6888ca5033ec415c90b8a4ff09ac161527d82a60cd293dd1f109f549e62b28256a4ef175420c44b58d4e12d293ac541057248e48d885bca4db0824936527383621b0425f527186a209ac170526f8b8e18ec37b526da4c249ae8e381caa4d346f427d526781961062932d24b0755498e3c087eaa4a3206c3fb52118d4e12ca904c0cb0e9947de0fb8192a3e31b948f0c8611075476e1d987f90f29472e3a68838a393016402d81fea38315242c751ad83ca212a8d4c01d011146862a1924ca33f15247ad518d8d4e21b28c1c72922eb132c27c453d8dc614f43725173845648428a6c04923411ede11187b6a0d7139c8c64c25873a467a44cc53722e5225e1c591f6912b08248e448938a8a466a448c53d23591a4e19e8692911f0e1c9284887806e47c2442c38b241122067a98c2490ff089c8f0487986fa476a439c39d239521c62cd906a90db13a48e0486583da460a421c39f22e908ce10f823283c319640f048378a7646a2116c21f045909c6111827087df0e841f744fb89ce13ea1ddc39f07750f061cf83c086530e04194423f844208fa11dc221047508f6110823c8473088411c43eb87420faa16ac38305a908be10f822e86030894180482f86fa45321c9c37d07251fbe02083ac884b0e8c21243bd873e0ef21dfc39f077d108e1d18422896b13a425a441989da10623c7c7ef0f1d1fb63f787ec8fbf1fbc3ef47d18fde1f423c1c7ef0f05079642181e48f17210c3c548139086204a3f1c843105d1e0642187808f7b1f8c3de47a58fc61e923b4c7e30ed11d763f1875c8f931f8c3e44011906e00423b3c8370ecd207641b881c90c72194431481190ca2042411c879104503ee44380fa90c3221c442482d910e20b23ecc8870fb1211e44888468e9b22443a6482b912220aa410c8911041203e448880e8faf22443eb47cb91221f2a32ac8610ca9216e430886c906b218441a482990c220a23f0c8610fc120ce4388832901321c440447bb90e21eea3b1c8710ec51f5644087d48f3321fc3cc474190fe1d0240bc87f102d1c1644a8704909b2264382484b912e1c12424c8930e09211e44787048cab21cc32a459d90b61672288c8490a211e6642385108f2f21342884795909614420f2c79703c91e4e3ca81e48f1f1e640f2476f8f2607923a6c78f03c903ee3b780fa80231d3400847498e9200423a2c74500211d063a0801086a70dfc1a9434f86fe0d3a1a8c37f06a112ce27484b288db13ac236446f89d611ba238c4eb08e1105e2768416882b13b420a441b89da106a1f4c3a107d10fb61d083ec87cf0e841f344278746109a27cc4e709f113d627384f489ef139c27b523b842a48ea7bbc3871eed)) (q (ReplayFast.packedGroup 6 0x4ec475053e7815a4fc29f1c379006a0eca9e0c3b31de90de69e083792812396a9e0ce5b1c864f040568e770bde14d41c4838b00ba096c2a893d58af2215c3fc83aaa78339ec20483791bfa00f472d539985ce0bc467147618ec21d540394e8b8bde0acc2dc4ddb8aae15e2642cddf00a63b6a1bcce5b015a390c1bc93f11cee0ecc3f9874727ce393a3abc2ef05ee2c821bcc0ad1c864ed49f88e771cbe373c2ab805310e61fec3f9875d0e8e01cc2bc93f90bde102473d40ad9c8602b41bc8e4f2802396a1bcc0ad1c860e241c5825504ba32141bc85471b9608b43ab8e309b97501472147579c8602b41c4838b04aa0de43ab854704ba32142b2825b009a1e8c6ef875b27a90de61c48e430716095412e80ad190a0de48d74c85807e4f046e54379815a390c1c4838b04aa09743d187f906f2372c01f83b31bbd2f260b9811886f31e8c3fc88731c8602b41bc87568fc303cc08c47579bb63aea1bcc3890716159412d804d27c638c2056c3891c860e2c12a825d015a0de42a287e10eae377a3f0c379006a02b42a28e4307120e2c2b2825b009a46bc3d1879f0eb61fe442f807310e650140728e0908120ff42038efb1dc23bbc36b918086f302b472183890716159412d804d04aa097472a8dcf1cb6150ca0483b30ff61d74039940b27f10dde36e8e8a81630e1c1c58e28815b02c472183890716159412d801d04aa09741c38e5b1bbe3aec7808035280a0c44754822d0f461e843cf87670fc2217c765838f015a2f24714837906ed2f261c38385276232141a48e9a86f32f241bc8409080e3bec36e8eee97930e1c1c5834906da3a6c14882bd0b223bec2a085bc86ef0e1c1c58385173a2f245d7834914b63a6c1778291057a16449cc8efa815b390c0d980ad06ee38241a480bf280502b607293fb015902c605885470712390c1c5825504ba1d5ea04929081630e24721838b04aa0974a04856504b601341c383851b9e393ca0693f91bfa01cc3ab875d0ec61fec439853f1cf639541c782af155a02c4540836d0b9a2af2a06ce550712390c1c5825504ba5024a05c3fd080e10247318e711cf6164c29f86dd05623092a04c043006e373aa03c52505215016149829528074ec474d4f3381e60e1c1c493a1061e182c799540187120e2c12a825d276a397c6e78e21006e05bc9f287590eee04649ffc0f101e6392c9d08e66a7fb47341d953fb811602349e4ce9b27923b829fcc0e51bf94ea601b83b3239a01ca714c2c9057e16941484ddb87120e2c12a825d1bb6393c02185470aca096c0268e2927521d6c03a817107aa3b0a9fbc0370ff61fcc3ae874700ea0cf48fc53f58eba01d29f9c33d067e31d29d8c38707120e2c14593b105114fc69f8853b0a72396a9f8cef50a8e39da9f7c38707124fb6080830ea7d705149959185a30a05f29f4c2f705de33729f3d3b51cbe4e0433e83d71cd54f7602193dd235d4f960298074a7c700fc0b79362a7c3039403953df8c12040c22492009d33455c41b829327223a629eec79d27b71d1c9c053d9a79a46ba9ebc05327ab05bc03a53d3812a0a429e8c08b015537969da8389071615442ab825b00ba37929e7c51d04b54f363d187f910e54f2e3d28232a7930e1c1c593c78b56027414853c5904a212a9e1c03504654f0601a80331c414ad695a87cea77f096c28f830ea74f14dc9d353bd9036200295ec53b257a08ca56bc545235d2b2e242848715952b3e5678a4d09062b5a9ddd1b322ad4ee627680d503c91ffe3ff8744a76f28f419d8a40a71303c49c453a78bf64e9a9dac38907164ece2b5806904b54ec628e801d04b53a2e2a0915723624602721ce8b252a390a9d7c54726dd4eb60bb80748777155c1dd53ab811e166c1f653a98f4646ba9d3c6730c414e961c4838b070a331c19e8b20a747182432153a1870e0e249cfc10d0c2a0c3a9cec0a124fd4e6e91c879f10be4e662a085b8a72f359419e8d0ea72b0e1c1c5938aa727325c19c8c80a7230e1c1c5929ea48717ec078924305fe1f1c3df877910ce046419f8620a4870cec19c8119248618829c7d2a704654e363fc83b2a717025414453898232462411953878bde08bc3cf879d10be1d1c2dc85070aed4e1601f9383823246248d753818aae47e29bfc08703254df630180f908494dee8ab862126f3216c3d053778bf6188290dc60924354dd6099818ea6e70174129534b890a4d2a9b8c37f0d52211a9b7c043251f0eac9479156a6db08a411382dea57f184c95f536b8d521b92976c02d247e4bb269dc03f045934d617082e304f209142984d339a6a13745e486391a72130c30c872f09b6134469d8d3306ea1a9c6428aad1a6e498441d88610dbe16bc9b4c40705914b0e06a92c28a23206c288530d8426032c98684fca6cf086c1ca5365806a15149b1c07526c346cc8d7535f80a200dc03a935da39a0eb29adc20f26b305f43bf883d09f94d5e0d886c10979478639491e0a6ab0664354834ea6a71ca426284faa6a3194c0a68328a69f0dd41b68c88a69b132c0e5534b828a192c237431b85fa186418d5349899631329a3c73d07311f463e88844a68b45940168305066546ee04a822923751a06326833d0d014d0e2648d90a68308240cd84c724d749ac27c410b867a042a99fc33d02861934194533d85660ab47cf533b85660ab47c853399f7a) (ReplayFast.packedGroup 6 0x37962a285fb235e0bfc282c7bf0f3508ee282879b235e140c27f82ff0f5208ea282d1690f7e1412166c2cd1d35013694a804c9b9f008c1484d0581f23412699c04322ad344615093ae9a0b180c2134ccfa772212a435d3951d3520760b880748f5f0bbc11e47978a8e1c3e02183b2880716542de437b8fda21f2026c37b1cb60134727437986021f243cb42cd859a02b21a0c5af058107b628a808f8a4a190a026ce4b015a0c846fe804d0a0614fc2a18e7b1d020de472381ed0682100c710886b1cce03e4047440381e2010408c91d505fd0d061bc8e47015a0c841c38389070a0cfc1a08d0283db0de472381ed06830d2472a41ed870e0e2468486391a09013672580ad06420e1c1c48385009a07b41a08d0b1a0a0cfc68c83150c6639541b38d1a8683392c0268e2103da02b4190870f0e360d0474084031cce110c73586990cee0e141c48d110716333c1758aaa880717ec056832107120e1407c82ff0f8e1efc40e8867084e188c3108677067e39ac09b844d177e13247384341815a0c842248e6701f234ca0f6ce21015a0c8438783890e3607b407c8e6710d63a041a084431cd61a6433b813316710d061c4838b070a332468582eb154d07b671080ad06420d042018e811a6607b2201c0ad064217ec2014341815a0c840f68d331d021ebc3e087d506820e3c72a4d338892399c30182ff245a0eaa0f6c38707120e140f6486b870e0e241c2844903db342c5988d05025639541b28bc0809b392c6fe804101e202b419081ed008a0ec4026886a95f31d443fd486b82e639ac0b180ad046e02242cdc3db04c10136026805f1cbe157411f81f9a71a1eb20f6c0ad021e08dc0fc81ed0712373c0c5825f02de2be2282c23b0a120bfa201c2ff271a1f1a1bdc37b0a0a396c6fe84031d020c447108e4f1caa3ccc2cd8e4710d602b41c3838b070a0b341c78cd319ba2ebc1b6863f19cd21ae7108041036649522cdc041070e0e149ca83791bca0a4c73d8591071e0ecc3fd87f50ef6217c08d85bd03820db47388d331a61100e1bd85051bfa4e847338e5b08064fbc710859b1c8e0de472a8e771cf5166e1bd8e5b0a0a37f420193ef1c420e1c1c4830f01d64e8473385f91c86023c73d8eb71ca9100e9d08e670bf214946f28e4710d639ec6f9808f8816100c7388e63011e166c252842722e20fb26f9c5251bca391c9d08e670bf200149ff8e211c9e39541d987f710b637cc310486b8a4a379472385952742399c2fc8e550db20a94311886b10be45e273bceb71c873a8c4374e31815a0e2c1c28e308a0b0dec28285431cb514161bd83870712396c740860b061e0c4407585051c4138c614b8e428a0b010429c853f0a66141405682210c16395473b8dfd1cf6393c1bc8e471c621dc42018e63011e1d0402880571b9e0f4c72f4e318232046c0b981c11cd63a64738437b86f64fc42a385450a8238247808efb06220de475d8ecb1c623a6c01f8f33053a34ec3d18779023205cc0b78eeb07b6377a1bdd29306f54e9602191aea6c70ecc2dcd19d0b71466e0289362a3270ecc92884249e6703ac7994ea38ff2464a74cc6f50d22112c321437b9d323824718803f1d460a4c8ab879f10be0dec74d83791bca3b2c77d85911ddf16f436e84071ddd3ade2fc919a86f702b401f8ea30526455c3cd87b1044209ac1bd4ea3815a0e2c1c293951d360a541668a7b18d20bdc6374e99a7de14949498e091d763b2c6f28e9b053a08bc3cd87b11bca3a6c7658e991bca3a6c056822106f70b34160887106f53a66056838b070a390e166838f18d137ce056838b070a0e3c16693a5026633726f2c38707164f4a642c6750c4122462fa862086f7100c7704379870e0e2c2d293d2815b0de4056853b06f600d444882330f461fe49f18e0927824fe2448c37906f600d403680ad0a76390c9da82330f461d6c3fc93e3190a4f8241bc59511210dee721838907160dec41b8de527de147c12d805d279137961bc803f008638c26ebc08d094a0fb241bc379015a3794119437b9bae0dec1bc80ad0a763a8c75483b30ff61e948ab88371d320ab46f94ea386f60de40218ea89baf0dec721838707120e2c28e852504b6007c02e830f1bad3a86011830e9be70dec721838707120e2c75b8ea31be60a4402e8023277d380e42c87a5045d372e11791b10b7137063a3919886f70de47218ea106f60a4c9d88dc1052a380a6e0c2ab06f10dee7508dcb06f202b429d821f1c864ed41bd93e700da455c3cd87a30f3a1d0c3ad87f90e8e4f8c6e08edb1c1232141cf855727ca4fec1e080730af6082c0a2874101ba03d407c878f104e4d2a9f3cdcb06f202b429d91571b9637961bc80ad0a761e8c3fc83b30f3a1d1c72180ad1bca0de429d8ddf1d760f5c77592a78cfa15ea750cdcb06f202b429d93e7254e3a829fcc0ad06f214ec750d1570f3e217c2048ea0a54f4f9c6e58379015a14ec8ab8379015a14ec953538f8a764e3a9f3cdcb27820de4056853b07661fec3d28dcb06f208cc05653c19c8650141bc4dcba7820de40218dcaa7834f041bc803b0086102470453c1815a0de429d93c1045d4f261bc80350086377a9e0c37900861e7c42f8ea186f202b429d8efb234e16542c993c8815b3a841bc80ad00863bd2750cea1015a0de411687a30ff24f9c9e04ea1815a390c1bc8293052a))) (q (q (ReplayFast.packedGroup 6 0x3c01e8e790a720ecc2118e850ff61e9401e82328847129c2548337001e00f473c938f094e12a419b800f0a1600f473c8539249a39e433a8e50801f4fec23f8e791dca3c1477485370bf216741eb8761001e108c72e400f894a0e846eb880b101a206c3ca800f084d1d8627885590aae1b4674683c71dbd108e6df8e790cd619c401d85f91bc6108c9e5881e8847165c27285991096209442084a5011a13bc21184270016052407b84710da213f42358d748da306ec07187610151167678293fb1dd217e473c85371b7e11fc2728e5d043e167428386c98c422144434459d894a17e429b83a11bae202c406885b10361e5430f8423084e154c2aa85570d921b440a49270866f12a42538e790e1a1c6434a8bdb1dca3c1477686730b3a2fac7468b551d1a07ec278871909de362450f8453239e3aac19b8d2306423af25aac559044219cc29b83a1094a3ba421c889116aa17d46bc4beb9e0a3bb43398537074213c427783c71dbe155c5f584a51dd20ea48e7843911223aac5aa85f5044a35e63cc925c97d707ec278871909de36246ce8dab143e114c24191cf11222dc428f808706664832256c4ad095646b22cece790e321c3434a84f11bc600c42ce8e8d078e0f722ceceed1e0a19cc29b855900a215ec42b88550eb6216c03a94090b3a114a5edc4a71cf214e401e83b30ff61e945f58bdb0ce608cc7374bdb807a14e41d987f30e8e2f6c8fc4d7389e23a4c1e38f0c97d739e45f585590aae2f625f5ce791e7e00f429c83b30fe61d1c8fc8be58cfa3b225edc5390a1215642ab8bd9007a49325ecc4f11d2e0f1c78b4b5589e20f846bc8d73098e120c5ec812d16a9224627884ef2661167627884ef0206224421f44a9894e39e427884ef1e8e14dc2ce8ef309523cb41d491cf27f63ad479c85fb0ce64932254c4a70952107422983d7094e12a420e8453079239e42538f470a6e3bcc6f68f1100a603949d444a98952167601e8ef289533d1c73c8ef30b3a10e479685f9095214dc790808d074213bc1d987f10ff61e943cc8bdb1cea2f941558ca297cb0a4c76b4bdb88723cb41d084f117b60f846b544a989e215642ab8e95078e3c42253cbe51cf23abc25384a91de600f429c84371e5a02341d987f1102e37146828bea9b8b167421b8f2d07422f6c6e280f917d5371640b84371e5a10943018beb86223ad25edc4210e822f6c788845f00a63ce41eb8dec97b713c41e38e95079a01446f6459d843e39d2254c4a7011a10dc25484a51dd214e401e83b30ff61da42ce80af03863b4a4fec5a50b9d16761558e68895313bc05081ef03ea12a40ee8bda89530284206843703864e347538e58894f10dc78c8ee50a7200f41d987f1102e4a742538d0517d5129e79084371e323c9401e853907661fc41d184f10952129ca058d7d1ada27f420f8421019e371478e83c91e12155c1db87990e8217640458419102616726e2cd6d09e235f46e284e508c6117c7848417079a20545618de901c61e3aa05cf21014207bc0fa84c5098e502c0ee8be2a81702840f781f50b9a07747688e65056a2e7a94ec0a125395006242857aa71b13bc6c28ca3099617346c54eaf886e02840f781f51c7a38dc0ec8e391c5f129471784ef17b52f9673c8be51c7a38dc757808d1c4600ec76b87a30ece02bc717c1c31c5d3b5e29d803b22ad3abe5f282ab1c4534ce2528d048aeb1d1c2ba4beb86223aba5f2c4491cf22f9472e8e751cd2399429c803d076612943f888171a0a0c447264be59cf211242278ea7014213c40f781f509de07746998eed1dd23b947798ecd094a070c5f2863917d534ce01d853b076614ec3fd87a51a653a9e01d853b056a3b3476b8ed31da212941d987f1102e34141888ea69df3206c9c64e799df250043fd87a51cf2010ca05540d8a160fb2a05cef90a8e46baa00cef928020eb2a04d40909e236042418d8ea81313c47c5c4871f15501627081daa807121c6b95401808639e29ffcf570d094fee2218438a7f3051410784830e52496c27c53f1900e475a9f3c5931032206c40487f707da000c8eb53e38a7e0eaa9f0c0eb07614f2602887408e971d2c3fb4beb89de2fac2408bec906f0a9c41b53c189de2f8c6c584c71b214efe29f8c24a76b1d9c3d191568b5713bc04ec09d0b560fda9c6c7f7075911ae235846926c7104420791ac81a7007406040cf819e034c3a04b5596aa12045ab4b7989e213bc9d84b7386660cd41838b6d849214c2575caeb16f22db42658b7296f3131c2648b789cd71fbc73587faa3c700f49c64115a3c60452537ca6f05ee30d2998c103087d10e627884ef0871386699893631c3110de30484368873040c21c53b18752473a9b1c53907661fec3d293628f5f15e43d78072a6c746bc700533180863802373c7290dcd4a9e5f19255898a2f6a928c6c103620d7a916c5930a7e4d8a300c6010d520c02579c22704c12bae5758af315d9475696e8578a31714e4953517995962b3a8b8c347051d3cce02b823c9d330ad474c47658eee1d9275bc2b522ad3a8e35a84b89d3306f48c591569d0302340554e778aae014c1df42738b2a0a9c1394e718ab24c4a735c77b0231399e8f292389cc71c443848e5f8c7a1be272ac6672661392e01d80351ea9391e13d81ad06b1390e92883b29c4345b43ce4dfd8e6e13ea6f9c2ad22ad) (ReplayFast.packedGroup 6 0x32c43a887d0f1e211c25785ff084d1dce0c4853910ba15bc708800300720ecc3fd87a5000e39a2338c82110e9062621b86710312010442e853907661fcc3a381472332102479741898a7213c42b7846d27f6113c7348043235e4f749e686691bd6062425046718ce210dc29c87730a7213c42b7846d0012113c73f8043235e4f743d186690eb612840b1818927ca37da3b9c04101e60ecc3fd877b0f4a046c412840b235e1dca412d1af1cfd1dce73a81c11cb119c621b8539028e15bc338846d00820ecc6e087f28ce314e4949844f0ce200dc1eb8dd28ce314e40a383b30ff61fcc3ae87470af619a490983d702c64f946e945118a2210922cec1d709c515d601993d6886f10dc07a45078ade0f7207ac4f101e910de41b8507006a14ec8d784370aea0e8c41b85070f461fe444386d0866f00d429d9199055a21643d28336886f20dc283803509e213bc2b783a9239e16743388bd9086e129c220846d271205c46b9467189e213bc1d491cf0b3a28ac41b850727861e8442d8035104a37943ce87470f361efc2fd853b0ee6051c27286210c464e24338866b267e18043e688490bd615e2515c8370a0e13c427783a9239e16749e187a110b617ec29d856f08da4fec31086731ae51b4627886d090bb110421b482581e603c441285750c2a1672428d1890b7120de1e68794904b13c427780eb01e610fc2ba480d81e62f22405c7bf044a1e64180859122e11e56730853b25263b7a3c1d2bb235d1676278859c8ee713c46e183c71b791d863aa87728b7300fc08c459d9d5a0f1c743457589e23a441e38f0a8a1b0c44236450789e2379c1e38dd4828f051c28380430ec1141e27f91af0f461fe43b084ff076513ce021924c899f45a43a9414789e2051a255c095051912a629d9292894f112421c446d800637ec23684091c7d0fde277809707ed11b67118e791c6614ec02183b30ff61e946f944459e4a129479740098006102470c8e0c8007000c1fd80088743070c057439d888a10da004c0091c460e8400480030b5639e472483f91cea39741ce8e85007a1654153808b0a6a13bc61283b30fe21fec40b8769062202bc72684c9099634146c284491cd10ebe96e91f8873b0e7441b919d075d0e860048e7e81c717e4310400f898e32d2004c00307f6000c2d58e79000e1e7c42f87a30ff20aac01d853b07663bfc74e8595234d000e73c800f01c6000c29d803b080a001c3d187f900120ecc77f40099cf2087c29d803b0556001c3ce87470bde00243c185788013164c0468149094e11442544007807614ec15591568007003c07183a1080a39e401e81491dfe3ba429a803d0012000c00384f11dca1d842c985ef0566469c42e87fd0f320fb42fc841f1e0a11446bf43a1801e0e842028e7e8743038c0078e79074211b42288f291e0a17bc159922c88db17bc2d780a105660b2465343a1801e038c25582b31cca39e429a814908da164c1d08e790a6a0ecc77487610bf217bc8d3885d14061e62236c593011a13bc3fd87f50ed211b2255ce79001e038c22684cf056612aa267c5350a0e14342c98ee51e3a17bc1d786730aea1fca255c00f01c639e429a814909563c6477283a30bde16e41d744ab8e321864386800f01c6113434a8e7902920e8425585351dd21d8477685f90ce6469c2f7885d14561e62255c5ef245912a61d0879b0f461fe41d98ee91e0a1d842fc8798894f13bc3d1879f0ece11b642f80af0b7a0fae0d986c509c50f862ac805104790cde29d915683b30e043268846837716941474149888e10e20a3c5590aae03d672283c71cc1038e0078e371c6600f473c853907661fd442f84051c7e164c745400f814239e427881ef03ea1394253800f1c7a38dc6dc81d91c820e8404685371c6600f41d987f10ff61fcc8b487fd0eba1da43a3833708fe0fac1f083ed0a1e165c2cc80f51c6a0f1c1e88e251b9a0144071874123f201d411f81470cd619d4338859d02f903d67208e3d1c6614dc01e83b30fe21ff404680a103de07d40ec847f07c20fb42cc85970a1e142c1f483eb0e860e84208814901ea0f0402983d71b9903d629b803d07661fc41db80f50e81052671e80a103de07d40ec841d08b238ba07ac1490a6e00f41d987f7106a216c6dc84f109ca13bc71c83a9239e389c07a81bb0c9618820ddc46f104e208c3c78849037613cc26743e187d614dc01e83b30fee216c3f88743074236e427884e509de12942558e390752473c71382250bf64ddc33586710f32165c1f0884b104a12a4236846f00aa0efa254c4f11ae2131c5eb43eb89e215642ab8e25078e38d219bce411c7a39e4386871909de38ec34a845b0ce636246c784c717c108ce11986750ce63b12119cbe51e7d003e25484a71cf20cdc9fd800f073a14e401e823307d63c6479485f907661fc43c18799043e39923c1c4f10ab2155c74783c71e110fae01e8e790a720e749fd84f109ca02344068dc71e6a202c44387830fe21fec3f9874322d21ff43ae87690e8e0fb41f580e309561e5478583c71d2215640288e71047a4d7c2bd85790c9a175c0a1867109591e562ab8053081e1e541e0480d807a375c403c8070765202e9fd83d71bd51e562bd80750cd619c49e2934a8f0714e402780dd2751038e01e81bb01c602a22cec7831099108e21083b70e8108ce25484a7066e)) (q (ReplayFast.packedGroup 6 0x1c2c1cb8e5f19313a3e9ff84fc9cbf162c74b4c999e521c2c1cb871320920e3c7478e5f19313a3e824838f0e160e5c28a85330a261b74843840720ce3e7c5fc82611d1e31a416c903504e2478c3da4f299e524162796c24124f93ca62c5870b072e3a5a792c7671d013c866008af509062ffa78cc64d0d093c2e63086d7080e415a784c2f118713a5e53182f717f13a2e7ab84fc9cff06941ae4e3d808a1c7c38e831d062a0404016805b22991b4e71f86d30a964232369ce3f0da6162c84646d38e261c2c37c905b0da638f474b92471d1538f63858e3d1cfd1b4e389870b0df238fc8488c0320b617446038c0114c61b4c36d92611c9720fc43185f29c7f1454385856f072e3c242f78e3f05620a6c749902f012a0a3416c8261246230e271fc5ef0e160e5c2b78c951e163c6481e8c0304d2098402e85130e261c2c31e8e4b198238fc12d837305b24c9c5d24e4b8a2a1c2c31e8e3f0606392a78cc56f1806098431b8cbf067631fc1208f17951a3c461758c6e9e1717bc3858397192a15bc38987170df21a5c6608cbf1e160e3c36c904c9e17417433a903c9e131c2c1cb856f0a2a3c2482d8e9320960a5c1c79037012a0a3416c82611e1630e2786c2f31e170bd45354f098e160e5c2b7871720b6412c1c78bf904d20f5c34e90830cfa325a76bc2d90bc93ad601b805107c2133c0394eaf828a4962753c4990d293a663df83009d2f31841b88c389d2b47541d94e939d260ac41578fa09d273e4c159905a9d1f0b2c2f24e8b98c20dd45c94e7f85ea29e41ba8a509cef48c45fc4e7190ea1a0a71fccc1191238fc1b3924719291ebe02887f10ff61fcc8b4875d0e8e1eba733c6d91981392e389835b06ba0b6404d828c9c93294c53f836d15213906389870b1cbd38fe5d2934f198138f691892471c7730e453582f517f138e629c92de9b9715046e54e378076399a71ac48527d538be9b692ec9a6b47d469a41c5841e07123dbc2a70f6d321629b8c849c4f00ec74c4e25898a4cba70cc03f2711380629c93dc9bf74cf499b4df784124d325f5c55f17d524061048900886f131c21b4141890205026f9c03f235d37b629c92569bd715648c54de9807a0eca6f2c49d26e9375e1c193b89bab131c9a14dcd89b649ba349c72f0d2509c6153827097cb056c5f24dc78086392a6e2c36d26a9370e26c93249b8308249554871844621c2417c737105d36fe15e931c9b7b112490d45958a7221ca138c08b0b2a09c26ddc543076536e633393088ac3157c2b087209b37132c8f84c4389aa310a6c4c64d064d35e613a92509ae7025404882e09a4713ec985841a988710a4612c1a7097910ce35c81a70866136425e4beb8b3e1524298415d8e3e1c5c278815d08f6018e03181fe97cb091c19a4bdb8ab208f25ecc20d02f9240626384f891ff23fc480853082cb12040b24bd78196175420d4bc98c16190a5aac095051d2b2e39e924494571adc181835d03e20cba443c49910bb18e434d4437833610da288c2090391141e1099352886f08240e5433785e60bdc545421f86760ce45bb41658e5e4caa0a0c72f041e05049a5400782ca10dc1cf81470ade0cdc29c8007000611b400484a70a0e14447098e6f1e7a3cac759821f0086180c8ed85910b260fdc78e45118a0e15bc003846d094e000c19b8539086e14447028e111c02180c07c845f0086464a288c5070ade001c23684a7086e002419b8539028e0ff4949839f1c9a39a473f8e65044a117c30180f90b261442381c8170849143622f937c8a0f15bc28680078a0e001c19b853902ca1c0c9248eb28e07001c19b81650a722de49298f2a8bff12cc381874c8a0f001c19b84370a7201041d987f10e86051c28383c100160ec2283c507073a0cdc21b853900820ecc3f98747028e117c2bc85ef080a3cba283c0070a0e0cdc29c85ff010e21749f0882490bb0cdc02081650a720ecc3f98747021e11540a384f123f220de6218481188d17fe003833702ca10dc29c804107661fcc3a3810f09e217fc412845516b22d6c2409380904b13c427787738c1210fa2ffc007066e14e49f04007866e14e402083b30fe61d1c00381470af1001e0b285ff066e14e402083b30ff61e942f78f3d1cde10240038e128bff0cdc21b853900820ecc3f987470bfe12149c045ff866e10dc29c804107661fdc41484f10bfe12246cf870d09e207bc1cc8acb05ee355a2ffc53900820ecc3f98747090e4e02283c165086e0ed42834337866e059427884ef0bfe3ba4304843f1cba03ac29d803f27061dcc77645ff866e39740b28eed0bfe1dce0b98ebc8bff00fc29d80f327050cde0b28eed086e13c4277856f000611b40048e0d094e3bfc774845f066e114477983fd1dca12942f78d9a866f3bfc27885ef1afd05962b78165066e3bfc00481651cba14ec42e8ee901e600fc2ff8e0d1d323b322ffc165066e102477f433782ca0cdc72e44af87ae378a19bc14707ae0cdc6f14189a54e2f720b2c165031217fc1eb84ae8bff14e42b780370bfe000c9ec8e008bff00dc21b853927fa4f5a257c5390ade37246e9800300724a420b6c7fb0f4a001a0b2c4a90312380421b81470a7215bc001803907661fcc3a3857b0af21cb43fd875d0fe2205c3a1877301e611fc30c84e51b760f5c6e980531cee4f941e093a90baa05940b684692656) (ReplayFast.packedGroup 6 0x21c52050afa45a0bd4179810b21522a9219bcfe501d215242a6870b0e2e42c419b8697010e45c464c806d215e399a858c08722e201b43858717192642c434b8e66a1633264857c10b26ee42a61208260a147050c92c4fe59fca39da84ec30324051d560a18d888e8b01cc3aa8744a13712fc25c81ab24013f960748fdd8a9209a27edc3710b8e2b6a7ebcaa905e2343a7dec73724d220ba7d4cd65169a35847d3c72f1e213d7e32584709e23083c6e54e218e6613f2701c14302f937ee39984f49b974cfc24392b4991748b464c8a8d18ef3c4464a40e98a3603a2590cc7705d20bcc5904c77969a0b945944ad39e16376a55ac64d067a1a12541c7331c9613f2401c48719511ec627e883d10721f34407841b1006327a3c1c6410a9d1b4e36e86d921c909c6363884683f31d6c03940e9a6621b4c07487b1055a0aac0fc858b1bf609a429983cd1fba09c43c18dda8f634cc436980e903f24e340438b1900da162c28a85130e161c5c2f283d704c21a741208cbf18fe042c65c47a79c06376a138c04300763f5a11ac15f066907e699e858b0a2a14cc28985e505961e9c0fc85ef15060b6455a82350f361e8c3d887f904e242ba55ad36f1fa92a0e2998a83046a1e6c8b483cd26de426c799911e950714cc7d383cd1fb62ad47108f3283f31e9c2c5870b03f249142998717073207a4541803b22ae1e8c3fc83cd07ae11ec34e83b3227e43548de913495071c2c38b8fe51f7a0f341eb847b0d3a46f47f047a78a2a144c3d385e490074cfc63b41f98a662a0c40182ad1f660aac91682e905b23ea42c58dfb079a3f747eb929d008607e2401ca8310060f3464c858b15a614cc01d91570f461fe41658c8b22ae1e8c3fc879b22d2372c7af936f227d3d7e94e83b32139372e1d991209917021c299918b07664352569c8030a664dbc7eb4ab5a2ae08d40218fd495072a0c7d9922d05b2473a541cc990f4f0b2c2c5826305b214cc9b78dc722ae1e6c3d187b10ff21e9c2f790af04e23f523d3d0b11fae3dfc072934e8ed7322c17b8a8281d34cbc28c876b266201fc7af80870f4e03a436982ad05521c4c20383fd097e2ad46e582f115aa2b4c56d82151c49372e55c8d61169a357c6b3820b1c492ad6389870b0df91dae074922d0da60ab414a876b26611e9e07486d326621e9c28c807f1ebe0bd4179808714820ab4154858b0e26153c20383fd156e12fc1078ab51c4a18f455e47a7a45a0a54156876b8552162c13182d9215103a699880a10da617449c6806d0f4e32545468211193a032c85180e90ed6203c20c85931b95428e0438b190b160f5c2a7853326de32e49ba91348f4f1e9c401c5ef07ae0f3464c82cb010e45c42c5853326de447c89990a32136157402b823d0f5a200c8db84832705428e8c590d28f4f3264165808722e2162c29987a721464dbc1e683d7227e427489091350ab2015c5ed87ad22d2200c4279401236d428e64c82d92316428a3d3cc990596021c8b8858b0a661c5c135938f05ba07dc9b7913f213a0f341eb83fd08f644d48948cad22ae19a43d3538f99320b2c043918b0a66435402183fd2252455a8c5cc9904824ddc8b8833d2316399a9c6d3310b1609a2857c797215d44a63cd87a30f621fe4438879722513d7e02280931ebe4c523b6c76d01d13cce2ae8f32a71304ac9775383866e324a9bbcc7505ee29f2656ccad234d4dd62438cbf0c6a329a9b0c20726ab0dcc43c534f80764ed49e8534da6c201ca9a1c03f22ad4cf615482ad05563f2299bc7cd1b114cc673b932f8e160e5a992d3af1ee54c7652882f5170146667869199180539de7848e76a61336c45bd8da589063692976cd931aa20cec68b52df85e60bd455852dd85e60bd455d52bb98720cec61152b78f964d42931c73124c54aae67e82e715b14a9e53b82f518bd48b691682f305ea0ba454b524d960a30e419c8c229f4349347d05263841a498a94ec05717b548c656c82f11ac93c3691882f505d22992784cf0d1e114a4626b86f6a4e301a412b526fa39a01e292ed083053640c292bd0810bde420a7d0d03705323e82380c55907c21c042bc524d85660a6c7c7437b87260dec3424d4985e235846a48d650426032c397841b261613f2918ca7505ce304a916d39915720b9454f4f099e1229d290dc4d10852114a8ffc75300e5478e2438cb8a3b719340a191aca3ab1cbc107848709f9034e00980d2a39f162c1314b15962e120458a51bd8cfa469a656c487090a32b28d3cb1b1976120c658519d8f5a200c8db519994c60bbc5f95193806e4efa794c2151e512c3619d8b0ca3171c2c38b86370b121a5a7b2c0331ec93cfe1068f3ea3130cf45fa5171961e0bdc51c5035a60a2a3a7a3c48d195d3cfe2438f289e732fd4602833d15e93cd654282f719193cbe91d91bd105d3ca639b92b7105d3c2e8ff80729d2f014c9d44e67992e38fe17b8a8e98e30bbc6384e3d8046030264ccc9905de0bb45404c9998d20bdc53d46d38a321454389870b1c7e1b4c64c82b105363a4c82c902f0a96025437c828d05b20b6c7338e3d05623a4c2a5905d0e261c2c37c8f0a9c7b38f412f4e67872e0bcc17a85b5157932663858e3f0da60e5c3898c99192a3a5c1c790490a961be4733904c9d2f1c2c1cb8c9520b240f42a58c030b1232fc19f8b19194e397e099831c9933)))) (q (q (q (ReplayFast.packedGroup 6 0x3a663b834b0e1603a452582f1072e2d32074d2970e5e31dc074834b0e261c2c1078487265e3f5c19e833702862ae4562862f0c2e1fa441e92692476320456d4c7786961c2c63b839725b931de1a582f505e61c2c63b8397148131de94b834b05ea0bcc9978f09154a1ea619e8c768c2f19343e687a9064e185c56643378e5e0b2c2e882f104262d347d49233090e20f419b8d4891f323e419e89a681d30d2c074870b271e4e0c8fa5393918a0cf4455538386964cbc9c1538f8452089c16e81eb07324e3c46e82f113b94e3e17982f511954e0e9c189df05e2237a9c1c2f305ea23329bbc95305e6250a3a4c70b0452089c3a482dca67b22d499bc2f512a54c3e114822704564c3a98ed31d172540d681a8c5ea663021c8f5532b8266064298dc22704bd4c3610984fca5e70bac4ad5185828619348c252db83d211e27abc3330662056c12b4cb1835a0a323b7d3370edd31de10792331eae4b6a1a5ccb1151a0d2c9978cb118ed0cde3d483368c2f0bf430b52e79eae48ca96dc4870e5e4b6a95bc42b08f1200e4018ca4a53b18e434c51eb82664b9a6c4c7130e164c6a3e3c487041e139c326814307021cb426584f9107a20e43bf87cd26e2211c0be8d89267e1a8c088803306020144039875b0f8d42c60d2902386060d72810c4dd03bd3cd6113822b06613a9e0af848d244e179274cd3710d520db444186e29ccf37141b6819925e532c61a5870b072e42c2648cc6705de29fa640c4c30df50d2e1a580e912e625dc8fa93310e161c5c6408c91163249147968c9518fe32746578e67197e32e454682111961399e38587170c4e127434c4cb18e6e0cec24084fd0f5220f264ec49123d5324665c897312ee47d438587171922189c2c68ea699232a34105897312ee47d438b8cbf0e5e121c919883d192232bc2378c7f067a1ea2648cc9d151a032c2e8820b197e48cc41c880f08360ed44b9897723ea1c5c9c64c8f86160d72640c34b194d31ee20a853090eb408c2f790208f6310bc61247a990ee4e6430c932a8ed7090c035446f848211ba30bc7130e2e10ac317861686970d2c99793828c034adc43a44b1809204ea22ec7a906010d2e99880e906961174258870b0e2e1802258c5e10bc612c49e846018b1a4cf2258c58d0c0111761a5932f0f621172237c3070661117699885e10bc603a438b8e670ed645c422e8f2d26ee11bc2408c8f05ee2a1a237c64d0e6611bc17b821506762a1c710883d10ee4e6430c868288df0e0439984e70e2617445408c8f0426032c986814d1c420f7c41e88391046211c3a6846f032e12c420e84c119211ec61a5932f0bc2178c074871722e2117424a91eb1e691d4e20286fa86974cbc3a9834a8c031c2c38b86008ea74cc42f085e301d21c2c38b858d08ba1806314869688bb4e3c17b896112c614c220ac3a9074a11d21a5c16308ba32b494b8c7b265e17dc107873309ce17842f180e90ba238849ac883d10721f3420a8c97196232049e6837d05ee3ca432992fd0bea1ec442380f106963a643a9441582c61174656929718f64cbc16585d1041e388441e88770f9a208c41c87330bee4d642739377082a0e04788864d1e3236240a0932b08e2211c2b9929d01e217e43d5885b0f8a1804311445da52e4cbc16585d108ba10522fbd3f3272510567339377067a083c39984e71cce1dac9bb864d0216121c1c081431c423c449ac883d1072088419b8051006621dc407884717ae10540398f190d0617dc2cc88bb0ea615cc2b88798a52f4cc412080e90e2e4b8c198822905b60c1c18191f5004e4a5a9ebc22b0752185429852f789321a723d8ccad041e31ec92c9359006601cc027805300a21ec2432d2f70482219296dcf1102164b6c78c480390062c4a9e8c8eb11da14c29e6c97912f614c24b7c96d12de14c29e5c30706654f1619d8f18a733194c0a687130e2e208c3e69398a7730c1c9435375891a4dd29dad16708f54e6623792fd083a0bf430b51eb885647aa9c7c8bd117214c29c6c48d085611d29bac42b231d4d3e31f86faa67b127c34e52d7810e09a295ac20914b5497626b84bea15f11ec8578474a4b7496c92e52a7841e050c27b52838d4e066c371928303911f663ec8790a53708dc130526986e20cfc43c5263a5ae4daa79fc33f1e7d496e14a82ad21713ece03692589f433ecc7d05185a30a1a0a919c4870e5e13f227bd25b09ed480610187250996121c373d2d70dcd32ee0a6846e98fb32ec19e8c7ca39f1c2c38b869681d34cbc07451bda536042a8ced23309f5307e0a18145183d462e107820b14e540d695390349fcb471c27c4c538906314a7edc2e905ea2a82637cc6f05ea0bbc6364c6f953a0ba45454337a33a3cca074ce77066e3f94637808701d2292c1788b4c81d303a42a4854d0e161c5c34b8c6f1fca48b419b80e90a9248c48de918b05e248b403685491fb6050c8548aa89fb70bc456a84871fb6498a8dec33718de3f9403680e90a9248b49188d61021642a4687518ba15234ae19f83391a5544a615482af1f3531be19b8fe501d215242a68c95151a0bac6378087163201b465c870b0e2e44a434b8cbea253042c8548c7ea23f132c1b98f2e866f0cdc73b50e5841e2a0a858d22d193142be0ac843c866f3f9407485490a9a1c2c38b8337215e1a5c96e50af85ea0bcc55b806d215e) (ReplayFast.packedGroup 6 0x20f441c884510ee211c9b887ed0d0634dc365882e99c703a40bc8069057e08a4164870b248e1d5c67e89890e261ec48588beb25cd2b36385924705ee2b54105923310720bbc17b84870e5e139c38592470e26174416485af0b3e2a0c2b78d59066e42c466993710c962b3475393e899bf1c4c38584e11d1d29660bc806914b12a9609b81de94b31c2c9238a58953f09242e5853094b329641678ac494b34874167c137204105e63858397154a01a40748989153e1d5c52c8aa519fa01a40748d6719be4edc0bc917d1a6e33f4105872519c60b3c3ee8841153a21e6392848722e905e66b3820b13121c5c19f82eb177633641b98ceb10f21f943eb8dc5259a0bf4087817899bf0bdc56a917d01d201a467e872d0416359c17b82ef19a60db46724179a32e0ccc559813d09d605e252cc989154a01a40748a59153f1c5c16482bf1e6a359c2cf85c90522005401193f327d62faa52cc757154a2a8c9dd8cfd19be359c52c940f1572297c54f8aaf067e21e498f82cea81f03a46b38a59277633f466f8069281e33943008a5a859f0664354837f0ba21c5c6e292a105fa0b3c8cb8333156604f4a08c4eb0c9646b2966c7171e6a371495082fd04d60cc418c82c304921904317859f0a61339654e8ce50996498c27c85af10720b0c3eb92cca81f2a545564a5994b2296c1b68aaca43b48745584aa58e160e5c5528cfd153a1d5c973cd59066d2a96385856f072e33f454e875728021cbc2438337067a4b9c78c4337866e2a92a05c8db132a0bac4ed48598ef6216252cc36706e629629fdd3e926734ce46a853f384c2092429893eb860e477a9ddc20d0406296a9dbcad505d633fa99cc2eb19d54c1e5588ac5243b0bb454c51df86260c54317813a957b085427e42d584d60b52551caa3157901a6385839700d146f62cf91518b9214c2034c06901d21c5c8a8918f84d2098402e921c9ac3218436f4337866e0bdc6b04e8f8b9a1bf26acc72f237a3c42666c4070df9331e2e691de967b173426d91de8edb1db427d4a9b891a463a38fc72f0c961204747460185da29521bdc10d08790cde6638d0e80d31c2c1cb80e9066e021c12f898923d6162c2af856f0e2e2a746ac823719fa2624074871704b6502c034930715522acc240837b0b9a1c7a1bdccfd0c020dec59e8cdc8c031cbc54d860115612aa609592068c032aa419d860127890dee17b82eb0422333467f837b17754816095831c8d8f211c363867ea2fb2f4c5d7c2ef175d359e389871715b70c0c99c835c95ab359c1778ce686f70dcc326833b06f50cde07487171312356419b875719fa03a456a833f067a331c6954ad58eae2a74243829307aa2aee82293af219d0cde67e898901d21c5c6ac8a9d0b16157c56a87571576121c4c4855f0ade1c4c2e8871f066e4fec56d51519312356679a80b7017a4ffa552caa5155335645544aab95564edc55dc33f067a2a92555cabb149a0ce45554cc785de331a679c7291a45337e398872d15711c7e38f87130e3a1c2c38b82c10df208a42d3917c866f1d5c66f8cf31572296c5528337157935861758ccc9ab30bb45494cf395460bb488f8a5e95b733cc1604aa395460bb456d4cf384524f4c3d8853099bf2a5c54f8a5515262a8ca07864d06e60dea56ac59f0bc92ace5668a9b95662a6a54ecad515392b3656682ef05d6356256acd6105ee4fca566ccdf05ee33ca54eca9d15a92ace55982ed159935866b082eb19ed33f69dd91511aca0bac67e5151a2a248129ddd3eb15b12d369dd80748eaf2d343ab8a4105da28ea9f9c2ef19c12d365a68a4b05d62ca2672d3f305ee0bbc670848719c94fce9f58487153b2a741768ab6a7d7454455d4cf5890633d2678c487090a33c28bcc16322f12cf61778d5095c72b9419d8ae2965f2cf419d8b2ea7b323e419d88f293c7278c19c89b6a4c7132c9314e478606391a9ccc09b27f94c2639883929b63040c09d4d9fa612367c6d88b749b3f121c2428d9e9b4b4f646d2939927d636c62408b669b4b4f646d88da527e54f669ec939927d612045a482ed16494e66243848527314f666d893f309064f621bdc73106f5503e176820d040e2b829cbcb3706762d32695cd2b272d3a5e29f8e96a817019490e5401842a08241078ae4a7ff2f949a253fd8b4e0a429f9d3f316f54fee2d382c0a7e72d3c1768b2aa7d72dd45a582ed164d4ed620a93b4a7c32d2c1018bd0a7bb08a416153d999ea0bb46ad5399a73233c290ec71f0e261c74385921c9b6336c46b182ed19f14e666cf82ed1aad3c26049809103fd03a69cc80e906961c2c9228f08a79b169c1465399869603a49cc82f105e6021c8f58ac4a73303a41a5870b248a4e6404391eb25bd4e66074870b248a021c8f58d50a60f1254983521da416096a0d1c55f0ace099a0d0c217025648740ed808100f606840d1802d04560c4a9c7c481029a3ea29c1c48116b14cee1819203267307c4199532f84b6098294bc023027548c60f98360a37f121c6a74fe589a212e2074c0e9265e48b41a54fd78a724ea2640c1b119013ea6263819b20d539fe1d49357144135262658fe51bed03a66a4932f01d20d2c6b082f115a935261a582f505e64cbc0748ab6990313448df4c77a6764ce23e3c48116651ec61858e7e8c2f13543d843378f8e042a074c34b0e1631dc07483972461)) (q (ReplayFast.packedGroup 6 0x2c327a2c20d04222922779c633265939d61d5924b19091d963b281189c2f385c73a4ad381ca2b4a70bcef30a8e010c9478f450556385a7a2c409055a3d12373c7290dcd51662fc8426a8af132c10491e0a8ab07a41cc544b8cb611d2313c6350c4e14c2935c20924d506be0d7944aa8a7085c0c6545186220d728f2cd3b007e03c48f2544f83621b041ae452d8a3614b4321544d8a96190aa1ec3a70a9a50f2a25c1ab00594cb639c869887eb10a496a932d08ee1c4433181f122ce14c41fa84c09fcb0fc47f2528983624a22a24c4d709711ae635c86bd0a6100a600c802902754a5e00a9296a87b168c2984807807a201ca1e544789da13a42738d74906350fc41884cca88b007c09d54438cee1842a20c4ed09d6139c6b8543d89da13a4a1e44cd89d2139c36b84cca87f13b4274859307cd0eee27684eb077550f604683e890631ff4418543b820600b21dec05307790bfe30182fea87319f42bf54378b260fb29fbc54722ad01ce0188072a627156402887f127ee45a49895435892e01e27dece2125a611c23b7c2151f7903b607780ed01e21dba8a9d15304b550ce331847aa6f750cc16f46118a8a4dea306c6110c1a1c82a19c0d7051d50c62b28258a2a3181c30287209d8b08141ba80a703953b0e1b985108cb33b1476181fe8caf196432b85308b87170c8a8542f8b1a09a2a16c73d248d50ae32584850d0950a632e8f2c90b3216408d4f5f828a12147af54258b025092a13c733261950962c391c280f3196c23d407780f2000403b4c13a84a304c53a82eb18714c1e9fd9306a84b509417b82ed14c9509660682ef14d5508e9b6802d247e01741715421987629dc17b8c5e8ed701ec3b5541f874e10323b9c45b0ee61152a0ec5cf0819506e0a9818a811f153404785cea5bf175c4234d65a5be3594a0cc2f705e2329a96fd2df15612b6656c82f1197d4b7e56282f31509359664692df1aa1325e64b92dd1ac9505e18e83130c160c3aa0ac5130a3a173aa09c5a10b9d503e31f93f389b61bfa9f5c0bf03bd4f860879236823b001c73c4117823a001408b4ad380a617bc29a8ad2970f0d9c5c353d9971230f41b68c28a79731742648b90a5cf14e46f4520f84f6483a76bc5a71dad4ade2a392e6979b16bc5e6465f8cbe4ada9dcc73b072d4e3633093ca88df19842374755867a1d5296ac65f27194a2e2ef928aa4e300dc6dd51f38cc24ee230bc6b90c2d1ec635d87b0846b199c11a51a78ad649c26e1c6bd1b8512b627484ac88d713b4235442389d24b521cfc39f08450de61128378827f050c09f4cad9a4e47ca58ad1a7195a2c526c0c72f09f12b8e6c08d8e854f0a9c57142bb962632942418ca0854f0a9c15d82a5056e3e3a153c2a71f260a847d542a785720a9a64ecc9d23e94de6877929520a942e662d8c4f090a2c0a7f0cd4f179e131c6a64625a6f21892419c8330fe9355e85c8fe098a7300457a84871809307619d8c1c960f355c6b14b0198a62c1c2408b0098a7121c62953bb86063dda725c7331c9613ea76bc5671dad4ede5fc8c0506762fd29cccbf915ea0cfc602521d97ea300457a810b18090a9e15382bb205d42e690e9031054e3e6a7f0d0b91fc20a7c84144f7841e13da9c1cc3718420cec62d534d93c63252853cfc520aa0a7c8535339a36608b298fc31d1f160c528a5c53b22954b9e29f8539211944fe29d85410a8e44fa966c03723414a062218db09c831724720526f8bf2188a919c1b1240548761509280a37f150429a9080a37b3fc40b79044a31f00d49a6517da02a05bc8675175829e064a8afc873006e49ba858c04123410dee30a837a9f4315048d74bcd8a7e065258dc63d0a9d2c3e7d0834a95db2bb45e645f78bee2c3a586c5f7161a2c6a5e3c33d230923e647c8bc69acf354c8df8b46979b50049f04ae3a2be3f224f1cd67174a0d8c5e648f9867e2b8a10fc21f13c60cfc59a455f91f2157a288c19b098e14427ebc0531fad408631f84529aaf355c2428b4a91f34f6419f88f89f17040409d4ea78c661a5a6c0cd8109062d7a6b3c36f06ca3222697cf8b27062d6a5b9cf3516e52db679a815f046a4f2c5b64cb19eee32c49014d27874a0f72576d401041a081c5764d0984ea4c9a64ec27506163dda5e3cbc706722bc25f5c27505812dfe2f18b7f0c5a46f25bfc7130e161be4720862d23e92d163f6882e93c7087c69345e5968a0ce4684455f93c6242a0bccb7f067234ba034c70b02f249142af87171e6a262403493b917d64b5a2afc0690b3e463c2af85e498f732742488c7a9abf1cbc2408e8b02c9356626986f699ff021c12f4ce5a5421f744208dc095ab17746e040e995aa0bac17b8cfe80d301a407482c30b4e05e42f280870345338e23e89d4959b08a415f4a9f80ae08fa52cd2eb107105e6074817919be1c2c0748179248e29640348cfd0eae2a7456693b7090e082c38985d105920afc2d78ce327324f1c54f833f1a6e339426184c5097e357a672c6a90e5e139c27c883910764dc4430866d0dbd2a7e074817900d20b242cf82bf0e16491c54e8cfd0eae29645668ce3278e4e6411493b7090e082c4c4871719ca0cdc6ac915d066a4f2c54f4d598e1603a40bc924700d233f43ab8a59153a2b3426e933899cb1cbc38985d119ca13e426184c503be12fc09b8d8699cb19341c0872f09ce) (ReplayFast.packedGroup 6 0x210496392af13760dfc357884b0e9a3c94234813d19c510de4ed891b134e084c4ef82f512c627942658dc110761e1c21b80a123b22fac4dd443793a2277c06589db123627946e08839101e49dc41d88610f0e20ac2ea84cb042633cc4d38733074e10344a191f113ae138c0cd86a71c4a144421b84b323da17bc08780e50c3248ac1eb83d5091a37bc23589d4a3e313444e949a78426277c17a8963074e0ea42d785cd080a10244f284cb128647c471286a128f9250e4ef82f512c60db44dd835384ea0afa192c21313be0bd44b1894313a2032c1d380bf064a130c8e5840d13ae173426289e4864b02fc39989d10baa13ec41c82c90fae02fc4e884ed0b9a10144f291cb13ae1a9c8ac928505c60b844dd824104d60dfc0cf937106a6269c192874ca91b0e941d48155092a11daa45c36d26d551261d383a90d6a5122a3ec4b913ad4bce0f881e903b5472e0d39300a2ab455445e82e51181455617892f292cf2484500896703be45540d389fb09d206944df837f032e2344109948928fa274c92f8a0b098a04ac47e8a07290e472c930547f8baa279aa3ed15511a2259ca0f81a713f606944df947f28fa1734505547f842a0d9ca3f496791a202fc50382f512cd522606589e6a2ab45545005485a4061adc18886faa2ab4554a42925f13a55216a4280bf12ce0bc44685323890e120c9918a090cb627daa43c3a50752050c0a2947aa64711fc241841513ed45568aa8a09285a52028aad30113f6282c262948911fa083c2438d8110762184a4280bf22aa26fc98089fb1416259c1b59323140d455698089fb14161314a4488fd041e521c4e9942d1412121c6c0883d0f9a522c8aa9246a9170bf418187551355521e5059489290e23f2a44c2170256076aa43d30113f61314a429487017e259c1b8876ea90f5214293833f067228244d589470cba0c0c1988359048202fc255548583ba0864a40c9d329022342606c3031819520e175898ca9030bdc503547f874e10342d78e24a8fb0bc44b3547b935639544fb46718c960cfc9a586710d0551e610c81da8fa3083c43c87d10ea944a68949054a653085c994547794e60bdc61b46f389b61162376c6f30dda1c82a3ac54d28d9183631b869a887b183421e527b8b4231624a7c4cb041249ea458c8b1129d168653982ef1821167e2cf85a10e4151ce2438143067a05faa38d11f14a12bde57b82ef146d22c649f82f7116151be2e585c50a6151b68fa85310b4a0b82a35c7390d392bfe57f84871895153e31b854e94bf297c1758bbaa8d307ac38582e0a8cf09e4160513f855a3a4a57eca3715fa0bdc58250678e2e1c2c34e4535a27e4adc834853520cd4b763848396a3c7420433a90849c7f1cf47544c97a3c62c6256ccc9715b24b7471f50b985ee30ca580cb012171305660a82ef14ed51960ac84788517169414552498a8649229c7c525271d4dd61d283c326ea14c2a31cbc9062551862fd8300a8bf4124339904ca5b71c2496d545d94d60cec533545b8a9a2f22a1dc2c9012a0b025a3c341168d0a2e0dd828b01320b8a9f7c19b1e494f1e10484c709f54eb62d282bd16a94e6e1c0864d10954e461548e92875f0ebc2ca538f84f2225a996c17727c94b4602893ac95a700c456952c984b2095403082e081f703ec3c852c58bf21842947c24105c5492e24f82cca3b306641b681ca9e4b082426391d925a212ca78bc33925913c0653c82f718793bee36e9180874302341d04e41856a4eba685c33f1a1537de27892c4993b02fc1644651a57e0c3a327ce41193910c63eb84cb0d520664950836d26e24dac29e8df70c9e19443db41ab835610c425d4eb78a8a3ada77acd2b16f537a62a38de89ddf011ca1d4eeb8702050c3c74ee18c3a16cc36f4edb83e20d721a0c34116be323e39e83968683290c1a08b1305ea2d725adc72f271d2b9e35d8c8e8683290c8fd8ae716b61cbc9dc8b6109962d74930883b10c23b6c59f836d19ca4dac13583409db7290c95282ef16453b2e27086fe9d7718cc34d4ea98cba1a7217fc0f905fd3a8629d822e9d37160c2c485309cb71c441ae4e318a5a0c52685c33d1a152c361bd8dbd062917de58685f69c13151c29d90d29bbf147428a858e9a1f148428c858e9933148c28d858e981b1974199486b860a0cba1c3d2cb03ad0b3604381908567303416682c105650b3672d82cd1c1221ac0728ddf19320e2c1c393c71dc2303477d859305660a4c056923927361e6c2f791691dea3ccc76d4c9987160e1c9e38ee1181a3bec1668e090b260acc149886b05de4e6c72d4c69807206f4057486b859a38241c58387278e3b841598293181a3bec72d923900763c943d142cd8566396c7658293181a3bec2a0822f0f3e217c1c58387278e3b842c98eee8567303477d82cd05660a6c4358e08859b3aec166838b070a326478b42cd815a0e1c1c4838b070a31a463a82cd06420a2c1448ea90a4a3a82606cecb181a4e4474d8e311d7530361c3838b181a0b342d2829100460af470482930712505c72d803b045a1e8c3b3838707160b349e38ee1011a02ac72d8ecb1d760e3c01d80ad07120e1407282ef1bbe0f5c7758f011d520c846874f0186224fbc78085f5288530360568ecb046e0e2c1c28ebb071e303411dc25f07b2098211cc23b0f36002c8b482389db70f4c76d4b0d871a))) (q (q (ReplayFast.packedGroup 6 0x22d44a982ef1272271e17b8010934f157454f49a395f20eb24b4caf91e65252e120825e927726e472a8a1691db130c26584c513ad22361c083831301141e23084b2886300444c4402b886e269c4994011802200ac218850723f6243c49487a913b5141e8fd89d2886300ac00880df10ca47ec48740dfa3f6245a015c011005610c426189df0a0e23b406f92a5074a0ea444689f5139e26e451480cb06fe066472a8a1714621ccc0e2488d911a24ec4d88865129524ee1b686a9040a253c6e082c599ca16bc41d826b0f0e0b1405091d8911b4a944d188651275037e4768507254a10c410284c3074e0ea41c0814312d2037c4de89c709da032c6e088390e9a065c0cd89c30982123e383839681bf050c1c08205098606641b6888d13da1ca4247906b01be3522247c487090627cc4f3848f13d122361b6819902860e0410284ed01963bac3a681e5111a1e143ee91d92542028413582c50b5e4dac3938729144925a610289f5139e28a427680cb03323bac4229261146125962c68d2691db10c447680cb26ce23ea476c95f0a0e4a942188205098623b49b3890d11e623d4354836d03320e5c48289090e12296493048ed92be4a94476819926ce23d24afc4e709da27b2476c8ed108a4d9c4868dc1120923b61c082050f1e04f40a6852b0a32149c29083a507524d9c47f92dd08f9141e21882050a5614642938521074a0ea4283896512fa13b40658d0910ca25741c0896f1b8220e4422895f1dd61d34476813d029a49144b4870908f9257e1d383a9033606644b5928912bd342649b85078862130c17a80a7074e0ea451883750a0e287494489cb144a1aa44a7829b19c9141e102819b03961e1c41d85071449277e9dc801091930e941d48143028a26c4356ce55141d10c646d88df0862323c47046ab9096193432588c51caa234a218c6ab11920dfc39984c323f622bc10488cf09f620ec4308787108220e42ea84ed05960e6c45a8865118a10c432688e51096135c35788d68d571ccc26191fb115e082446784fb1082175427686ab116a21949cd88c48d570ea41d3928911ae0d1c26186a70d5a1aac472873b13be4274671c1e70731277e4628733041213ec41e88770f9a0e6c95488ab2726121c9538f11156a1d5408885590ae60de2015c0110056338c4ef88d099c7233c46f85d509da23843968ce31a1e21944628d0907021934423883911b647549b388aa99c7238446f88cf116a21944628ce311b6238439684ed118a0e042ea864d1a12211c41c91d511a2126c4554ce39a4e338c46d4d09874e0ea435084b911ae1a9c679d3b911c9338e0368087021622aa4ebc8af2396235a015c01123f600aa4ddc9bb144e1ccc51649bb8e5a1cbc512448f891e37ba3dac3a9044704dc22a402b8022009c00d87b50142030495289d7005626ec11193b912a9269e4d38a2893cb18fc37f49df893211a61d4863908a5088e21b82050446476449d42238f0e20ec6e0894a8057219410292a50142277c01589bd1346032c11193b9139d088e2738dc1108a4d9c4dd88f51386066c775402b844600ac26393b913762882015c199254a00ac2958865061e11a444a810f062511a6391839684470664149839b08d20db46e08ce524da088c2ee49df90ca081495280a113da271c4d884ed01960dfc0cc93b9145211a48ec87850e9a050c9b3890493af243c43289171252275c4edcc8f1261275e3d489d3a6ce23a24e8c9171caa248a3dac7b5121e4ee4a0f85af0f6a25544e892a51276254c1b686a91b36252a4e8c5190a4e173a453c39b1462229c4e592ad144926ee1d383a91199269e2638a2092c7120c474491b874e0ea475147b5874e10343da85190a4e246a3dac7b512c64a94149839b144a229c49689cb15aa28c24b1c5cd283d1ed643283a70f6a258c952840d12c617344fa8933139e26e427680cb040a06641bf9367121a28a47758733038a211450b942723aa11fc6f78a3292c71464293941f12374ee42e747b58a32149c1d386c5283a0e9c1d484690f6a233698084b903ce227e38383988f6b2194015852b254a0c3c393839726ce1c2c39e82bf06260c541ca826b021e186410081eb05c608dc3da8929123a246448b88e91262249427380cb0baa0dfc357819f23b51ed63b68ce5139a23d46e589a28edb28644e3836d250511a61d383a9072e1c1c25c8437886e13242658a18886f24a4262892487c724842658a00864b3f8c0728f828023233419285d10e161c4c21b84691236276c1d483a70972275c10289df05ea258c4e880cb0e66131c69189a701421db402980111d1e2792008c9df0e66131c10289d101961db40cd84fb10761e1c0e380331072203c93b83e305ea258c44f82cb07361a9c79291d9137603cc13a80110f461ed469d88712065269e1d389a7081911a61d483a7064a1c4c21b84b913ae277c46682f512c627442e88717019602fc6848cdf137627941bf86af033e1c9c4ed821309da0e941d49353098a33cc41c882b108e4574259846919c510de21b891b09ba274a21bc43713ca136c4e94437836623343628436a8fb055423b51f1892637be32d841493ab04dc22c494386060c52192c8cd13b60c9448d89df05ea258c4d3843705920e9c1d4840712863a8c4eb49438e66084c4e885d5019613b41d283a90336131c9e38d231072) (ReplayFast.packedGroup 6 0x218430c85048f231cdc1be8209033613a41d283a909061e4c3c8839f21f6118c3a692fa873f0e7c97d479386e628cc48686391cbd1e461d287c10822414494a90ea8847066c1cd83a5144e283c4528a290d4e1e4c1be820706e61f043c8878b0fc6108c0e481cb0966104401c80f320a243ac06787f11bd11e461b9872b0a561464293852111161b942d782c9227e25ba283c4e903ca1e44425882d0a0d1e4e353819b09d20044218899515960e0c06a8905028a080c3c88793105a2044259845f25151f061d283a7075243e422f90fe864f11fc1d283a70752395420a84771bde0d0c32287090e2204f40f881e9098215742bb83270f9e1f2c3f287c11216287c4f987d31262080c0cd8dd7133a00449b08a3305ff136c17f47d388fe37bc1a1890b144e1f2626e93228f830e941d48e5508fe37bc1a184150e1211dc0f4855d0f82121c47e87c909ba23a23e4c47f0686121c47e83a5075211dc0fb83a7082a1c5c47d81f10e2213044818645027a15dc19387cb0fca1f3c104819b1bae136c2ff88f08f8311fc20a8645074a0ea472a8def06861c2423b81e90aba04f42bb83270f961f943e781f7074e1c5c0f887110982241450c89ed1402137449484db0406066c2ff8dd7132917fe008936126120dbc1b2897d250a273a2bbc47f074a0ea41a18def1caa23cc4db848713610bfe23f834305fd1426103819b03911416353872b0dc50e7e41584eb08be119c2ff4343874a0ea4a3e42ff91fa0a8e9918a00847f003411f82b5053a3ec211fc00d1f360a8c81842398a0a0d0c1d3912722620ea489584a5074a447411c80210a4234cc1cf881f08aa1d443e4823f05fe425c18f833b0022096a1a1c00d0526009c29383a707520d0c83c907b20fe03e430184a5084e207c40c87c910120c049d58347051e40c21a1c00d05520d0a172c0430a8e0b921a1c0430a8e0e9c1d491050686440211cc2390a12141682290cf0a8e010c282452fa08a4a5486745098a12415400691290562102c8414509801a0aa400682ad0556443c2058fc48a0b0e9c1d490cf21ba436c17290de868b0e9c1d484552036407480f84a5073d0d0e88582e59c8634ca11cc00d0526009c29383a90aee08e40088343051a1f4c3df82ff20f60a5485a42398aee14bc00685f3071a0bcc17282390a0a0d14284825d26ed0d162978577001a0b9411c85050be60e941d4907b20e20bfc3e087470faa4e041a2908102c6097490c4239874a0ea411c907b12ee41c211cc547008608e49d245058752409c84f854705fe14149d24577801a0c7c190880b00220bc42bb88b49017003414980270a4e456c1469027052a424a2bbc3210a5e00342f982f3071e15dc12e90948aef4154284c00d0526009c29383a90a8e0a549d2879b0f3a1efc3a38509228e42dc07c8603101514260068293004e149c1d283a9270215dc8a290b30a1203e4405c28f068e0c02297c00d052617cc0108027073614841d283a9223a44ac83180f90c06277c18f8321212e14bc12d825d002244cc14a82f30aae14ec85585771016213a4efd063075244ac1d2911d001a17cc17f87c122da1d1c3ea89a70686425c1c689db04ba44cc2ab853b05e615da4edd3770019275e32e833092ef25dc17f49d3a2d2269a4c4c011131925de3e0916d134d1f0e01c9242869303e41a483010f8647a24adc13308ad22860d283588c434994310455d8732157a11fc0570aba08fc190831121790e7e4fd891b23960f8c505400d92b60e7c7cd83a720f222f44e9800d000a01047f8840720fe26244bb881927ce202484193ab057a40c2006c95b073e3e6c45e89d31142101c83f8989074e41e41d687f10ffa205c4bb93ab001a40c4a1b82bd210525de1d4907b074e41e44c48d3328b240ec1889084914317cc4ad839f1f360ea483d83a720f2274c7f880f3075a1fec3fa877b10be046c0d98409080e0f6484192b720fe11542c983e30b790e7e4ad83a720f2274c01e808d073e3fc41d687fb0ed231a482a439f874e256c83c89d3007a0eb43fd8769073e41fc1d09054873f00f41d39079075a1fdc42d87f1011a0ea483d85f3073e42142a185f90c4241141ec91e2873f205c1d29071075241ec2288311114240ec682937d073e279a4add3af13a522f645e895b12ed274e2f983a5223a418c4e983d92266155c29d822f0f3a22f43a3857912b70bdc177801112b5274e86789d308620e3c87749d3874e0ea41cb93b90e0e0e548fd81e7098200ac8988407080a0b224ccc011051926261d383a920f2129483d493985564eba453c30306620cbc3888eda90c714fc439483f8baa27ca2f9c3a507ba24e42c6856f075226ec2f98a2511be28b49868213107a21dc41f93c5136a3954509871f067e24249958a06907f0e941ee88df0b1a26ec512930d107a21dc516856f002210c44cc82e726ce242455a89b5277247ec1cb892d0e121c1c56d88a68be724e41d283dd0b1a26ec2b789d3131217cc363c8db05de26522f9c4e70be60bbca138213133a262c41e88390baa21dc54186c70c8a192c20a898e8d8f19fc9dc89a10d8e1b6476a45f389ce233c47088c10baa0e0c4eb85f31bf6475447688ab255223922f9c83d107220fc43b88630be61b1c67949d78c8a192c20a88d293a7004417b88e111b60854710883d10ee4f144a588c49273)) (q (ReplayFast.packedGroup 6 0xe941d48e35230a0a965068e55135d08e68e587290c320154013852704720a4c1b58371002210c41469479034a270c47a86a7098a083c7fe84f9054a0a8e6b0883a8473472c9f5896b098a08e207dc055004e149c2258451001a3fc4149900d06e20a74008828d1ff503de07b844f01f5088e02a945723c2083c47440fb8e520e941d383a901f640248038e2d2016403c265843711d24c0425c820f032e07c438886a108fa248c235891c81f71ca430c805501f600ac80b82a311d2249410786a709f220ec43086df0562088a151d01706ea088a11cd01704474ebc7f940fb874e0ea494493010972079c383822306ce03ea111c91906e603ee1cc843081ef01541d383a9001a08e41a28311217e42ec265843706d64a2448c4055874a0e9c1d4847f00aa03dc72a841508ee37bc1a187090e2207a425c80fb0a0e114c111863f00560a8c2ae90c521a20e64823854708620dc49b742a381f611fc07b83431bde24342438a3284470ea423f805501f603dc1a182230a0d03ee23f83a901ee01541a189050546114c07d863f145103ee02a83a908fe03dc1a183a508ee10544828def144e0a8c22984550622043c30c83a70e2212e40f886c50e4a1ed4015892904060d743b640f788fe0f0423380fb01ee2802233c3c108ce015423f83a908d103de28083c100aa11fc1d4848101ee11a450440f78a020f0423f80fb01ed14061e0805508fe0ea44fb846982661152233c9f70a0228021e0c467141e015423f857708d20f02233c05508fe119c2cb84690ab5165e02a847f08ce14ac28c85270a4223fc2438469142915de4828485144d156e24084831215143e39b872b1451015620380548693180c1a44507a64623f2280c4811411119e1e089f688cb021c4b244638dbe0c9e35486a713850156193805485ff0df41c180111329015617f84eb00aa0bf451284810906281c516890909b61374268923d146224b450e89b503360e040a682091b82237c4f8920910710c9e19386c7064e271c46d44238baa27b2193c2ff00aa0bf42408483064e0dbe17b82ef002210c44788acb13390c9e241848109d622ac47088d1247a136c26e84d1118a239445788d70702194c35388cf0e6617541b742ff88fe0c9c6f7834305fe108c23188e909ba23f2231c487054613744944423944e242c3e4893085ff0e9423f84150e2e0e9c1d4847703ee07c438884c10aee0e0432283431bde0bfc21189bb08c6289c50f8a33145a20fc27386a706df0dbc425446384060e04243833d143227b45128a2909d2066c2ea86a723b6211c06a87e50bfe2652211c9051216240c47d895f121a1cbc353842288c317547254423a78e24249998838836f0bdc17781b6864f27dc1938a1500aa0bf429585190a4e1484507848711fe0e7e0998312864f015417e8639062901561938055073e248c26e89f687db137426d8932873f015407b839f08fe0fb449480fb090224c21f6c4dd01ed0e7e26e8963125103de1cf80f68783280424188fc873f120450040fb875218e44ad405580aa0fb42408a010846066c24289050986136c514872508c20f041cf803d075a1fec3bd81330d4e11fc91580fb0c321b8c44581190fc603cc259446189021214230890487db015419384c308fe14ac28c85270a42283c24388ff13ee136c2688a17141a0fb4230c37307df4d9c21843ed8e5e0ea44ad8a170d4e1864371888b06df21049e341b78022263a07dc3a50752401c22f900a80ab015407bca0914024c8c47e8acb2901015619384c308fe0e9c1d4805501ee283c50682092512134c4e08a170d523714394836d1cce1f5c08788832456186437140f780aa108c07b83c1004e149c1d480fb08be3e647e793af05260dbc14e8011051a3eba07dc0270a4e0e947e68f97275e0a74149836f13323eb207bc3a5074e0ea407b80fb036e3904892845f223106de1d283a7075241b422f907681f706f41d280fb08be06dc2288feb1c8240420dbc45f074a06dc82f9123056a00ec96241b7811a0e9401e83ad0fe21ff41f685010a16468483a82b526dd03ee1d283a908c2114407d906f1c82446a07dc08d037a06dc10484eb0752119423380fb0e520dd41f7803d275e0eb483e87f123421ff4a0643ef811a0ea48308ee7225e00ec3658eb70c221e6c28587fd26c60fba07dc3a901f64184897803b0a8a189475b40fb811a13ac1cd83a9007a0eb43f887f70ffa216c1f683e90a02142c28783b70822187c3a08f3101f511860de83a9202639047f740f7874a0ea43e0808d073e00f41d687f10fee1ff440b885b07da50dc280850b0b2e166407b8405221103de10484eb0986117c23084271d9e03cc07b81c9200e1e14228884721fa1ca430f439f874a0ea41cf442389a228621cfd0ed08be43aa02ac05513da0c9c02a839f119e0bdc4f843c1874a0ea47e0845f1f850e7e21889e9090627cc56588fa80ab066c2748327098614ac28c85270a42136c21182090f220044218839f142a285c4c78acb0d4e1ca49a983830bbe035447f8839108a348c415874d108e3bac25980550ab617f432a880107810e7e241820903361e4c06584631596243447887290bbe0e7c69144638412066c4ce8a2d137628cc1c185df0d4e141c2318f248f27238456588aa8f2311fc3c88a1706e61cdc104819b233a13ec087883b2456) (q (ReplayFast.packedGroup 6 0x43c0e440a380aa132c394820909f220ec3c3883910561a9c0cd918d1d8a12cc06f80a5014603bc76180d081df226c02a84cb0e52082427c883b10c206cc1cd80f3037a046411186e50a7a1dc43ba861b0b26205c3cc874110be1094324814b07723ef48d240df80aa1ca49a0837301a3004447882ef1211033e07b83a9019e03ec47440cf81ee0ea406780fb1261033e067877f107a4752067c02b01ee0e941d480d11caa037c07d820f0e5201541cd83a9113a0f04491814502fe05f4087803308b2130c27c883d1072208c43b880f1ebe4d2c07786830d0a155c02980f30c3a46443b88743102e1e643a0884328b20f9406785d90831037e19f8011086247ec457891505de24b2068c0d1067a037c2af40d1841e1ca402a83a9033a116426184f9107a21dc068947309ba245a0cec055021e04dc0be8143122d0346107872909ce01541cd83a90f9a0344077819d028619343aa8ab5267e05f4341822501e214dc2ac8051021e00cc8c884590ee2130c8b487bf0f3213e45ed81b51072176c9b8419d8752245c07dc13709ba1162077c5fd0c361a0a068c7cd1046015403685f3041e4d2c068817d0286141a068c05500da17cc107872909ce0ea4087803308b2130c27c8839108a03ec077811b0ee21efc0ce80d1033e141c0dac64d0eaa5184341419d87360e9c1d4928909aa246444e8917033a4f2499f40fb9056130c0198055074e0ea490880d12512135448c83c1122e4dc434287551dd64cfc169855301e2013c11e811b0ef21eb2068c05500da17cc2468a0c805700ac1f683a7075203440cd819914424a244e740d180aa24341078a330e5e00ac26184f9107a208c3bf883901ee03440878111022648ac246890d038a28cc10788a909ce01541cd8a171ebe03ec4d0801113ea0df419f83b70e9a05fc06580cf23fd03ee1c1823e81a30154107872f098613e441e877f038a05ec03685f3089a0c72015c90d038a28cc397820f115203dc273805507360e941d48459021e04dc49991d5107a20ec3bf88230f0e03ec01581c7036a05f40bd833f067a00c400889b9134239541c18a171f524d2c06680c901a210843a241c5874a0ea40a28143127506d607d83a5074e0ea45108e7f260212e44e781f10e221a841bf923708fa004450b89f506862682015c93301f6475441e882310721cbc27383a5074e0ea4263802b1cfe4c0425c89cf03e21c44350837f08fa285c4fa864b1ebe0714209884681f7065c0cd9301144103de30c80f7121a28cc07d91d5107a21dc0da8239867e47ec21840fb81ee28cc397890d041e186402a8519004e149c49980fb0986112c27c800d107a0a4c43b81b5067e004414685cf04d903ee397820f09ce01541d283a901f600444d08383047221ec0da833d1372395450b814523aa20e41a28fa9019223921a2c38314424c040cb823f91ca03243a64239908247520dac72f00aa0e941d481b481f71cbc1078055074a0ea419f80fb036b1a0c0b2864d127503ee02a887b10fa21043f68901072639fc1b289ce81ef186402a872901f608e407b8011036a08fc47483c1067e1a0c43d8841157908fe02a83a707520dcc88f84cb04460cfc35086a70972240a0dac3a7075224c41b984cb04461a8435384b9143d03de07b80fb04721ca430c8055074e0ea41a284b9005606d42189401247620f441d884510ee21843f6823f1262287c1b98504847f015411f88e907820cfc341423f86e64d54282833f120506d61d483a709721ca430c84e700aa08fc1cb8709036a242c48188e911e22424353890106da0e0c2eb8839108e192c326850111e506d61d483a70972043c22a872909ce015410784f9107210dc1b681b508c6156e4ce8a2d05de2382231c055041e13e441e88770e12118c0b286830c9a1404283c48d135914061d283a91caa2b6c4e04467874a0ea44c08e55131d118e384833d02ce118c4c28adb1301118e3848055070641ac06a89bd15b626a221bc931122a249449683c107061a9c96f442781aa233a20acf7d275e3da21a2c6190d421c1c1a293010056088c20a842711d1105630c86a104461c1c39484e700aa083c27c8839082a109e1b98397086110563508931122a0e0c1e088470bae24b21e0c3a50752192c32689d0868b1a84388872909ce0e941d4819703e211f41a284cb11d224c448a8923123a083c1c18343828a192c1a14345874a1c441d481f108fa079c38386a10c3201541118399086248ec1b9883d11d224c44918877067e05921a1c5df199d08fe1d383a904461a8435386a30972287c4928903240204448789103220e4f9c21342398c320154261844b001a08e402a800d0526009c2938011051a09b4205823f214d09b602a925b001903ee07b861909ba03ea11cc21506e2415415686e681f7043c8e580fb098a0d0c50f890304720dc479f4239a3961314008899111da0bbc50e40fb821e1ca402a80fb117a08e427c8213041e22aa11cd1cb0e5220ec42288610fda08e4107826d086251e40d284630b6a0c9c371836b139509b61b892690a0a287a11cd1cb12061a9c371836b06e223d421881a528f103ee08793ea81ef03ec07b8137047209b48078343a39613149f5896a84db472c3948619004e149c149900f098a287c481820f06860cfc0088431132251e40d289c304da0a347fc434380aa) (ReplayFast.packedGroup 6 0x6c606813d0cba4cec1be83a9074e4a2402a850f01aa0bac4c88fa9122a028c09b898c81ab0e34a0540d1814a0ce400d80d101aa032c4d4894504820c0c4eb40d5814a0ce446280d100360c0c4eb82411169034606f84271181033e39484f8814b10c4015cc8f003700ac00d8921005603bc00d84e112cd00ae052801b137e0ea41d3928901aa00ac067837d01a21cbc00d805513f6521c7d4948911a103561d483a7251200ac068872f019e006c02a8011027e27eca43898d1f5203544f340d180362802067c0ef019e13840d980d0819f03bca24802b003605ec067813f13f6234449088fd140252245ad89ab255210c44a38a2b0482520a067c111291a033a0bdc0a5003626fa088c01b11f903be00d89e70036280402a802b14160ea41d380a5137e4a244fd84c5022213a439288390d4e03bc09f88470baa281a09fc37d07062622088c72f09e903ee326833b0d0503de38886fa814b029407b801b1241029605280f701a3006c4b340a5898600ac06887250d520dfc00d805509b202940778a011356139c4f381110fd6212c2ef898d00220d9c07d40a58056034439286a906fe006c02a83a50752395405280ef140227ec0cf89e702221f7442585df131a00441b38351128e09ac9714111908213d2068c0d10036282a07dc33b105d03de00d80d1141606cc00d83e3003603dc1048a0081ef257c00d89e701de00ac39280f7131a004407d85d50036281a07dc36d0e4a1aa40cc837f109a3a643c687ed0fbe18740e5814b26c21f0c6e240f78d520dfc02a85df1096210427c8a0081a3512406840ef8056006c1d283a901ed034600d8a07003627ec00d8a011376034407740f78c961934a3d40ef80362342068c19f0d5e13a41bf802b00360154a13883901a2192c07740d181a200aa077d47f108d034627481b700aa509c422883904260e941d480ef01ee211c322847d027a1e3c06580d081ef175406840ef80aa509c41c864d108e17542eb89c7131500ae516855b00220bdc470401b8056238400d897b05ea28b200dc01b01bb136c2e689e4805700ac00d848d09b60ea4810801a805700ac067ca13036e234a015c02b0936006c1d484db08d100ae00d80cf01ba241402a80ef120623a407b883b0f0e0824263819b0c7e0ea4455802b01f6071a015c52b0a32149c29083a70142029c9e884db005503de397890081bb033c00d80ef00aa0ea40a2863f01ba249410181110efa20e409f8459021e03dc0be413f81de01542618d811431044600d80ef019e03744928821269603bc50c86c500aa044407bc33f01ed04463978203028a4d646af871f0222516429b881710ce49ba06ec0dd003604fc3be878110f620849a5841f1ebe015432586c502f61cc419f86830d0a14dc31188690e8e376c17b88da827f037400d8145027e05ee00888db132a0bbc512413f8c7e01541d4833f17b203ee08786f281bb033c00d820f0e5e18fc0a284eb00aa04fc08791d502824d6441e883901f60cfc3bf88231056066c2638895002210c40bd8f5f0e76477403681e70be6113437d94850d4221b40cb8fa908d60374467419786fe0e0c4c2413f8c7e0ea437940fb907a1f3441c88af01f604fc3a680cb123904fe0cb819f1232480c84e82fd0eaa245a07dc37d0706004448a40f7a77210c2077c4d31235033e00d84df075218fc4ea402b8b9a103200dc02b2662006a051c3030625006e4aa802b0146243c015805500360dd424d800c8037006c01581330936132c1048055004e149c1d383a9001a115c149861923c21b9c35385af04da0a3c94489488037015451480cf125203bc006837500aa00341498929004e006c46d80c1014e3f12077c49b0055033e01580a389ba126c3da402b8056028c49484dd0056028c4948137144a108c5148a270e4a0bfc482805507521ed48e58459091a286430c8a0f014a1a9c325884910ee08e434140a589d613a450640a3805628a40158905144e236c05180a508462892052c7250406232417f83a5074e0ea40528a1909a24c0425c819703e21c44350847d2822283a052c7250406232417f83a5075213a4353819b03ca476c42589b10c961ab2051c0cb13d900ae051802b019e03dc05280ef002210c402a84cb0e52082427c88390fae06cc273839b01f6287c4518991070606740878113036a0c9c4e1836d1b8a4a840cc82230bf609bc09f874d0192235a0dac1b5135e1f4417e8316836b0c0c18b419d80aa132c394820909f220ec3c3883d0efe0e941d4814b138606740be93f902860a920cec33d128626ba0a5c36d246903ee1d383a909a22332077c05509961ca410484f910761e1c1d383a9223e0cfc50f928909a227349f08458814b0294087831c81bf0324065898a81a30e941d489a91caa27a2052c05509961ca410484f910761e1c76180110ab601542658729041213e441d87870a220dd4761801103361a9c41e877f014a034406f8143067a05f206fc88d00aa00344c080c920d6051428340d18e52132c0cd8055041213e441d87871d86004435380a5038e20f43bf83a507520c7c72a80d1028a03940bd40d194260bbc23340a591be015439484f91082139c1d283a911820e0c2eb86aa8147015401580cf09961ca410484f910761e1c07b890b014a240c05188aa814b0e9c1d4928909a223d422c836d0332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a37446b801a170a234c00d2605119e0068b7e88cb00349c74463801a3bba21bc00d1d3510c60068626884f003435c43f5801a0fd20d7c00d035d0e1e006838688470034a114421801a4b2a20fc00d2849106600686568827003494643ef801a45d21f6c00d16e50f960068b6c87c700349ff41a1801a06821e0c00d1c5d0ee60068d34876f00349a2411f801a047a091c00d02450ea600691ba874f00348fa43a5801a4b621cfc00d22e50e6e00688968733003443f4379801a474a1bac00d23850dbe0069164829f00340a74363801a459a016c00d00590d860068530868b3f6c955434385b20b0c58743278456089c4eb432381e217ec1bc41c78412071a0cfc373033d0c7e01e83ac85ff1ad46ac42f381b21daa176c04327ed0ba639b8abc854f1ad492e42a58a7637ca137c2151e89055e0ab886a84db003416580c3247d08fe1c091da838f1ca493141c5871a23e20cec5d521c9065e1018878804b00940cb925f033906d624391d5067a044441e419d833a06d4061419d8186232c17789dc804b065c9dc8025018606740e28960804b00941158229032e3ddc06182e7118d009614980c3004a006406081c7115a0bbc49541c786d2071a0e2c2ed12e5065e0cb8af3044e0f6412f41b585da0bac46e419d845206720cbc8b1032e07144d9826f1185065e114819d04560c54189823f0a5a113c09b810f04da0a9428d80250a5208a400c85cf01820ba415383751aae06d40cb42e992f22444475896d0996050c19e82d5890e13da152c8e3145e09be17780c2832f08ac114837506d6271445089268187030c0cb826f054a2762137c0c311b20bdc511423fa85a08fa136c22b25520e7c718423f84562b2c18983150c7200a20dac8e7090e24ba061c0c3036a09b449f422582aa50d20dac0c3071a22c2061c26f044a0bdc061419d8582102456640c38456065c9b687130452089c16e81f306c21c5c98780c304de0e3411288c3118e06741b181b511710676115822906c2231c10a819d11c608fc45682d505d20bcc45c42e9817e4f7216ac5af080a0fec71284bf11a9067611482f3033a22e2169c833075509be0cb936d0e2e4c3c13682d3134909b61528196844b065c113822911ba4db416e870b03d608941cc89dc844b065c136834726da27bc1c6826f06ce0d941128a2f19be24aa11fc6a9042a0e0427381991b82132c41c876f0fae1d34191834e836b06d411f42d3844e097c579808700da23dc085858d13c10a963a4936c84df032c109822704524db416e87170ba21c4c0f981f7261e26cc137833904be021c483426f8e6e0df4417876f1e521fac261847f1026106c20c83b507be11ec25f8a111436194c0a684ac84db08ac113822926da0b743899231139108fe46588c706ca22b211cc9ff123e131c4fc422592e627741b189c88447137409b845a838f08a40e381c99f260a6481741c7852a0aac7d541b5817e2b320cbc197130e265c17b88be833f13242824197833e255c0cb899f045206762e682c0832f06d40cf8957038e244c4cb8727033a065c4c186a904461b84444936711de22fc10581c9038a25fca16899b0222121c4c94223845216bc05f82c6839307144bf936711de0cf4647899a838f065c4c186a9033e255c0da8229058222fc2d789931b36265a0cfc1c512fe4d9c47781c713360cf40da82930456146c2948229062a0c4c81e90a1033e0a842e790c8838f0a4c0e2897f036a08ac012822700321cf445f9247122603040538fa51f6e0c847da41c58456089c198832f036f1c24a2a41b5832e260c11583150626067c4cf836d122650b409b852c833f18fc92f92a90051067630c822b0629065e115822906b2079c44f835a82f708ac1148f76819f080c6e284cb0fba399c4208173019d04fe388870919c60d7209ec00d0c9d04563978f18822319340a1877f0f9a21dc0be875501df1a0c06fc10f063503562b2825d241903461ae83590b5212aa052c6890d1e1c8202ac5590a7615ea010c041004100ae38b870b0d29008608a83b2803708241038205156d004662490b914d9003601080d500aa00ac21880a505ee1cd4008800d0036127c06888ab11a6051445a8fb3285d035646d802b08620bdc0524011814a0ba417a82f300222302052c9530036163405280550042006c33483a5208a433c86c8e0121c1029600d849f144a24240528c8f0861029605289b512a6008400d80550e6e428c036942e814b254c06a8909074a0ea472a8a13028a0294010805501de01b4512873724b103561f7801b00aa0e3406a849f010e276a06ac01b00aa0352010c0df0036008424f846481df50bc00d40df80360154010849f267a0032010c021003619a4455836f1211035624f85f281a347c400d40278e723a9a010c0270042006c02a8293001a1264a178946804f0154010829307ae0032010c0d102c6009c293828f01aa486406f801b02c6035490c858d22aa10c41eb801b0e7a00842908ea9265d035600d942f01a9037e00892e306722314178895c81ab22d499b893681a3029419c80d1136a0bdc46240d181aa233c05280d101aa22d41d483a72512235c00d830313ae090411b8c0d03e2197499d805511ca230446d84c50bbe48ec41c87b905aa0d6206ac01b014a0354606830303e2275c12082f1111e24da06ac0d1014a) (ReplayFast.packedGroup 6 0x43c18f8e51000a39e429c823907661fcc3a387fb0ef6051c6f5857b1cde19d4742844105c90c8672887f30e8e001473c8539028e08e4236831f1bd615ec7378675089e3a1218fce510fe61d1c0028e79028e0474742867523f100161ea800485430a8420141178b72045c079859885cb39a43f08e22800b0f2c00241fd826e4bba08cc17726bd00160028edf252a3982002c1190472130c0fd84f103de1c64277800516f20ccc0fe818f0ee603ac30882e51c663aac0b9831f06423a3406a8de31cba16e43b0857485cb18442788239098613bc0fe877301d6046494a82e51c450c7e2788b350c4a1f1c59c42e582e608c60208e6a83fb18441ec823105ca001444885f5094e046420481fd1bf23d340bb803723ae47349f2423185ca001444885f5094e046411883d9063e00f43fd875d265a37e433b91a085cb001438c870d094e1a6408c82391e0a19dc099813707b20dac1728e0c86d7130c38a870d09de378c20481770dee2baa172c4f107b22b3c0728de28463387c0fec6770a861882002c0051cde3bb43cb87fb0f4a07f42d58e9f05ca0fdc1188e1285cb16ac74f85a31a223cf20fec2390986114c22a831105c9001611c84c308aa114c0fd87190a1e08e4261845508a6046400281fd062203541b58e691cba39346e9850d006e3be21b5c36b252a3ba21b5c36b1d56378c286817700a600d49fa881e86d7010c3cb87f10ff6205c3ae850d265a37620fece911c8a3a3418887971d0e1fc440b850c800b08e4261845308aa0ed41888005236e07f42f9836b1dd20c844d387ad0ff21e5c73441fd8472130c22a845306223bb4759832103fa0eac4e987f083fb3bb42a38e6e800b08e4261845308aa1d0c3f880051dda1e5c73740058e861fc4400881b06220ed40fe836b1d563ac41d583ad0a06001421241fd900a1d4419089a6823307f40fd81ef03ea1964301864f1d4a194c74481190c4e3b0208ccebd0232129c764854307561fc48b487190e1a1a6430186531d12015c0fa81fd03f607bc32c84f107b2064c6ee8d9f1e660bbc9d446538c9e3a940fd87190666180c08c8ebd03ea07f40f7865901aa377401b83ad0fe21fec40b87a50a1a3b042538ec915ae3942327c1190472130c27884ef27620c44229460387963afa08cc2391d7a38ac3f787fb0ef6130c27884ef0ee603ac02083d903ea07f40fd81ef0cb2180c08c462788be17cc9de937c8c4b08e430fc70d0e324a72308ce6f00ab4a5477640099cf2051c29d805510ae214c3fc885f0f2e3b343088eff0bb20022308c2b70dba4604201857e8bfb13145c7429d89e208e426184ef0ee6008c075845516f21c540fa835d252a38cc766803f0382046c3bb87a11a760a4c15b829d1dfe06ec74e45f388be46da2efc70f0ff61e940218ad68bb7049c016457f9dca16ac74e42f18bf217ec1788e68887308e4261845885e32de4726423985e2177c11c811d046e17f421c9317087217f4043921e8873177c17885db09e218cc25042f185e208e42ef811d253217f2178c5df0be608e408e82370e3a07f42fe82e305e213c4043806685e33bb473793af0afe0ab421c8dbf1e7908e627782f10e1a17f42ef854b0bb608e426187150c221bf42e0861d8b0a0d82308c5df0c5a176a301c17102e637722fec2f109de17f22ffc4f1106e312a2fecb8d188e131c62245f38bbe18cc2ed45f19cf2047498985948bb70bc42ed93c08bbf0bc426187150e1a176c37d93c08bb70bc427785db24aa2f722edc4ef099613246c245d9807e4af2279c1fb03de1a4490983db031512962a184f2888b01f401644399c260aac737436b9d62117c75642f1898607bc0fa84ef03ba02fc2ed836b05e232ac2628ca285e307d426181ef03ba076c05f85db06d610e422284c515921c3492382f11aa9111638684ef1b160dc49238d4c887310e42778ed307fa10247688ed9094a362c65185b51b0d0dae0fa84c303de077405f84ef088a32941b583fd0bb23b421b5c5db088a364438a837106d617c425285df1a7e16ac99345f18e1a13bc2f844458bb6130c0f781f503b610e40ee80bf1da617cc1fe8409088a1b7465e82b71cd117ce38684ef196636b41b885f1a48e35722efc1f5098607bc0ee80bf194a1c347688371248e353a2edc4c303de07d40ee87150e1a102437e45d9894a36122eac13728f117460fd81ef0d22063a172ce6f1dda3acc79582e51e39170e0a2935a8b330704769459788b62244229457f9d3e0a54737457d8a6e14ec74245778bf217ec774847196f23aaa22ec65325fa1574238860308ba3cca2afc3a708d115763298cba827f04fc56d83330e0e51522adc5c10b8e106229ec6370c520d82298cb23090e33b2296caff188d14ae2958b5709022d4a295c4832805136e26d80668a531fdc3f9885b0e8e2262293c12b0321148e35a92908a4315242e740679a5e2b8a031c06700c5146e2c3858106c110be0d886c12045078635a86310e720bfc0f084531b9a170421783608a331cec9a74511861200b20ebc2172442075a287c3110665141e19d93088a0b11ac13e8e6306c10006000800b0231140629185650ac601ac01644ff8aca089c2a5868d230e45442d4836089f315fc27f857c89ef00cc40e44f58be219e42bf40e781ce05d403b44df810e50ba006c00d28d9134e0069474895b)) (q (ReplayFast.packedGroup 6 0x194214ec0031e1108fe00191508467000c8a94221800646520ffc0030ac107ee00192be83eb000c1d441078006041a0f7c0030749076600192c082db000c8e44169800645320a4c00324150476001837881eb000c8c34057800645ea02ac0030e41002600181fe800f106434c40058006089c37486ef0b82482c1b040038006002408e83d91cf203d4737400380120f640028e17080e015c003845f000a385c02a846d00060524708405580aa015c003845f03b239e46f687f710b605a40b68e850ce60fda0b6c05502da37b20ecce79000a385c1ce80f51cd105a60028e171c220e745bc8e1f274e381202bc05700120f343ca8e7881eb12a402a400781ea001c2528055252a399208cc05d04ba49e207ac47f0e1a13c438c80f5253a35aa07ac4f1001203d40438c3e800f001470b84f109ca13bc208840f0232001c03384db09ba05a40f7872903ea370441c88450fae08845b48b630d4e07640fd84f10e320ccc17e83031b8a2d02110c20903f613c4272871909de121c6ce819b1dd6347c19982fd060637146a341f597d2121c57441ef9b4e121c5b541d983b22cca0b4c1fb09e2139438c84ef1b422d946cc8da317ce1a9c392819b040608fc68e8333040613c42778d990336001427282fd060635141bf8e671b8a05a43ec414786e61dba003c16300aa11fc00483d91cf214e41d587f10fee1d0c41491b70916001c119411988fe08840a3847f00121c3427887190c3e2d646be820f023213c46be80051c2e1c540f781f509de186431984e31b0650b49a987290d4e352c41d88610dc60dc41b38ca11a7a02fca28924e844311fc004870d09e21c642778d7b0c7204620a3c0051c2e07ec0f7871909de379477984e30256063a07ac4f101ea35c202ac0551dda04761eb800882330f6434a405580120f6402a40f589e214aa02ac0551e0a15dc73c81470a6e19cc3644055800a385c02a84071c19015600483d91cf2001470b839d1dd201542288e3301e6397429d8e271d99015602a800300af0f64004405580aa3bb40028e17073a3ba400484f1021e03d41e98edf08be015c2e88ebd02e62d6202bc0051c2e043c05081ef03ea13bc02b84a71dfd03d6776800909e203d403380870bfd03d673c81470cd211c202bc0551dda001470b839d1dd203cca048e371cb9015607a8055000600e402b40f5811a022c2bf4057800a385c1ce8ee901e600241e88edf00aa047402b8e7904420e8c3a0879b054a397202ac3db00130154190800880ab015407a836b0012001470b9295053a11347198f0502de046214ec009252a03d401a80051c2e13bc7828545235e1e8c3b38407080a0fe47068eff1dca0ae4150808d07d602ba02ac00900aa0dac07a800902ee4a54782811980124a542a293650816014c36840f58012046402a80051c2e101c1b580f5021e0f542f880031c1903d60049295023200241b58eed1c6603d40b7829c82330ad4004836b000a385c1ce8035252a3ba408c8e330eb21ddc40642b588fe00241b581fb03de064c01a80051c2e13c438c84ef08a2019c77984e303aa4a5470681191d9a0ad499c4119a5a24cb4368400986d6001470b871503f613c40f781f50e32374c1d781931cde05dc0048e23023211440338e591de60c441ae8b4716c20d9c59f4119875e374c737836b1d0a0bc433b92cd1cb900261d78dd31cde001470b810f00120e745bc84391d0900266e9836b075e39bc0bb8e5d0066043c73482e501e6494c08c87710a06002438143f785e242c21d7c3f71ba60dac0a3856f1cba0ebc2f886751d09129e37a859c894b00141fc8e16854348e43cf885f0a820a8493a8e9d0b2616ac77243219bc60c8449c8dc888b31e743a38dda887339347118e5d02e24922212c5170b1d102e01a919a853b39e408e829d27850fde1ea8e7886d7394475c8ebd000a385c9d78e41056e381c2058ec6864300142038e16863f0ae49d7429da36600d402880748473008c14740f5800a03d470b4117949229142408a4c81eb112c27940099cd2117c07a4005800a39e41b58005053a047408b8239089e043c73c86110cfa00241908e5c853b045c0028e79047215f418f844307ee0a7472e8e691d0a17e473a429d87ee045c18f82390886001473c857d028e4a4c7828ee90cea17e414e43f7800a39e42be8e5125263af218fc0051cf208cc11c84c3063e39447648ebd0b2e17d4252431f8472001473c82330afa051c26185970bea0a762bd80051cf215f442b88550ff2216c1d58c851e09045e18f8117000a11b41fb816f1cf2051c14e8425067a10e41e8845908e3176472e4459800a39e429c8ded25261fcc9ed8e608873001473c8de30952374a212c29d000a0fdc73c811708da05bc2128ded095d1096002811d0fe245a44d383d70792379a14ec3f7000a11b408b8173053a39ba1fbc0051cf20dae75e85392526394218fc43916f20c6208bc005022e11b41b5823909de18fc099813715d5045e002836b1cf20c7c29d8df3270a1e8c0758779104a045a1b5c0051cf20c7c29d823909860dac0878e1908b24a4c238436b800a11b40028e79063e0dac38c870d0d2e14ec11c84ef25263c1433a8133026e2bc45b884c716ed0dae0028e79063e14ec75e85df1d910c7e72e831f00820c860028e790a720c841d5431f800a39e429c83b30642) (ReplayFast.packedGroup 6 0xac66c78d9709962f82157c6650cc20d8208bd179022d0ab621382a9835e12fa145c28b05bd0a6e2d28360852f0f5c22d429581ca3e6a144c33d16950a1e0f581f70816062a0fac5e1074e1ec414741db8132036a0e4cbd306d234da0bac1750392445c33b910c839319d433e9110837319d487b41a98306061c00441a5872a0e5c0f592b882eb432c8638673218505ae1e5806a81cf01dc388802681a3344c19e8b50815308dc05681fb065a0bc41b0408d89962f7a03bc63300e71ce437c404f83e607ac0ed40318e221c1c34b40219876120461a400b80160084039828901a20b2c01882b11ec6413c81280370a7e21cc3f883d322d241641e5804e806341a47b5902b006e00c41e5907313463cca018d069006e14d484683d310e500862048030801701cc018828901a20e2c1498409080e023414b82b1206e3dac834908905ae00dc0548ff70382002c1d683d507961fec84190730eba05c49f2400ba0d2423429a85950ff61fcc3ae874700ee0bd46ed90730792420c0b884f70016008203bd3a900ee014c84183c920e502a604a81f525dd0236018840707fa1024039828901a20b2c7b1905b209e414c82b853f006e218c3f887fb0fe61fd43fe875d0f7a1d1c42f808d20b20f541e5905520a24cb481e408d8b26394c72b85ef0af2376c2db85550aa6414436a86cd0792211c38290550fca2044073943907260bec070841b1aee13141f3407782e21fbc8e6807680e701cc158803105120f641e683d70812423429a9069210641cc1d587f30e8e4e0433e904a80e70a241ec9059079a41442ab904f00620344165840920b60a6c2f7902f00e64f8c4b4902480e70a4c01880450d160a24068838b05ae07d47f480410391013e799905080630a2401882af009e3e541ec83d507963d447cd8f97006e0eb43fd875d265a3e42027c02501a20a2474981a900620abc7cf80731ea20abc7ca82af0596013c0d28f8c809f169416b82d90a720abc14985950fe61d1c0278f9700a6376c17a93a8809f10147ce83c90ad63e6c0278fa30db60a1a027c38b009d01ce1448031055e3e7c7ca83cd1f2e0f5c7cd853907561fcc3a393810cfa3e42027c54d09a60a642e7403180620a24027902501a23e4c16583d907963d8c828805101ca01cc2678f32809f0a240d480d105b23a4c2d2838b004a0a4c01885490aca0d841cc85cf07aa101408e829920aa1bec82e873b207a19dc56c4031851203447c98e93052a413c7b180e520b23f5c82882cb0a7200c407283b507f60f248299055011a4b9c8af93a902ee05ac0ba87f10ff61fcc02787fd0ed21ef43a380a909ea02347298e57080a415c0dc81e50f1e1fac40a839305f617ac20d83e9098e2afa14ac289209e0a247c983cd07ae4164828855720aa00f471c867d20790a2615682a905120a520d2c1a505ea3ad20fac09502d2074403281f482c3058400442e7842e45da155c62f0639047620c811c85331bbc11f428988120aac15492951f7d0a1e339852924e1072629c8e948353072414b82af1f1d06960288559006e14e4380857905ce3c2a068c1a905263c3414380d104d2097c2c58585245a47ec1ca93b903ce27f474980950d160a2400984e481a30a1c78681a905260214068858b245a47ec9dc868b13fa3a4a068cf0d00fe021414381a9034a12a4149905904c20344749922d072e4ee439e89fd068a153433a905c850f3c340d481a505260ab414382690b1648b49dc89fd052b4a5487a428785560ab478681a9034a0a4c04282870b1648b48fd93b90d1627f47e442879e1a01fc04282ab055a06a40d284a9052609840688fc71f9248b42d2839727721cf42e783450a9a19d47e540d18956025428e80d1051106a60d481a5205e0a647c9829b0812416a0d4c295034a4a5485241a5855e0a5c15481a51f1e0ac42049036834b06942d28dbf055e0aa42548293245a0e5c9dc873d0b9e0d142a4854d1f3e19d47d141a5834a3c32068c025005a096c0d4830d01a106961499391012a0a240128287262a01140d280d100fe1442143c4ef05264e4404a82890956147415882a91cf612a4012825f1ed6136c2788b2102de3fdc9778049039a03441ed8287046513c627880c1029e069490383db023d13c600980492836096a26dc2932722025414484ab0a3a0ac41548e7b03ce07a40f580d102d23fdc0b78b21042e1a2c00984da89df0a4c9c88095051212ac28e91fb072a1a2c98a81e70026097c272c0d109b70c0c12d44a989520aa414b82b1055e40b48258dbf1f2112be080802c895340f414a82ad055642848648dbf1f6d129e0a791a2850f0c34143802c894b214469d448b835e12f2244cd2b272e3bd2238c36308ed11b6414848888bf10c4003443d8db6070c5cb431782660c5a21cc427097d00e601c87651d0106b60d68411835200b2207d25106f5102e090812f04d904fe181813e87ef10a47f243eb850206b495182e087b70194030800887a715643d743af839a00221d4c62f09a50e9604d800887471aa41b69456873b0b649fe43998a920e64a0943798cb6124c34e4371879a0f5c23d436b86d60dc40bb81711fcd0dc67b081731eb10dae8de8f6680c7150411740038006018a190c00309fd029600180a485e3000c2cf42e5800610f215cc00326510ad600186ec854b000c2df42a18006))) (q (q (ReplayFast.packedGroup 6 0x1b7e36f8701079601e40f493471ced1c060058c528dfb08a407a4335855e0cd2379ca3714ee0cfc53546eda5660d82370c5652591115e22b845b09a24ec2198d39f062506de23a81b708ed07fe157833081eb1a3431486e101ea07fc2d3853c8dc308a42d4851a8d7b3d5c12a46958a7214fc873458f8a96163a339c51b0bb7169c2d480f488db1fdc339846c8bb3015c25845a1840a2922242c1390bb511960d790f10dc206fc7df441186b60d741408410887f18cc34a8076871314941c44423a2724ebc84343ab875610fc6aa836d1a610eae21f837306ca350a119cd4b1aa612145a341c9a17a44ac8938349215506be0d78fd303823e220d7c1c3037a405a082cb4909022d3a02dc1af098100ae1ec83d70056323c02d402b80b6009411980450846304c2f185e10055022608285d880bf278c0e4934c80b7017c11980450112017402d806d034a0e5c38483350b42195a02fc6bd110208cc022808900ba39dc00583d700be00942048abb182611941d546bd84660114044805d00b61af419a46e78d6e07fa370cfe9275e4012178c54d05e21ba42e746df80163c8236ac5ef22691b4657b8b048d9b4ebc8a046cb89a24c4215ac5cd06960ad2364c7390df51b1ea2f93af21a619cc86b46bd8e2e108a35cc30324651a5e85780668b43168434b46af9fbe06f480f435586aa1ab6a03830e8d573394614435384f20d4a052c5a901491a8632e83b684670f5c11945f3960a17cc61c42338d42323c35586a107b20f3400593b9046601b41648c0515ea300c600921d180e1cbc27391d5027e36e441c8bf717fe0dfc354864b108e17a42f591488d570f34119806d0592002c58a8db924390eae296878307551a863508e768a234ebc01e85108d4308cc16446998c661bfa34ac7110e0e1a5234bcc2318b2042c5824691962a056440144258a3e1092342c1f305c108ce11983d9110e196664780108c0718e400844238c0619642118c128cf308a4086939f04f600b2338c025095910fe5e58be306ce2f3a1c4c5170b9d095e89893af20fd08ce1ec823323f64ee412b92170ce1095e1e6823304ae0e5c38587090cb2180c01282bf087e169418e8313055615341b083890ada38a405193728ce30c74a2d831287134a940d28389061d10fe12b8233072a079c1cb870b0e1219643018025008e48bc044846900be38a42b68ae70959095e11993b90cb2180c12b808f23320d2c211804706390a5e14b931c84af08cc9dc94152332095c0d242979802301c0e38bf684af0f341fd83d7080a1964012922f00ba483412b829708aa36e42a6862f075210fc0f984388b432bdc2d0810b14ce199e1778c08852f101414b4657982a317a308c3a705c517ce19f8c5e8afb04c41e0423387ae08ca1c4c24f0cad08ce1ec823286a7093c1b04233804a16bc1a9800b157639dc6098afd284222042e685c50b960afc20282af04ea08cc9f585f286a700941c488810afa0d4c1e68e77182617142e583ab960214b496a83a707550d4e32c922f26e64834189831d0a26147428f830f000a0d4c2e743898cce0e243018025245e0c7430883130a9a0014181832d0e7e0bc41b085cf049e38a22f9c00b15760cfc2f98c3d1712071c6144667846a2c0232cc0172429195e16b84d28cab325c65f4233a45e08ca329d081275e44ca312c87122de4eaa119c603008e104a08cc119046500162e380048b87120c2e1400d804a0032269c02509a50e1e012838681f71cc407d413d82f604f228ac7310c4911a69b6846888cf009423344658a2a11921f2c66707c90ee601283b8873700941cd42f980160be227bc72d09ed1946104918287ef1af41fb43eb81ae0faa0a9c15315510bce0a882f28c9f021403f8627804a00b20a4c237029103b61c080ec8c4b121433846218e5a3b8230fc38116b50ede79a83b68697002c1a54611860e0c4a301c015235117fe58a92d5100517e61998f3506dd17ce61b8c5b067e2c0a209cf3508250a2619f833b1675087e10f82888be3312c60e8c3284ff09fc16145d9821200222e8c5d90ba1177e6148c19067630ba2ecd3d906e60d9461845d1972e2e1c5c445bf86c611e2083c455020e1dca151c729054613ea2dcc65b28d50f4e1e98054838f0db40e345b7a0aa4ebc87745ab824a04d4016459f9ec64ebc7ba459999521664652459d825e0484016457d8afa0aca0a4c0ad029116662408ca08b2f32945d08caa8b2b06bc25d416da6922e320b0c16d02c115fe18192868a2301047c2415982b214421d5d2d506c2198c1d5457da52a393a2bdc7c528c115e6289851f0c8513fe27f83ee8aef0f140164575829e00b402b818e8ad716a402a4561984e30f419d8c628aab184c18a4553841629722a3c3cb08f514ae1ea81908467086c1c291b923ce08ca294c23304bd144621684768a1f2c9c6788cf88a0730ac3548c5c89ff01240c844f78e5e1c946d944f58a86151c5e690908467159411944f38e2e1c2c34c44f18cce0f8a277c6bb0d7e10da272c675067a34946968bc50746341a1bcc73d06f1136e0a48232899f018412c44a9812a4c52015c53d0055106e9c6825887d34b4c9a543d39bee198c1b040d181a235a21d5c3c30ad90e665588ac706762a9a144cd0d0512358a1b4cac1098a2b221a2c20f14810c3624c869a85f735445ae83391a2d) (ReplayFast.packedGroup 6 0xf24202880b00560b3c035847f0b5e0a4c2e68397072a0c7418a87090e0e1c2c0f381e9020212fc0ce832503720f9409c83cf07a22bac3b8833d0f9615f461343e589422c3423e4325804a11cc9528656833b29445c88add17262e5c5c58b950bfa067419286750e690f4e0058c7315220bbc66041b98c7606e494a881487a31cd421186750f9244f21e7c81d0c761cd421e882a86f707c40fb877a859f10244058e77062a202c03582cf1102173431d85d109820afa167c5cd06060a4c23f85af07ae09463ae85d10f09074e41b81c303823e1a058c0250b9a17142e5873f0161068e63f82f718e904d61eb826880d747ec03582cf1ac90036a0a8389001901ae8fd82cf094204d42e285cb004a173439f857f080a4fac09280bf22ba4564990831500560afc6098277005a0f14035847d04a24f5a09ac2cf004a17142e584a107ca02fc2e6831523f61cfc09a857f22b245740e7847d081e18549d0837b27ae0ee43ef81a307a5073e1e883ce826b0c740e781d3024a04d425080bf0b9a1cfc26d859b8b36097a26dc5c50b960f9411b80ad07b600b415f87bf04f6155426d42cf88120b3a0eec42103b9168e3a084cb098e36ba290c5a30a4120fe0058b9905de2e9241bcfff218a06fc7db43cf879e09a23cdc237049209143cd41b9837243ca40ac81520b920be2d28cb1253d08e611c8054905b2a2c65c82f719251d16107874490573ee494a8f90846b090411a482984da20961d382e090431f3c13441318262093438b8412903f0bbc556481da09a4ebc86b44458106111240dc7090afd206610992b4902b19d482c481197822f8419d8bce901b0abc1f647bf84ee1efa1cec30f07d6096a0fdc09f090902c618a831d02024c7c94b84b1008e02c415f825f04d216141b0830b073a07ea405c3d710130f541344805878611d2400c2f7175d1fce17b8b888cf319e412593d68fdf3c0463047c384861f0a3f2c2430781040e08184708fc343c494a905686b71cfc250835b08f91f7e2d287cf1b9e0c3a3ecc0850c9e1f1e13b87c68fab4a5c6d885be8fa7143c08b82ef1b3d1f3e13d83090c9d1f2e60b8c6105de29e2074c0e915451ee61b28d408a1f143c3e587b916551f2e2878cf119e91d9629682950ec91f269d7908a898309d460944658eba0a563b393af052a3d9a0d7c465035e4a5426047c784da0b723e1c2d90781057e0af8a9b091a10aa3e0c48d25c11d063a08db48f7f090c01644738b9a16bc2398c6318b630bc0e38b9488e711fc2968b0107ba114c239842a8f7b318c62d84cb1729199e3338c22882b10540728f9d252a3f4a3dcc481090e2c92341c72f0d051ed65ae8a4305ee2d1a09ec13d255d0476114824505b204721e3c3c727651e162cf878501ca4ebc7c9478d8f1a0e82235c6e90dde18b423547af88120afa3cdca9d0eae33f47d383368857489c21584ac8f271a7c12d47698ed23f841b4879305ee2f7a3cac26d05c11dc60e186db0ee11e4e26584c91b52357417b8ad0878f4dd41e3456d8bae212a27bc4f70e521ccc6db43498e1615b207bc70901ed07262db8349275e0722235c14908d51e462bf84788f1b074c0e780088ef7027c1b146fb804a17241ba86fa8ed335546ca82f7159105b60b68c468e371c241ad4511a0ae4ebc87843ad834e12ea1d0c01328890d6e388871707a50d2683d903120f20d2481d41af835e4ebc28883ad0ff61da41ad8fed1f0a0e847f945a9a10a4ebc89b457f8e221c5c38d83d2881f103c9cf44c1a0ae3fa40df8f9286b706f40e08f9c85430c0c2bf871106b508e62d4835704720a82213c42709811c666a78d150676363a219cdc308660d82376cf7101ca3eda33fc72f1d161cbc33f41d983b21c6437640b981721dea1bdd39f0d820dea3c2cf7501ca3efa3c0c3750df102e609580b88efb31e4654833b19191dee09581d6817302e4059814f240d0e9604c83a48ddb076437645bb8b7646c40314777802e38f23bac0bb016a053a0c1c183053a4bba3b9c33d1a051dc67d193af1fb11dbe68c83391aa51b4e36990e90db6438a3b6ca7914d60d9c53445558aaa1c523b5c0bd076d1d9e7bd80e51fa11d965338a7914ee28dc53987618e4a06d610781b48ebb29cc5288a79038e29a23acca6b14e651c453c475194d629441b98a788e9328e45478a8b0f5229f20e2c1c5177e2b9419e8bd486d30da456147458426082451a4741899236aa39bc03700863d8239ad0d1252a411a2fec4cb0bf918ee81e9295218118ae315863b06c11c86187939f28c91c7613e835e8e3309f41b04715862a4fb418e404b817a012a36fc6df0e1f4d9c73b43ef84360fba386c1551b7250cc12c41698452012404a9395029e05a2382c1eb23ed1c06a2e8a768dbf002c36f870500161c049cc870c8e03002c602800b15ea1c348c48c0314c6300438094271072203c3878db917fe192c41d87870fae04fc5fb820f0e66139c49a86df23f64ee45c08297180e132c8df91d907464a849b8861b0ba6175c3db470f876a2f5c5fd470d8a5e1c0636f800b0e021c1634d863917f91c0e2ee86508dbf0f2c36f856f0016300457a820f1806388441c883d10ee1ccc2738a6305de2fcc3818c05191e39da381c7d7156a0bdc5fa8bf91b7247ec9dc813f17fe2e046038bf7028a192c0cc836d0d520dfc9b892ff0e99)) (q (ReplayFast.packedGroup 6 0x1b742de42b9851e0a3413682b888830d843738b5481b713840ef405980b2036a0dac72f036910ae2158cb8885b2e243558c3c88573ca464a41bf837e32dc35741bfa01a3f140df910a857f1c2c38986f884f709ec15f4427a27217bc89d44238b9a039a20dc52904d1065627a8194882b18cc2e38375804a0dd43644411903611f21f2c6d522650eae2488155031d0ea626883f308190e162a1874a85e31c4438382f086b734a45e184c91a410226004808906a909c65d483e484df179c13841dd84de077216dc26f05b6082c55b4349840616821a2cc2d18160bbc534431784fa0b0216dc26f03ba2d2a14acba3197a0db4643428b804610b42df426586964a3c6454251801631c465f41dd84260d120d7c2e301b206ba0e1c3850716322a0d7c411051505866398b9918ce071c636412989a24be202bc5cd00ad02b60a4825a80af04a40128161035e092c256860b0626015c0978121010e097c12187bf005a02dc15f4057815a04a40128161035e092c256860b0626181c30285c50a7a0e2c39f80550f5e0e2c16c82db04be1f6402b8125043902b6094802502c206bc12584ad0c0e181430485c50a7a02b42a6829323f60e5416781e703d20af40ee84bd038611e40e7c1cf08f9070e250806704ae070c0c4424b8b0a076e1228260835f06bc0569306835f058405681290a9a323c8fd9367072a190c2bc8bc903d24e3418983a104b608ea0b0c0ad0cb205840128129015a153414986430af22f243038313110a076c0d791f3025e0484095840b04960b742e882bd04ee18ec016870100fa1e12125d20d0ba229b42048784835f02b40b081290a9a15e45e480250b8a06bc015824b03fe09348cb84a11959092e094854d005602b40b086430af22f2418981db0c0e22149d1838b004a171414988810c76174405f835b0ec9076e8fd9367072a06941d081e9083506be0d786290a3506be2bc91c082c3057c05681290a9a190c5e48313182647ec9b38395252e079c57384091c51057e6478c12815b06bc094862f0c72153430c8293004a0944998823b046e02b420285c5095a10241fd83d1048a092c1248aa5057e09940ed80850fbe46d4189810f0892049c24284230b2a058413d86c30402052439187d304ae194c55d81c3036e2bac1d4815f178e0bbc5d54251835e04a4317863905260094256840907f610145528251089204cc211802b16020a540e18a5084a30afc01281290c5e12b42e281af0a9a0c4c22a810d04a2304c1d38275273e0abc127857d24fa00ac0254251872e0e5438381e703d212fc21593b0835f0f541eb840904d204a41eb83c907aa112c23f862f0a9a0a4c2d78025154a06bc2568317072e304c1cd827504a10c5e3848348835f04a42258aa5093618e41eb844f088211fc31785af004a08dc05684ad07f6159c2b481af0e7e01546099421049e3d4c18982bf06ae0c5a0d7caa505260e5c38384b9035e2e445288b970bfa1052094c5cd02510c5e3ae85d10dd9057e5308a5d14ae1d8451a4129884e00940af85c50b9604a424d83170266115c911846a8253109c0af812903b34d9c0084129804a109c0af808726ce117c3d782bd23ce064412f82690b0a172c149840507f604a421c8ed70e7e07641d5445f884e057c0438808884f109c24c845f0a9216042e2840508a64f5c18a445f861a109e32c880b08e50ffe0f581f70816063a1d5c3ab0ed214421e3d46306390d6e1e4840506b618ec8ae85d083bb0ffc21384e28327106424c92f70b02117a094c217025245740ee807d03250dee1bd84768387095c2db81c31fa24ebc7cd426584ca0f1c1ee44738b1a1a6a0fac22903e9078624c81e088d7206c63d4465844e11aa22ec6bb06b90d5604d8354887b009430844238cc62012207c6bf0e390fd611584ae853708a414d43cf829a11721d4c67d09c9044619e811083eb07d49e640a9845602a2111c0250751078626b81e082f705ec28240b1891a0fd2035c0b100d61b7c0afc40900d602c420285cd05260fec111815f072a0e5c0f381e90e0e12fc1e7852d02da095a1e7c5cd052600ac2d7802508a610ac9d88b0106ba11920afc06b016200ac11185cd052616bc0af87650a5a0c54181846482bf01ac058802b080a088c2e68293004a0f3c44086f302be2c0414a4223852600ac8fd82230a5a2aec14a86f287cb32f465984c91745027e204809e87a3152430e436990062aea058c40500d60fec058836923f60e5c9dc87090e0e0c541ca800b03ce07a425f837127622c54229859704ad0dc61b8854704d10da6058840500d6322c1a5831d062a3594080802508a604e430a84690f360904121839d090906de2d18bef17e213145f640b188120fec202806b052617342e285cb057e0c7418a83e5016247ec1cb8395263e1c1c0f38085097e09a458683cb036e019c12b829506d102c603584050b8a172c20482bf063a0c541f285cd052600941e880b087cb114c9eb858504c2092409c867887a31cfc18a840922ba088c1e883e500ce489c9eb879087cb16dc55d82570b520e3c36d80d087a30abc19a833304923b5c0544325817e12c2167c39728d20e520dcc33d0da106763a28d8080d7202c01582cf00d616bc20283d507f610240dc847f072e0e549dc870703ce12fc0ce800b1802301c60284cb07a106e620483fb07aa) (q (ReplayFast.packedGroup 6 0xff479343e789da13a42c983e70ffa1fc43cb411f810601f408f84a68883156c013408980ca091c044443f98ee0f2c21dc5470836039421d903f20823a5c825443ba75e435486680538a82014a20dcf73275e3d82105d307191e082c66e8ceb05ee2a620c5c4cb0315082e675820b26ce2c8a105c00b18d6015c54c8c0f19da058c1058ce90a62509c9dc91fb0f5233bc5d98cc9099604fc0c58cd4880300b421a848a87b731e419c8b12878f18f431683b8874b16bc0c5432184be1b7a178c34b05c2322a026c2450ab1000e026800285cf01341d242bd809a10ea15cc04d08810ade026841a8113013404442b5809a1e32152c04d05e10a7602682b4820f01340834299809a15d20d4c04d03510a360268298847f01341734239809a0f6a114c04d05490886026829c83eb013411f41ef809a08820ecc04d03dd0156026805480130134004407b84d201ec2c6944d0c0a181c2a593a3179207b403d802f0452076414983c7009202fc8ef83a101fa03fc02d84bd03120f541b8806704ad07660268b5515ce1ec40f381f30bb20f1a0c7c62903e903d686093af207901ee02686fd00f5029602682d9064101ee212944c805f00bc052807b01ea4d9c0c740f5851a01ee0ec8229012a03d42ce81ed062201ec134825f289a090c9e9845d07aa479a07ac0f525ae013411485db0c5210da07ac04d045203d411c828da6ce304a11cc0a5005e0af4149827526ce1744203866902da444c82b91150a764e1a0fac04d045219ca0ecc1f52496076202dc4e30802016a0fac0a5005e0f1c2a58239010e00bc052936703e908e69b3826903eb304c0c7c16d052609d42e884070a21029605f802f812a4e24052802f078d06260c48dd51b16132c6c2402f831e02940f68b550af214cc2a6854b012a4c54134802f01a60c4c181825902c605b4203873503ea08e47be906521e2426415b845684734a541d990871ed24c4c81441f5a2764a54844418f814a07b45aa809501760ae41848312814b013404a82290c6e08e410b8775087e04ac0fa818f014a0a3a11cc52d012a4bc498a81910d1e1a2402682390b4e15aa11cc04d0c6e18a404a8229051a0e9c11c8312854719ac151456d899608246e091c723b115669bd843c800b0134002452d959639dca148c8a8a3f083478b42038406380a284c0150046117a23ec01508f90c6e3aa831b01f513de17e875489930cfc984418b90761e1c41c87d70316476225ac62d0c7a0d82259c057058104b624d812c88fb008c3e3445f8fca11a2191cf2d04821c5c12f82d585c6055c23e41478996051a0e5c4870ca220f443b85d7108220e426584e70e5a0cf43e8864d02863e9c55a937122d60d6416a85590ae61a94191418ba73a4a82079c07b031500e626486a70336081c3f587e70f161f8c4308509039612d4259845f01e616d401c4359870615b2073c27506b207cc07344c18982478c822416b87b205aa0e1c1c31a162cc419d8b4683871dbc5af404d8386013420f41498dd61bc40a444158aca1af21c2c4f709f50d561c28dba8693105434c432787fe0b8a14fc633053d0b6e193852c830701340c141dd83ba0b6a129c209069104260848354844f096428f82270a26209412943af809203040e8804d075d15fe10a8818879f0f3c9a8439d803a0e721c5c47f0d2d00a601487d4823b0e2c08e457788fe1a422b4c0251051159e37d86fe86a708a41a945479f224ebc7dc452d8cba0f8a282c4cb058b370416285048a5315bc13441d38b1618720dec1d3106e3eec0de9002899f059465584cb19490c3631a8587061900be01780c1229d0d8e2a680570b9d014e029918e825b04b416642e583ee0ccc26741fd83fa0f541eb82691ced07f60fe809510160b3c8cc415d872a4b6c1cb4003805a000c1b1815d05c9146e0ad832e89cb075437f41ff9eb6377c0ff44758cce299a22ccbd31002296a159ca9d1566120467e404d85660284026444b8da6432c86286d721910a469e78290888714fc225443f842e127c095818f249e00943ba42af9cc60aba073d2cf110901ce319807301cd0a7e27280e680ef01dc21f408b8a820a7c01d808b0f3e455a21dc71b08e9100e0f581f7031d09ce221843a830f151401a91ae8307061c0c140af8a7611649a1408b81161ecc3b1885f04e602bc1b684028a0b1aa41b6894e813b027420644fda876193a27ac2d70581139601287390b0616243c0428ba76a0a2c2bb430f805a091c1874073804a01ca20fc057059101de012841f00ed136e2e68c9c88af014422b44af90660eca1cfc26100550d5e38a831506120d5c1cf42e588f611dc3848711097e0b921adc35b095e15342a4869b206912be2a484af010e12b2257c54d0a921a6c035435b8a9a152400584af0d8e130433e86770d990946128800b151d06de57581b7090e0cf41ad44c1a8be19f433b908e895f1d3c32991e30cea4a5489b44ad84d21b7a0dfc1df037e05921b7c0b506dd11f6040826c82cb059456f8b9f26622e020b2cba514a6059417b8b9c82cb05946478ba682cb2e8c98e81650f522e6a0b2d31d174a294c17b8b9d10ca20fa0a0c729090e083c27e883d10463d7c43b81411d5e1c7c2e1816500e214dc6ed80f310b111e623986de80e7107c039446b98fa2c5a22fc72b0dc9115e01a8b4c857308a40a782b88897) (ReplayFast.packedGroup 6 0xa6e00583d501aa036c07584a51576036c1b5817126490a5e63b843a851b0134170427fa5da35446c98c49067e09be5ae832327f62b1201fc041007e3d92126c15509224ac211ec73905fd08e602b86df004a0d6c20285a513fa08e41ee83d1051a01ac95483150c2a114c6b2423980ae0f341e584ac83f3021c8f341f383f207ca08bc43d27a504160828d9f05ee045a0f1c4ef0451011602282c8822b06640be87dd06a1042e1c0837d06fe340a076c05700dd036e800800b275e3f9a037ce77191e002c5318c01042608e481a872d233239dc1a5824d284e20e43eb806f277204fc8fd8c0717ee0a5c0b2837f0d520db40f185e9033205fc32280ba80df08e40058a6318020934a13883d10ee1f344228839042640d4396919905962fd41c0864d0e1e3ce457a811522d6042c99f8755028617ac2b8806f01c208f49ad80bb01da036c3d5834d0af509360058c01206a39dc243936715e908e60058c0283fb04aca2941f9965e0cfc3b941f38bca34e2054c5650a9202a20f2c2470a35076e27791ee83b31204a1341d5a896182485741d1849a1a82044c0b704fd00ce5478a7d00662a2a030c0610111073e02480bf1f1504960fe80c38eee12c2029d16100a63e6c7b39063210641c40728e9680a74ebc7bd91350ece014c88e40ad9002180204bce7717d6304a027c32d04bd013616580c3074d002600484db24be39da004c04d09b600240e780ac801307440268009012e153437a802503e607ac0fb804f01221704092880d03b20ada0e8c009012e1bd401281d101ae03642d5804e83a301340e78009012e153401281d105c1013600480970dea456402684db015b497c178405d84c209a402e80ac809b002404b86f503be0c4404b80090a9a1ba437784db004a4c64417804d00aa074631683a6809b16942a687170c0a013414d41cf8012025c2a686ef09b600946df93ad0b4a4c64305829b0572076a04bc0090c7e025a082cb07020a120c2438d5a807b00f41ac41cd807a09ba0ddc03d235903b601e80ec834300f49b8417f807a4baa0bec03d03c903ee01e874c81b700f43c740bb807a211a04bc4e1004a4b1c06d80fb17ca056c26d84e1258e4cec6c492e52716002431e802525e60fb435985ad012e02ec1f140fb801218cc005925f09b603ec0be80db09c24b1c2fb802502fe07440e68125016a16ac0ec823904bd05fe40192f306264e7c55d81cf094105f606d80090c5a136c012925f263247f418480950c9e09a40e982831915036e27092c7001218cc07d84db24be077c8ae800b06220ccc2fb863301b503ee27081a081ef0fd42fc40db98ee202c1b44099813206ea004d20500120094765844100d50026765800901ee04ac06d40f78a9201ac2c084e106e90026004831d03aa0494272812b062a4904364806a8013009400481f303d602eca02809103aa16ac07b80610825002600480490639002601280fb08420dbc00481d10639056e05a85aa81f700740ad831d017e0eba028c6df0b1a12b2019ca39090e083c0198051107a360426180fb1522497c0b284c7150a2a2435a851881f736042618651098a2a140b28a89034e1752028c64d067a050c39784870efe1f3443b817f06522ad403682370ade099c53140338c9a0cf40a1872f090e083c54082bd05a61dfc3e688770a3e05f43aa832901f62ad402880330bf614dc31181f910dd0b4e5408487107a0ba215ec33d090e447c5428165026e0af454484c5247620f43e6887706350af619e8487223e059454281a709aa0b4c25e8c43057a107454383e924750b4e3608a7f06ce3cfa15ec487223e059426a81a7097a310c20e8a870a2a4d2c36d8b45104d07c63348748830f11246d8403d89d2139c2768d75007a13440c3403da88200f427684e7077635b42468454807b00f40c3c4e709da35b201ed447030e00f42288449089e12e425d871103e21e24a20418789ce13b46b683fb007a1124227944109da13a42738d7513d60fdc169818705790b4e01e854b0f05061e27384ed288213a46ba83f313d60f142424043857a512c0f6403d877a00f4021803705a60c7c2a183b30ff61e940c342d388ae0c7c73983e71cf900f61de803d08ae0b4c18f4043877a00f422b831f00860b4e7058efd1de220c41fe8ee2808710a41de845705a63d0c739804307920fe2169c2d308ba39b41eb8dd088bb115c18f804307ce37d41eb8f3a85a7115c18f82d31bea39f4021845d07b23d22169c31f0a860b4a214c31f0a860ef401e84571c363854169c2d309990fe61fe8f1e87cf150c25784cc87934fc4a1f43bd807a115c20383f91c36382c707943f0ffa1fc43cb8dfe877713b42739441085235b201ec457007a0f9c1ea83c907ae3bf476e8ef715a6378201ec3bd094e0c7c01e8457077611b478a43bb8a86201c01e91d70fe21fdc3a1883507763c1c1fc84cd1e1d0ef6253803d08ae0f9c1ea83d71e263d246f891d723560ef21f3c4ed09d2139c6ba83e72881129e18f8543100e00f422b83cb079236ec25387f71e923c8c41a84cd07f23d02253c31f0a86201c01e84571b7611743fb8f3b1e3620d426683f91e6d117627584e708b911b66dd91ab077511762368dba863f0c7c7a5845789da139c005805719350f9e90d8d6c863f3a0c1f38e1d063e3c0a1dec4ed09d60ef21f3cf0307ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1e07380a7000d039e39e81e4800f1cf400340a7881216140128057079616341ea854b014e4cc431f80e713fa1484188844902720dec0058b150391039e02b84050b0a16342d780a70c7e0d8c073800b037d039e1ec81df0b1a15bc005800f02ca2c5412981bd1e9e36e41fb817708d609c42308b10814f009402b808f0b8212d202fcc4903c2316407381af00be121c582821b09020bfc628405f83c2017c9b38b0480bf31640c28c610316194441d8787107a21dc3bf81e101ce06bc3948a75042625444a680a7185a04fc611864d0fa20cf4077805e83c331640c5818518c201bc02b8dc10016062c0c28c6118b225444a685dd012e30b20e1c2750541062e0c5806e81cf039c6478c3881cf0504073818b9726048e26e80bf1549039e1c68141052606146308c5912a225340a38c1301ce2b5461640e7871a0504012812301ce4932091c49d03164a1406c840301ae048a0c5c5e109e6178c218418581ba01ba034c207098e37f202ac055030a1df202ac1e103860e6401280b900aa01a49fd4055838617c40c58287027a0f1c02a871483c3070c04385f083174fec1cc418585263592034c39900d21df417a92ec80d320441cc805717d64bb438c806909960ac46aa833b1a3501a6102926105ee35540c58d3080ab061418a8307063a070c2f892ed0732015c097860f0c26040402a82bf08be4fa202ac0570e7e015403482c10f86097a0c2d1fb26ce04720c0c05700fa06140c0859d04420c6a0e0c4050acd02b622c80ad14bd06ee54a8cd905d62aba0cec1990d5206ea0a0c00b001d03e684892952285035634d81ae813315048a5405f867a080a007ccb90696329c02f816523f6325400780d5197e03e463f833919162c64187849d013103e606a8cbf00be059403791fb069603e206ac05f02ca01bc8fd8c95001e0d2c19f814106762c6463f824105aa054a02fc05f1519026642e80d5064d017e02f83711631017e653806f02c6017c096865480bf329c04c84cb098e330465a819d192a017c007419d8132132c9dc8cc0813302640ce8c95191e02640ce8c95197e25d44b88395072e4ee40f387090e0e33043818c8915b60d7463f82fd0fa106761c7800e8133058c10481b300de25d44b881c1197e067441d88450f0e1fb41068c95277233040538c89027e02620e0cca700de04b62c6888681f319749728c8a81331ea463f405f89a20d2c01286b500be32fc1a6823c80bf1ad41c6806f067631fc645863f04ca1ae497a92e301321bda007c0f9071a04b40b284c7196a132c6608ca7098601bc01281e1001e10ac297805f038212349ab8c8104e6036a007ccbf08fe003c32a4141871a322a096cca7001233042628cb50c2e370c0048cc1036601bc01281d3151a04b458c8141197e126429791ef0906310c65741419632325c0a08f470a5d003e261852f03f20b34240812b195e329c0b2824d001d078e26f806e81f303e40f18ca706de19520f1c0f908fe01bc0f1808700a1078e07c8ca70caa11fc31c847881f30e34797806f00be03e463f88a70482322a07ccf2f247620f4297805f068e1f3441181e316322a3417580f9195e124465340f9a5fa157407c83ce83c73cbc91d883d0efe14bc3e6805f00de0d2c012851f0f5201b465f81e304ce08dc9a88493195d017e1c6805f191200241b38cc086e3329c1b7d33100dd079620c869c814f132c38180a723b106e66479367037106b618180a31c8e079402481ad1cb60eda1abc8810a5d040e0118102857b021c037402d805a090c23441518dde0af2044c5c5011104c6009813081e70544079423d8c6208f2187c49d2655083610684c8861b202c1b842af8a724f520ffcc9903fd08ae115830e839b17b40e6429d80460e7211cc025055d064e186819283df00942af41af98b640d40d78b9503de318c3de8239185e317c53b86a903320db49368d9b014216bc93f8ce48473195c952942082f74cec9dd86650cc205ea0f7cc4b01ba40d20d7cc5f14ee4c140d4c0bf083d039e18180e6823b0c7400a931e813710246664005800a50541c48c8b002a026c269826d024e359204dc0050712322c037834b002a0c54080879504da11a4132824306ad0016645834b002a009404d83110c5a1ba400281ae8137026c037829d00d5026e645806f06960054012812108161e5423485a50486167404d81a903de3f7408e8238802b012420f8014851f2e245c982f714a107b65348c2905ee30b20dcc4750372195a00cc22705b90056023806f04be08dc134856f002a322c19182410346163456c8693025e0ca200ac12f008e01bc1348c8f002a4ee403583890272513200ac015191e01bc023826910160f2c0058047009236e458a8052802b011c03782690b1a0e5c39d8013008e01bc12f82690aca096c1ca82cf03ce004c023806f04be09a42b2825b0032005424281ed05062b9c0e941ed851e14940f6871486d30f2c0294359984a0e84245434d8e72156c02a4349a2c615f48d3429b85361e620d1c00b034629f2194c00b22e22c62191c00b10590c7e1d2865082b700940ad431b85ce0b1a17fc13307550b4e0b99384829305242bc42bd83ea001215cc57f00362f4214ec0250ab60a74220858306910a6e32386a30c361c9405d8e70807f0f5414d80d507960dac81f8f6101b600fc820935d27c9) (ReplayFast.packedGroup 6 0x11a438584f30326127c192409f813e063c18e409f804e01bc04f854b0d1a18a4026839b058202a4370409f80de027c1ea84f31ae60b7c37080bd03a1009e64780270c060c62013cc8f002a0c542a58629004e07bc093801085371fcc52840f785664d9c3e94023802a0f0401180f68533086c04391c4851b0b5c1dc421184222972145d3af20310096012844484ff00941454181804a0602139c02507dd040e0128102805b0094016426f804a12d20d6c025035909b6012835883b700940ed4043804a010a08fc025023d016e012805a83a700940e94255804a1672126c025082108fe01284f0832700940c9423d804a121211ac025086502e601280b8844b00943154221804a11c210cc0250531083601282ac840f009429e4203804a118a058c025016107fe01293b483fb00941f1414f804a053a0fdc02506c107060e08c570bfa31520fcc3d50641029699a84be804f009c2b280a4804f009c20a41758b620a6a06ac17501a907c664f8487162107962e987b680770bb41168ea100763f520f0d033252a42b204cc5450131077e1e3846509e9075e203927283ab114c00841c98b922c6a0e0c4a3279617f42638b9680f301e440141bf8cb607520c1c5ef00bd02963438629014a0b941464125830604920ddc01507e906e602b84fc834f499c985926080f301e415d418d841207220bdc1bb19a6207c0dd8d36822f002c077c00f18de09440f882ef16161ea46324037806e00941ec83d50322045c024817b016e0fbc077818582660042077c17b07aa0f6401b81170796152c2b7858d0b0a064402483fd004a479c30c8407016e10e427f814f07de36f41008477030a33f455980ef1539061601282f30b3905ee1ea83d9006e064408b812b0e0a1b7c97792f104be0d2c1788d730231045e1ea83d90796045c36f80a700a5045e02b83d907aa0da201bc3d907960f5401b81170b1a1b7c02b8052822f0f542978117034e00dc1e583d900a500de1ec83d5031a163401b81850dbe015c14993af02f500de1ea83d9031a163436f8057006d06361ec83d50a5e045c0d3818d006f3d9c8318037210506361ea852f022e06340d3c0a7233d06361ea83d9252a05ec7bd4185a52a3dea0bdc035001644d4877840707fa44c41bb9126806f14fc01b800b0766101c1fe87f520fe41e442f90550b26110a08bc3d507b205ec1ec83d50a96097c64c8ddf084a1b7c0ff833500ae0c0c0fb82c1022e0b220bdc17b04be0d5a0bdc1a5047606e2079c449274503be325867e81cf05c406d409f883e01ba046c00b0b3d01a6005841a806315249b486fe804f197412a400380be05040018d51004e4ee46ca4027804e364c0018d51034e2f7c5018a0500622d746c687a9011a345c09f8d408063000c9b38d50804f000c6478d508007009c001838d158a2d7417d809f27f5009e00184df01cd000e0018d7f004e364c0df87eb1082363424081d6804f137c0138d93004a063439c8030804f2d740018d7f034e2f7c39881bf0fd221dca15856f01e5000e0d38bdf00062d740138d93037e1fac4208069032e3632034c0271b2606fc3f487cd0fd6000c1be8d9516ba2b140d38bdf040a03bc0bd8d17028606140be40278cb601a46ca8739004e0a7c3198583038101a6362818c8007000c034818d9b1a36540d3814717bd01a624b858d0b71000e56281a717be08146c98731037e1fac42088130006079c6c6849500d2361c0a384fb1b2a130c35a81df097d01a60348d8c8007364c0df87eb034e2f7c0c68d8d0006051c6ca40039b261cc44208d8d092a204c56281a717be08140348d8709f6130c2e681df002a000a034c841034e01a45ef418d82aa1254043818c837f1cc41c68ac5034e2f7c102936107264c1c0df8d94834f47ec6a88ac50352506205ac64d067a1a0a046c00b15a9000e6c68025081a07846ca808d042e02d40d383ad086a000a0f0c6b5054e4be415481e700fa13fa0efcac51ade032c9118155004a0f7c1f8841725860ed4105822508f61c2440d81e1010607f41ee8bdf07f6162c0ef41e1a8fa10d425b815508f61c44384822507e6488c012840104da01f4179823f07ba2f7c1fd81df8b1e132c2918d9483af0ba46c641c9863e071a0dfc13d0f7106f62c6860c831716341bc417b82f60502018c633053e00c43a9417b82f64ee46a8417b82f6350426d8bdf071a0044137800b194e0d940d986c502c604743198d93067e40f402b85bb219106160c28ac481e71fa43e687eb158a08441be838d01de03cc68b818502fa05146bf8235260d06160658d6e81e71fa43e6929b267d03be0cc819b1a82361c217944f09ee345a073c38d04fd027e012833f00be364c85492e308de09e421b408f94a229cc2658a788103094c3a2855280631acc3588437006101de095821701e6075c040838680bb015c03b4007872a323c9dc81eb0436015c36f800700ba01fc10c81e7004a101420483fb06b627f40fd80e680bb009402e80570dbe001c202845b08aa18249dc854d014e5054a1e81e703d600344fe808500fe09843c983970e12027c1db405d80ae1b7c0f593b901de029c2a6808f054a003439e8e3f00b903be02b821b08f201aa003c057277203bc003806b014e09a2077cfdd04361c148f391b9001a0ada073c00b099e200c12b40079fba4c6c00385c500a1)) (q (ReplayFast.packedGroup 6 0x54c05c93b6806300c47ad40b5986e38ec05a8123186502d671d8005058202d4135842d1c76037461940b59c7609d4054409b899616cc05a8ce501e215b2049c2691101020e0fa86290e7d00f66478397080e47ec09280490182020c38381290e761c8c099868b021e00f4050800b001e059413882570a22078414a8e4903e2225417781a703361892041d1fb26ce030a01ec06f23f600f497792f10126123c1af403d863a0e5c3838407007a026c1f582cf262a4bbc03d826907aa020a04dc0d3072e0e5438481e706be12a4255825f0a3a2b6c12d403d8d6e1cec04d403982361d5c0aa8a49000a00e40ce8aed033e28d40398beb149e0b1451f4039823600e45278179148500e65268a4b14820674576803d148e28d41b9800b147200e4283875715fa28f4120894b02ae1f6208dc11b1485067e01e8a47033a28d42638a488237002c51c819f0236293c5248a4b001628e40cf92a51476175c1c1803d148e1a9c0ce8a4b0e6628d49e393ef1072107405d81b1191e29320d8c64d0c9628f454d8a44833f067451a8253147e05e4527819d146a292c06f8a4882f3002c06e8a38807b05e4524819f0396293c3ab8a4b033a28d43a280df147e1b040d8835f06ba370442084cb0e4e28ec2eb842f147a02a46478a4d0c9a00f40e686cf1c9615bc41041cd8396293c521819d146a132c26887e081bf370441d88610f0e20e43eb84cb0d520db46e2814b01be47b20e5c6b509ae331c3ab819f833e293c06e8a42833f29240ce8745146a35e42828a3e833b002c0d48a3882f3002c51c411b8d6e2cf2078c6490c8e1eda038c0711f4d02d63eb873323b21aa46e2948b03420db4672862123da17ec0f240718c9a0e04930883b10c220f443b87cd0efe20e43998487067a1d54a3992a7016a2ad42fd80f100e215cc1f087ad0f561de442d87c50236188c18081cd291505b684193af226905360638068821708140ce40d181a20a240bc40fba876009204cc3d7000a031c04c800b045e1e8442d879d0e8e4a5407c8677226503e607c867522fe321207cc3d7000a03e42f784f90cfa44da063c06d03a24a5403681d1018e0f341ec90412092155c2f782ae818f01b40e88005252a412a062c00b0bee42a46454025804a0e5a048c095016e02441784041815201049dc801081071154304821b03f2074c1208283066101f60ed920e808305b40c48263048a090c10640258e1207f2010c2f700bd0066035936701520ffc002802702c601f40cf8019023e009412a826b04ea0a3c0758021064e01049c1821108ce0afa020c06d01b608c40e8402180fa020c05483ff00d6067c10c8201004a03ac12a9367023e0a3c00c8275079a01b4002816304b21c34a1885510042036c0e58695076100860858151000a009c38092bb27060bdc537802103da24f44a08c1b0c9607640a688751f7a066441c80fb0196031406383e5077e01043ff419f88fa09dc113414786e6017c39384cb05ee37040a38701107621840cf86e314e21aa421781ec81c3017c0e080e084370f5436f42118ac233942ef41efa13606220f1c00b00d617da0ebc3fd03ad07569ef8dbd1b6208d426c83c325f2057a0e8c06907b2072e03490d3000a43542f7903f0016382486983cd0f4e43320ddd24b004d064e246827e80e700140394169892a0a62018c54b0061040e00b810282ab01ac1944131803a04c20a8c027284102060b1808080730dcc01c411586fe0452030c24300c104b6132806e82330a140fd406b80d64b5c037406b80de01ac1ea812d023233fa096c12d00de01ac1ea800515960d2c00581f702aa0b84171825d032205a4995859906d104b61ea806b00de086c9bf40ed80163242035c0ed07aa01aa076cc8b057a0a1a035c06f05e2322c1a582e304ba06440b482650346002c0f1800515b210fc19d932b1919006e09c804a801b006c2bf82110571001e6478c8c800b064c076800d00ae170403580071916092c112800480d7064c02b834b025a03b4006849b0b3605440354193801a03b49988057071204b40c98ad919160c8c19487a9034642a497185a503a5064e0c9800b00ae47ec0b2800708fe003c00680ed266204b42d78c6f07a603bc0e3813f14fe0bbc0b04193801a03b49988057282a04b41ca806b03d6088a096c0ed025a003602b800b001e01bc6b28a85194a323c1778ca90416219463c87a90f6a021c9548fdd050e0032002c06f08e601ac00380050599063ea1d81ba82bf196c0ff40e18016109c9d790890bde421a06ccae7081e07ea054c0d901520364013806f035e22cc609838d072e4ee48fd936701c249ec047805f0e121c1c52886d10396121c23a8adb031a0d12070ca79277229aa06ccc1114ca009c0d78c1326ce1b448ea88390fae06d433393b9027e0e5c8fd83950f960d143848b8303d21aa40cc836d25d20d3a054c2ef00bd019616892a0804f057c01386390cb1009e013869b093e02a46478afd005601bc01384230fde473c02f8315063a0bf4087801502020d242be8795078209ac13c827500ca07b438a939f0216145c1268c1f03ba06a435485d10536023408a8e6701c2023a054c06f004e473c23e82e301b2027e18a81bb0639009e03784b3004e027c0808311002a01bc647827704ea06ec098939f0aaa107c05482d90452101c0ea40a984f2) (ReplayFast.packedGroup 6 0x6c94a800d07ae0f64443800b079a016415d818b1ac9006689983e509f1003618e861907ae01b4006808726ce0064002805f004e02a40a680b9016a00c4a3b828f028e1fba006c29307b24a5418e83d7003601f41e68059001a022420f8397072a101c1fe831303721c2438381e7097e182c08684550715022600d806d029a1224555808905ee359a044c21f07ae001464e81c5020a077404287830c7e02c40ac80d1036e193c16280b704f607ca006c3d907ae0a4c94a807d079a01646dc800d00cd01660029133202a44741f280ae801b006c1eb8005193a021407d821d07b20c741e68db921520e7c12480a30f0618fc31781fb0112193c02c86cb001a041a03ec01b07ae001464e83d9010a0c74443805d191e419c8f783cd014206fc0af92f900fa1424006c4c3001902861ec831d00360f5c1498005193a18a48f7805d110e14d494a806d029a107c05b840707fa193c0f780eb04ae0b4c80b407185b60924044820680470a34148400d801a2a7407480ad058a05ea00dc0a9018201c400d800500560b041cb81a5026209dc16c8709076e008c025401b8182323c05e81af00e2006c0d480ee80e3006c060800b23f6059200dc0dd00e229e40058c0700be317400280c1017a31341778073191e00ac16081af003609dc0da8c27072e04c438483b680e302f48c580c100be01c453980a101be29a495280a88143002c531407180de02f48c580050182037402f802701520bbc0d792a50142132c06f807118320b041cb813104ee1c243b582c8814302a40028c410196028413582c081434a94615850306da311c0d9918b254204543ee81110f1607048ec80a1083d04460a1814518421f04627410f8246221a060c10f016a037402f8027004251dc06086f30eb103be5c881b5170903769dc805f016a01bc17b80dd14d902fe09e81ec817b2c0c02f8afd017a2b740058af501024a9457d812501be4ee458440bd8352002c57a409b9916020605e80810136050205ec06b01034d9c0548081013700e4177807281034ee40398039019200145be8c8f072e06a420f870915de02f407d8b3706822dd426580b7017a2dec0c98b671b3e187c0c68b6f03ae2d0a03bc52f02e20532039c0730102044403b40818102026c0778ce68137323c04d8073825202a40408ce100e6323c0958005058209f49b38b27027e0e5466581e7067a031c57381328103044404080be825733e4040c0ef01010446088849904150446054858d10ba082a05fc38d1539020605f812a80e704e4040936700e62cb4088809b164d04465949347285a2c9c10080df15c101ce9548b2700e6026a040c08102224ee467d4111991e026e04d80ef0255020600591fb010204440a88bb88223058c647807718da082c088850f072e107c38480b7017a064a088c0770272054c67c836d03321c9c35480a9000a107c16080bd04d603ec1a88ccb02221f6a0a9ccf702a3323c03b41398272336c07780bf19ad04e6647817a825701dc68040ef84160014a0740bf813601dc074409b80ee4ee404d93671659026e054809b00ee4ee400287a919a2054c054409ba77201dc0058c7280ef026c03b800b14f501de04d8aa102722a5c03b8039067e121c88f81a914a901de04d80a901de295405f807681df026c550812b01de04e609c9367007104e639481a914aa02a40958005032e121c41e8397083e0444a1d8709017a07f4549412b8412085452a91fb152d026e04d800502563274645412ba3f6026e04d8bbd02562eec1098151107204e42f785eb02c205a45d6936715c201c409f8baa82d31ca435482a3034105865dd81390ade04ac41f8151041620e440780050152130c2628bb71762499c1ef840d035602dc3278268827304ac41f8151041620f443b81610e520014054861926ce0c745708139090e2ad407d8baa82c305849b38ae082c320f443b8729000a02a43408bab02a7107c05e80fa82a32eec05491d503b22b840b48bb4825720045dd409b8136084c077c0a9191633f42658005058a05ec16481ad066e06d43ab9331260d026e00582130d8a02a49b3812b04a2003c58580ef12b2065c243813f107220ec63381610f0e218404d412b81520e540f38397000a1c1c9b384cb04261ca43628385058a20f40958151163d04ae054839503ce0e5c38480052876107c05e81fd0e0e4d9c109812b02a604440a88cc482a702a41ca81e7072e00143838cdb02a30c5c1ae8ae7061206e4099c1d304d104ae28781930a6104a60058c6c824b084c1078038812b0254078c1a50151025620f8015012a03c412a8181029e1c140b540f1802a049404a812301e2163c0c3856304422c0401b40f1802a001405a931f27e6101c078844b0fdd049609280bf0dbd049600282c90dbd048e2c6802681cf05dc073411f84aa0642070cc83163a32f40da8cc280130024405806e80130054004800526ce107c8fd928107aa202c9dc8397072a1c1c0f381e903d6038422682b500b5038625e80e08013202c0c280a9000a2fac05a802102a22bf45398a691e7e0d943b6800914a1046e1a5806b0016189c016824701dd001e1ed80068127024c1208266821f06a403740b9817202d4078c5f305ee1bca05cc12b042e02e41eb811f24520af2060c151090e2bf2018d1f3058209e411c927d006207241a940b98016))) (q (q (ReplayFast.packedGroup 6 0x37c780808f14d20b1453940e380ae01b2049c2610035000e046800280db031c026806d04d2060a038c2cb00e10206165808080e7024c03940df838601ca018c03100e502a616580a881bb0a3403940db859603da06cc1df00e5035e165817a805b00b403940d5826201ca069c45f00e5000600084c0815b0b2c05640d185960a42067c56900e503361658da481970b3c03940c3859603a2060c7c300e502fe0d28072817b00041b540b7a15201ca058c34300e502be1658c8a81570b2c19b40a785964c1a050c2cb0ead027616593d281370b2c67e409990ca01ca046c00124ad022e6b9807281130ee40394087a5ca01ca041c2e300e501f6140807280f3035c03940778002410203ac001207d01b6000904880d3090c039406385ae01ca02fc001210101760008ff080a7000483140518002410a026c0012095012e0009038809300047b34041800241fa01fc001210900d6000904c805f00047fa40198002420a009c2e100e50046000808d02ee4152006c07701b5000600280010036004c004801500de003400880b704e60612008c00d00260024000801b002a02a403782c304ee09cc99580108027004c1894001800a0034005801900024a547bf854100c61e7c42f808d00160ff42038f791df63df200cc00500320f2c0264019809a0f540068dc7001608b43d187f90002048c2c580530f2e3dfc7aa802f1f02006400a808d0592022c03588031eda2c5422880b101390066009804d000200347b783d5001600648f28f5c805f000400680131ede371c03485fb28850006002802f000200d4006800b001209a411687a30eb64a540b690d5265a0f2c890403d991609040f1402f801a09a402483cb0002010401e838d005e0b2c94a803f006a3e843cf87bb0f461d6c006829700a60be499680e51f990126020800d04be00bc120800d04be08dc13481550346048c56c8fa7064500be006825f04d200fc02080010026322c01e8395072e020401781e90e1205dc19993b300a50106164800d00260c5412f800128760b04020824303be08f403d4041809a0f2c000803f05920134009831502460124a1d854b006e101c07b822103fe4b1c079403f80120006405803f008200d4005822d0f461d6c3bc800100e90106073816f0a5d00fe405803f006a0034005822d0f461d6c145929500324f941e59010807f0034294402f801a10fa00fd3670035007606480cd0155005e99581370439004e00e801b002e004c00683d50dbe064418880050246063c5f5842502621c5200ec0170016004c006825f048a09041ea801d0622182c2a580a7032207ec0259467282e4e7c01f801f191e057458a8036803f0f54005800d00a217da00ec005002e004c006825f048a00742c5804a803b0c7400f806b0026003412f8241273e005c18e801f07aa002c00e8c8f007a057458a8368803b004c006825f0482002c0ca822f0f42216c00b831d003e048c2fb801c803f004c006825f048600140c74017802e013400d8013001a12b40c893670a4e0c4405a80d5051e00841b280bf0ea1005e026800500de004c0268009063a182c02e801b005e06a4006805f00160b245f59417002e007c12c8513093e126c9d7814907fa0104213402f863a093c00282c9058209e41a9826f0c8200ba02ec01b001a0a1c005843d05ba15343208b1b005e0b245fe404d801a09a2025c30b03f6013414186852565007638a85f501ea4ebc02e4013802647ec0d48c8a802702a4005800d04d2007418883d5002602049d780188027003400e831104d20f540c8825f0aca182c2a581fb014e002c02593b304b60a74009801f04560c5c0698297024617da025cc8b001a0074188826907aa064412f860b009500760368163013601b418e800d04d2097c2b2807d000a096c00e807880fb0c740978163001a097c01d80052876026a036c31d001a09a412f856500da323c03e825b003a045c0028079820201e203ec00b063a01b400293b9001a097c13482fd027e091c0c7803d001e0594040843f18de0f4c06780ec80db0c74080800d04d2097c2b2806d04b600740028c8b00f30b042c5807182120364356406d863a003412f8247000a063c645405da1aa224c86b404b865609240068671009600ec05b82c7043a0b9a02cc1230849010e2a581231eb5006600c80691ef605cc7ae403b865a07f200cd1d122f9003600c806b001a060400cc00500b2002c007800d0012006c023807f252a00649dc91fb007a00ec09d80fd07b20f3403c83e4807701b494a81d1000a002c007800d047a0ea413883d90a6a00ec21387a10f3a1144223885b0e8e03e48a0912d0132038a00cc01b00fe0164006801900ba024411e4019a52a002c02c801b001a011c036807103a208ec12e803b079a1e743a380c5000a0024005801b0cd23aec23c81bd23de00640ea8043057501c694a801b00b20034004806d07b2217406281d080bb056c06140598036015c64e929500fe00340048293008e008c1ec83cd0a6a08bc3ce874700b204ec0818067223a0f946ed913280b308f405b841e8047015c64e80090246221c02e8c8f08e606f483391ef04c204ec94b8f8b010601c407f82c106ba008a006c00d00d6006c0429295001a0f5c00283d900fa002c1cf83cd00b22c542bb88030bfe046c6dc8783022e092c08c856880fb) (ReplayFast.packedGroup 5 0x2bc0f1803d025a055c04381f700f20cbc327804e80130f5400140078246000e002806d00020314087800b000e02dc0014007800202ba001c007000300041ec80010022161400180092772152c1ea812300ae0e5c20f839505821c1c03d81e703d618bc04492250102029405e8dbd02ba036c01b401180060004004804301e1002618e80030002015c00491fb0b0a162c9b3825f002a0b0408e943b062a03ec09380710181002600f800380060f64000400380ae0b04001800102460a4c20f943b07aa002400b801b0042005464e8023013602840568011067a02ac0d6823f01ae0274066836d0b22012400c919300a5008e00a825f01820364093807a8043000c00080170a96006c12f83d500ae0084160401780020f5402b82c1063a005c12f8094802f0c5402b943b013e0c7400083d5083e0b0400181cf002e018400d400980020f5402b82c100060a4c0a6804d00ea0024297853f0a96006c12f8021002a0c4464e88730096061c3f88051102e14341e5807680430c4c05e860b004d002603a87370041000e8f580010246015c2958121025e0b04a1d8009023e053c38285010046000c12f402380b202a404b858f01aa1c52010c63b009a00d436c93bf0a160d52001c0a70181000600091fb0006323c00040038006008c02383d70002015c0c0801b072e4ee420f807f037250ec38487070406049c014806700b6010413681888007000402b802100460f5c18e93670626182c64782c1072e0114015870901f61f3c39080670005008e134801f00010086000805700424d9c04982c1004600ac03f8085062650ec01287cf01a1008e13480a90043000406580bf00c64d9c02b82ab0f06022400d4001804200040178009002a024c34f8023003500be010809300ae0b04000943b063a0c4c2a7801b0c5250bc0dc807f0f9e037418280d0804f028406e4021800200840c08269004d00860dd800180ae038c010802f001200c405480a101360cfc19e800104d202ac18881b9232e049c066808d1aa100be07180210062024c054805704d20f5c042831d0142026c19f833d0156028c06b802f011a017402f8ab902ce19ec3378055059202cc01d831280ab03241c18aed015a06640be80a70fba18fc0618065021500be0b9867d005d00c601092d70151008607180570062002400a80210126006c05b8073193a2aac24482f7011a0f3402a813b020608ca02ac057003601a400a8127047a034c04880b08063038c010801b016e015407180210126006c0398057016e12241e683d7011a0c7404287830c5e0374067815902090086071805725ae02d405c802107220a3c3808a750062)) (q (ReplayFast.packedGroup 3 0xe540f48c8f000a00cc18680208027003c0058003003600a41cb870b072a07ac0f48c8f23f6001418e801905de005498f8127004202640098083005e197c03e87148067003c01b808c80370f5409a801a8063323c001400f8016003a00cc01926f21b6401f40038006009a000c00101c100be000811a805b0004035402b800200ca014c0010dbd003e000800e804f0004037402580020592011c0011c9100860008b14803f000445d4017800222da008c001152100360008a8a801300045474007800229fa001c00100d600040018009000e0554057834b0022031c002800d1aca0054093802d011610fa008c0010696) (q (ReplayFast.packedGroup 2 0x2c0008031005602642eb8383007200340048487024a1ccc00b801f23f64ee409f80250022001c011819709961aa40cc81c7074620e441d80bb24d616cc3c386450c9219b40a5817f02ea044c3af801c800300b4005800f00064ee4647801b00520014009800105de0262002c0030016006c01483970e12) (ReplayFast.packedGroup 0 0xb40138003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30366 : (runProg 6 (evenMask 217) (s30366,get4 s30366 0) p30366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h88 h90 h92 h94 h98 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R (R Z7108 u92 92) u98 98),(R u1 Z3 1)⟩,⟨Z758,(R (R Z4660 u42 42) u112 112),Z758,Z758⟩,⟨(R u102 Z1959 102),(R (R Z5204 u20 20) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2930 49),(R Z6036 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z181,Z3868,(R Z7284 u82 82),Z181⟩,⟨Z1063,(R Z4788 u72 72),Z1063,Z1063⟩,⟨Z2248,Z5350,Z2248,Z2248⟩,⟨Z3093,(R Z6230 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R Z7707 u94 94),(R u65 Z440 65)⟩,⟨(R Z1260 u26 26),(R Z4931 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2510 49),Z5508,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3229 u94 94),(R Z6566 u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z593,Z4320,Z593,Z593⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5057 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2681 100),(R Z5841 u42 42),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3437,(R Z6847 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,Z7164,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4708,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2096,(R (R Z5243 u20 20) u112 112),Z2096,Z2096⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6102 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z247,(R Z3946 u42 42),(R (R Z7423 u92 92) u94 94),Z247⟩,⟨Z1083,(R Z4811 u72 72),Z1083,Z1083⟩,⟨(R Z2291 u112 112),(R Z5397 u42 42),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3124,Z6338,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z488 90),(R Z4164 u42 42),(R Z7739 u98 98),(R u90 Z488 90)⟩,⟨Z1343,Z4955,Z1343,Z1343⟩,⟨(R u113 Z2532 113),(R Z5643 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),Z6616,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4368,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5083,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R Z5858 u112 112),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3493,(R Z6915 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R (R Z7229 u82 82) u92 92),(R u1 Z44 1)⟩,⟨Z948,(R Z4740 u72 72),Z948,Z948⟩,⟨Z2165,(R (R (R Z5288 u20 20) u103 103) u112 112),Z2165,Z2165⟩,⟨(R u90 Z3011 90),Z6168,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3992 u72 72),(R (R (R Z7633 u92 92) u94 94) u98 98),(R Z294 u72 72)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4884 u42 42) u72 72),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2347,(R Z5416 u120 120),Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z6472 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4211 u20 20),(R Z7767 u98 98),(R u15 Z517 15)⟩,⟨(R (R Z1415 u20 20) u26 26),Z4996,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2548 49),(R (R Z5690 u42 42) u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,Z6691,Z3317,Z3317⟩⟩,⟨⟨Z690,Z4492,Z690,Z690⟩,⟨(R Z1789 u36 36),(R Z5120 u42 42),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2787 102),(R Z5915 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3555,(R Z6983 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R Z7251 u82 82) u98 98),(R u65 Z126 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4767 u72 72),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2192,(R (R Z5311 u20 20) u120 120),Z2192,Z2192⟩,⟨(R u127 Z3057 127),(R Z6200 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4044 u72 72),(R Z7679 u92 92),(R u24 Z359 24)⟩,⟨(R Z1179 u88 88),Z4906,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2394 102),(R Z5460 u112 112),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3199,(R Z6538 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z562,Z4270,Z562,Z562⟩,⟨Z1499,(R Z5041 u42 42),Z1499,Z1499⟩,⟨(R u113 Z2622 113),(R (R Z5747 u112 112) u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,(R (R Z6752 u82 82) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z723 u94 94),Z4546,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1885,(R Z5176 u42 42),Z1885,Z1885⟩,⟨(R u127 Z2847 127),(R Z5991 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3602,Z7029,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7120 u94 94),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R Z4668 u42 42),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5209 u20 20),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6062 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3876,(R Z7288 u82 82),(R Z188 u72 72)⟩,⟨Z1070,(R Z4794 u72 72),Z1070,Z1070⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5360 u120 120),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3100,(R Z6248 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z449 65),(R Z4112 u120 120),(R Z7721 u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1267 90),(R Z4936 u20 20),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2515 49),Z5596,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z6572,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z606,Z4328,Z606,Z606⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5062 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2688,(R Z5845 u42 42),Z2688,Z2688⟩,⟨Z3454,(R Z6891 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R Z7184 u82 82),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4720 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2110,(R Z5247 u20 20),Z2110,Z2110⟩,⟨(R u90 Z2995 90),(R Z6122 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z269 u38 38),Z3970,(R Z7442 u94 94),(R Z269 u38 38)⟩,⟨(R u24 Z1087 24),(R (R Z4835 u72 72) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2302,(R Z5401 u42 42),Z2302,Z2302⟩,⟨(R u63 Z3128 63),(R Z6410 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z496,(R Z4176 u112 112),(R Z7746 u98 98),Z496⟩,⟨Z1366,(R Z4963 u120 120),Z1366,Z1366⟩,⟨(R u113 Z2536 113),(R Z5649 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6628,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4440 u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5087,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z5863 u112 112) u120 120),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3500,Z6930,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R (R Z7235 u82 82) u92 92),(R u65 Z66 65)⟩,⟨Z952,(R (R Z4747 u72 72) u112 112),Z952,Z952⟩,⟨Z2172,(R (R (R Z5295 u20 20) u42 42) u120 120),Z2172,Z2172⟩,⟨(R u63 Z3023 63),(R Z6176 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4004 u72 72),(R (R Z7641 u92 92) u94 94),(R u15 Z308 15)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z4888 u42 42) u72 72),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2358,(R Z5436 u42 42),Z2358,Z2358⟩,⟨Z3183,(R Z6492 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z525 15),(R Z4236 u20 20),Z7846,(R u15 Z525 15)⟩,⟨Z1452,Z5006,Z1452,Z1452⟩,⟨(R u113 Z2568 113),(R (R Z5729 u103 103) u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3323,Z6703,Z3323,Z3323⟩⟩,⟨⟨Z694,(R Z4502 u120 120),Z694,Z694⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5127,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2797,Z5956,Z2797,Z2797⟩,⟨Z3561,(R Z6990 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R (R Z7255 u82 82) u98 98),(R u65 Z130 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z4772 u20 20) u72 72),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2203,Z5316,Z2203,Z2203⟩,⟨Z3071,(R Z6212 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z375 u40 40),Z4052,(R Z7687 u92 92),(R Z375 u40 40)⟩,⟨(R u24 Z1186 24),Z4915,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5490 u42 42) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,(R Z6548 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z569,Z4292,Z569,Z569⟩,⟨Z1508,Z5045,Z1508,Z1508⟩,⟨(R u113 Z2635 113),Z5752,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,(R Z6760 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4628 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),Z5181,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2863 24),Z6000,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3616,(R (R Z7042 u82 82) u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7128 u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z4682 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1990,(R (R Z5218 u20 20) u112 112),Z1990,Z1990⟩,⟨(R u113 Z2955 113),Z6080,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R Z7292 u82 82),(R u65 Z221 65)⟩,⟨Z1075,(R Z4798 u72 72),Z1075,Z1075⟩,⟨Z2272,Z5368,Z2272,Z2272⟩,⟨Z3111,Z6272,Z3111,Z3111⟩⟩,⟨⟨Z460,Z4126,(R Z7726 u94 94),Z460⟩,⟨(R u90 Z1324 90),(R Z4944 u103 103),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2524 49),Z5606,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),Z6588,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4352,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u24 Z1623 24),(R (R Z5069 u20 20) u112 112),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2700,(R (R Z5849 u42 42) u112 112),Z2700,Z2700⟩,⟨Z3462,(R (R Z6905 u82 82) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,(R Z7197 u82 82),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z4728 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2116,(R Z5257 u20 20),Z2116,Z2116⟩,⟨Z3003,(R Z6130 u98 98),Z3003,Z3003⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z3982 u20 20) u72 72),(R Z7451 u98 98),(R Z273 u38 38)⟩,⟨(R u24 Z1091 24),(R (R Z4852 u42 42) u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2315,Z5406,Z2315,Z2315⟩,⟨(R u127 Z3151 127),Z6428,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z500,Z4184,(R Z7759 u98 98),Z500⟩,⟨(R Z1389 u92 92),(R Z4984 u42 42),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2540 113),(R Z5656 u42 42),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),Z6669,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4456 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5094 u103 103),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2755,(R (R Z5869 u112 112) u120 120),Z2755,Z2755⟩,⟨Z3517,Z6941,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R (R Z7239 u82 82) u94 94),(R u1 Z91 1)⟩,⟨Z962,(R (R Z4751 u20 20) u72 72),Z962,Z962⟩,⟨Z2181,(R (R Z5300 u20 20) u120 120),Z2181,Z2181⟩,⟨(R u63 Z3036 63),(R (R Z6188 u82 82) u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4024 u42 42) u72 72),(R (R Z7648 u92 92) u98 98),(R u15 Z317 15)⟩,⟨(R u24 Z1133 24),(R (R Z4894 u72 72) u112 112),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u102 Z2379 102),Z5442,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3189,(R Z6504 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4243 u20 20) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,Z5011,Z1471,Z1471⟩,⟨Z2594,(R (R Z5735 u42 42) u120 120),Z2594,Z2594⟩,⟨Z3328,(R Z6714 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z708,(R Z4524 u103 103),Z708,Z708⟩,⟨(R u100 Z1853 100),(R Z5144 u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2806,(R Z5963 u82 82),Z2806,Z2806⟩,⟨Z3579,(R Z6996 u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z152,Z3854,(R Z7260 u82 82),Z152⟩,⟨Z1046,(R (R Z4779 u20 20) u72 72),Z1046,Z1046⟩,⟨Z2214,Z5325,Z2214,Z2214⟩,⟨Z3082,(R Z6218 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),Z4064,(R (R Z7693 u94 94) u98 98),(R u1 Z414 1)⟩,⟨(R u24 Z1196 24),Z4919,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5495 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,(R Z6555 u98 98),Z3215,Z3215⟩⟩,⟨⟨Z580,(R Z4301 u120 120),Z580,Z580⟩,⟨Z1515,Z5049,Z1515,Z1515⟩,⟨Z2652,(R (R Z5824 u103 103) u112 112),Z2652,Z2652⟩,⟨Z3412,(R (R Z6818 u92 92) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4640 u103 103) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1905 102),Z5192,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u24 Z2877 24),Z6019,(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3632,(R Z7048 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R Z7134 u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R Z4696 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2001 u40 40),(R Z5235 u20 20),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,Z6092,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R Z7358 u98 98),(R u65 Z232 65)⟩,⟨(R u24 Z1079 24),(R (R Z4806 u42 42) u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u100 Z2282 100),Z5372,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3120 u92 92),Z6298,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4144,(R Z7733 u98 98),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z4949 u120 120),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u113 Z2528 113),(R Z5636 u42 42),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),Z6608,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4360 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5073,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2717 49),(R Z5853 u112 112),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3467,(R Z6911 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R (R Z7215 u82 82) u92 92),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z4735 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2131,(R (R Z5265 u20 20) u120 120),Z2131,Z2131⟩,⟨(R u90 Z3007 90),Z6148,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z290,(R Z3986 u72 72),Z7481,Z290⟩,⟨Z1095,(R (R Z4856 u72 72) u120 120),Z1095,Z1095⟩,⟨Z2342,(R (R Z5412 u112 112) u120 120),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R (R Z6452 u92 92) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4196 u20 20),(R Z7763 u98 98),(R u90 Z505 90)⟩,⟨Z1400,Z4989,Z1400,Z1400⟩,⟨(R u49 Z2544 49),Z5661,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z6676,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z680,Z4468,Z680,Z680⟩,⟨Z1785,(R Z5098 u112 112),Z1785,Z1785⟩,⟨(R Z2776 u38 38),Z5882,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3536,(R (R Z6972 u92 92) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R (R Z7245 u82 82) u94 94),(R u65 Z115 65)⟩,⟨Z967,(R Z4756 u72 72),Z967,Z967⟩,⟨(R Z2187 u98 98),(R (R (R Z5307 u20 20) u112 112) u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3049 127),(R (R Z6192 u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4034 u72 72) u112 112),(R Z7655 u92 92),(R u79 Z343 79)⟩,⟨Z1168,(R (R Z4901 u72 72) u120 120),Z1168,Z1168⟩,⟨(R u102 Z2383 102),(R Z5451 u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3195,(R Z6528 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),Z4255,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),(R Z5036 u42 42),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2598 49),(R Z5740 u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3355,(R Z6731 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z719,(R Z4538 u112 112),Z719,Z719⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5170 u103 103),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2820 63),Z5980,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3591,(R Z7000 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3861,(R Z7267 u82 82),(R (R Z167 u20 20) u36 36)⟩,⟨Z1053,(R (R Z4783 u20 20) u72 72),Z1053,Z1053⟩,⟨Z2238,(R Z5345 u42 42),Z2238,Z2238⟩,⟨Z3088,(R Z6224 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z426 1),Z4080,(R Z7697 u94 94),(R u1 Z426 1)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z4924 u20 20),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2477,(R Z5504 u112 112),Z2477,Z2477⟩,⟨(R Z3225 u94 94),(R Z6560 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z586,Z4306,Z586,Z586⟩,⟨(R Z1522 u26 26),(R Z5053 u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5833 u103 103) u112 112),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3418,(R Z6840 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),(R Z4654 u42 42),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5197 u20 20),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2920 49),Z6028,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3639,(R Z7071 u94 94),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7114 u92 92),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R (R Z4661 u42 42) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1960 102),(R (R Z5205 u20 20) u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2932 49),Z6042,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3873,(R Z7285 u82 82),(R u100 Z182 100)⟩,⟨Z1064,(R (R Z4791 u72 72) u103 103),Z1064,Z1064⟩,⟨Z2249,Z5351,Z2249,Z2249⟩,⟨Z3094,(R Z6231 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z441 65),Z4104,(R Z7708 u94 94),(R u65 Z441 65)⟩,⟨(R u90 Z1262 90),(R (R Z4933 u20 20) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2511 49),Z5587,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3240 63),(R Z6567 u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z595,Z4322,Z595,Z595⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5058 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2682,(R Z5842 u42 42),Z2682,Z2682⟩,⟨Z3439,Z6880,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7165,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4710 u112 112) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2104 u42 42),(R (R Z5244 u20 20) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6104 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z249,Z3954,(R Z7432 u92 92),Z249⟩,⟨Z1084,(R Z4812 u72 72),Z1084,Z1084⟩,⟨Z2295,(R Z5398 u42 42),Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6342,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z489,Z4168,(R Z7740 u98 98),Z489⟩,⟨Z1344,(R Z4959 u42 42),Z1344,Z1344⟩,⟨(R u113 Z2533 113),Z5645,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z6619,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),Z4424,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5084 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R Z5859 u112 112),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3495,(R Z6916 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R (R Z7232 u82 82) u92 92),(R u1 Z45 1)⟩,⟨Z949,(R (R Z4744 u42 42) u72 72),Z949,Z949⟩,⟨Z2166,(R (R Z5292 u20 20) u42 42),Z2166,Z2166⟩,⟨Z3012,(R Z6170 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z300,(R Z3998 u72 72),(R (R Z7638 u92 92) u94 94),Z300⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z4885 u42 42) u72 72) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2348,Z5417,Z2348,Z2348⟩,⟨Z3175,(R Z6474 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),(R Z4212 u20 20),(R Z7768 u98 98),(R u15 Z518 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4999 u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2549 49),(R Z5692 u42 42),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,Z6695,Z3318,Z3318⟩⟩,⟨⟨Z691,Z4496,Z691,Z691⟩,⟨(R u100 Z1799 100),(R Z5123 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2788,Z5918,Z2788,Z2788⟩,⟨Z3557,(R Z6986 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R (R Z7252 u82 82) u98 98),(R u65 Z127 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4768 u20 20) u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2193,(R Z5312 u20 20),Z2193,Z2193⟩,⟨(R u127 Z3061 127),(R Z6202 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z364,(R Z4046 u72 72),(R Z7683 u92 92),Z364⟩,⟨(R Z1180 u88 88),Z4908,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2397 u112 112),(R Z5461 u120 120),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3200,(R Z6539 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z565,Z4272,Z565,Z565⟩,⟨Z1502,Z5042,Z1502,Z1502⟩,⟨(R u113 Z2623 113),(R Z5748 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R Z6753 u82 82) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),Z4548,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1886,(R Z5177 u42 42),Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R Z5992 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,Z7033,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R Z7122 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4672 u42 42),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1970 102),(R Z5210 u20 20),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2947 113),(R Z6063 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R Z7289 u82 82),(R u1 Z200 1)⟩,⟨Z1071,(R (R Z4795 u72 72) u112 112),Z1071,Z1071⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5365 u103 103),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3105,(R Z6254 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z450 65),Z4116,(R Z7723 u94 94),(R u65 Z450 65)⟩,⟨(R u90 Z1268 90),Z4937,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2518 49),(R Z5601 u42 42),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z6580,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4340 u103 103),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5065 u20 20) u103 103),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2689 100),(R Z5846 u42 42),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3456,Z6896,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7186 u82 82),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4721 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2112,(R (R Z5254 u20 20) u112 112),Z2112,Z2112⟩,⟨Z2997,(R Z6124 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R Z270 u38 38),(R Z3976 u72 72),(R Z7448 u98 98),(R Z270 u38 38)⟩,⟨(R u24 Z1088 24),(R Z4836 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2303,(R Z5402 u42 42),Z2303,Z2303⟩,⟨(R u63 Z3136 63),(R Z6412 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4178 u120 120),(R Z7754 u98 98),(R u90 Z497 90)⟩,⟨Z1381,Z4964,Z1381,Z1381⟩,⟨(R u113 Z2537 113),(R Z5650 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z6656,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4444 u42 42),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5089,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),(R Z5864 u112 112),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3503,(R Z6935 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3773,(R (R Z7236 u82 82) u92 92),(R (R Z87 u82 82) u98 98)⟩,⟨Z953,(R (R Z4748 u72 72) u120 120),Z953,Z953⟩,⟨Z2174,(R (R Z5296 u20 20) u42 42),Z2174,Z2174⟩,⟨(R u63 Z3024 63),(R Z6182 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4006 u72 72),(R (R Z7642 u92 92) u94 94),(R u15 Z309 15)⟩,⟨Z1129,(R (R Z4890 u72 72) u112 112),Z1129,Z1129⟩,⟨Z2364,(R Z5439 u112 112),Z2364,Z2364⟩,⟨Z3184,(R (R Z6494 u94 94) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4240 u20 20) u112 112),Z7852,(R u15 Z530 15)⟩,⟨Z1454,(R Z5008 u112 112),Z1454,Z1454⟩,⟨(R u113 Z2569 113),(R Z5732 u42 42),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z6711,Z3324,Z3324⟩⟩,⟨⟨Z695,(R Z4504 u120 120),Z695,Z695⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5131 u42 42),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u102 Z2798 102),Z5958,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3572,(R Z6991 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3845,(R (R Z7256 u82 82) u98 98),Z139⟩,⟨Z1023,(R (R Z4773 u20 20) u72 72),Z1023,Z1023⟩,⟨Z2204,(R Z5320 u42 42),Z2204,Z2204⟩,⟨Z3073,(R Z6214 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z406,Z4058,(R (R Z7688 u94 94) u98 98),Z406⟩,⟨(R u24 Z1190 24),Z4916,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5491 u42 42) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R Z6550 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z574,Z4296,Z574,Z574⟩,⟨Z1509,Z5046,Z1509,Z1509⟩,⟨(R u113 Z2636 113),(R (R Z5817 u42 42) u103 103),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R Z6762 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4634 u103 103) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R Z5183 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2866 24),Z6008,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3618,(R Z7044 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z7131 u98 98),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4684 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1996,(R (R Z5219 u20 20) u120 120),Z1996,Z1996⟩,⟨(R u113 Z2956 113),Z6084,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,Z7302,(R u65 Z225 65)⟩,⟨Z1076,(R Z4800 u72 72),Z1076,Z1076⟩,⟨(R u100 Z2276 100),(R Z5369 u112 112),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3114,Z6276,Z3114,Z3114⟩⟩,⟨⟨Z470,Z4130,(R Z7727 u94 94),Z470⟩,⟨(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94),(R Z4945 u42 42),(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94)⟩,⟨(R u113 Z2525 113),Z5607,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6591,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4354 u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1629,(R (R Z5070 u20 20) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R (R Z5850 u42 42) u120 120),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R (R Z6906 u82 82) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3745,(R Z7198 u82 82),(R u1 Z37 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4732,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2121,(R (R Z5261 u20 20) u42 42),Z2121,Z2121⟩,⟨(R u90 Z3004 90),(R Z6132 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z281,(R (R Z3983 u20 20) u72 72),Z7456,Z281⟩,⟨(R u24 Z1092 24),(R Z4853 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2318,(R Z5408 u112 112),Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6432,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4188,(R Z7760 u98 98),(R u90 Z501 90)⟩,⟨(R Z1390 u92 92),Z4985,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2541,Z5658,Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z6670,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z671,(R Z4458 u120 120),Z671,Z671⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5095 u42 42),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2764,(R (R Z5870 u112 112) u120 120),Z2764,Z2764⟩,⟨Z3521,Z6944,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R (R Z7240 u82 82) u94 94),(R u1 Z92 1)⟩,⟨Z964,(R Z4752 u72 72),Z964,Z964⟩,⟨(R Z2183 u98 98),(R Z5301 u20 20),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u63 Z3037 63),(R (R Z6189 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4028 u72 72),(R (R Z7649 u92 92) u98 98),(R u15 Z318 15)⟩,⟨Z1148,(R (R Z4895 u72 72) u120 120),Z1148,Z1148⟩,⟨Z2380,Z5443,Z2380,Z2380⟩,⟨Z3190,(R Z6512 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4244 u20 20) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1473,(R Z5030 u103 103),Z1473,Z1473⟩,⟨(R u49 Z2595 49),(R Z5736 u42 42),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,(R Z6720 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z710,(R Z4528 u42 42),Z710,Z710⟩,⟨(R u100 Z1854 100),(R Z5145 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2811 63),(R Z5964 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3581,(R Z6997 u98 98),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3855,(R Z7263 u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨Z1048,(R (R (R Z4780 u20 20) u72 72) u112 112),Z1048,Z1048⟩,⟨Z2230,Z5326,Z2230,Z2230⟩,⟨Z3085,(R Z6219 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z415 1),Z4072,(R (R Z7694 u94 94) u98 98),(R u1 Z415 1)⟩,⟨(R u24 Z1197 24),Z4920,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2470,(R Z5496 u120 120),Z2470,Z2470⟩,⟨Z3217,(R Z6556 u98 98),Z3217,Z3217⟩⟩,⟨⟨Z581,(R Z4302 u120 120),Z581,Z581⟩,⟨Z1516,Z5050,Z1516,Z1516⟩,⟨Z2658,(R Z5826 u103 103),Z2658,Z2658⟩,⟨Z3413,(R (R Z6819 u92 92) u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z748 79),(R Z4644 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),(R Z5193 u20 20),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2880 u40 40),Z6022,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3633,(R Z7049 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,Z7147,(R u65 Z23 65)⟩,⟨(R u79 Z790 79),(R Z4698 u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2002 u40 40),(R Z5236 u20 20),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2966,Z6095,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z237 65),Z3898,(R Z7359 u98 98),(R u65 Z237 65)⟩,⟨(R u24 Z1080 24),(R Z4807 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u100 Z2283 100),(R (R Z5393 u103 103) u112 112),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R Z3121 u92 92),(R Z6310 u98 98),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4148,(R Z7735 u98 98),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z4950,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u113 Z2529 113),(R Z5637 u42 42),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z6611,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4362,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,Z5075,Z1659,Z1659⟩,⟨(R u49 Z2719 49),(R Z5854 u120 120),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,(R Z6912 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7222 u82 82),(R u1 Z41 1)⟩,⟨(R Z939 u20 20),(R Z4736 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2133,(R Z5266 u20 20),Z2133,Z2133⟩,⟨Z3008,Z6152,Z3008,Z3008⟩⟩,⟨⟨(R u102 Z291 102),(R Z3987 u72 72),(R Z7583 u94 94),(R u102 Z291 102)⟩,⟨Z1096,(R Z4857 u72 72),Z1096,Z1096⟩,⟨Z2343,(R Z5413 u112 112),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R Z6454 u92 92) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z507,(R Z4208 u20 20),(R Z7764 u98 98),Z507⟩,⟨Z1401,Z4990,Z1401,Z1401⟩,⟨(R u49 Z2545 49),Z5662,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),Z6683,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z686,Z4472,Z686,Z686⟩,⟨(R Z1786 u36 36),(R Z5099 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2777 u38 38),(R Z5886 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3547,(R Z6978 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3808,(R (R Z7246 u82 82) u94 94),(R u65 Z116 65)⟩,⟨Z969,(R Z4757 u72 72),Z969,Z969⟩,⟨(R Z2188 u98 98),(R (R Z5308 u20 20) u112 112),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u127 Z3050 127),(R (R Z6194 u82 82) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4036 u72 72) u112 112),(R Z7662 u92 92),(R (R Z349 u72 72) u103 103)⟩,⟨Z1171,(R (R Z4902 u72 72) u120 120),Z1171,Z1171⟩,⟨(R u102 Z2391 102),Z5452,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3196,(R Z6534 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4256,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R (R Z5038 u42 42) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2608 49),Z5741,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3357,(R Z6737 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R Z720 u94 94),(R Z4540 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1864 100),(R Z5173 u42 42),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2821 63),(R Z5982 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3593,Z7006,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z175,Z3863,(R Z7278 u82 82),Z175⟩,⟨Z1057,(R Z4784 u72 72),Z1057,Z1057⟩,⟨Z2240,Z5346,Z2240,Z2240⟩,⟨Z3089,(R Z6226 u82 82),Z3089,Z3089⟩⟩,⟨⟨Z429,(R Z4092 u103 103),(R Z7699 u94 94),Z429⟩,⟨(R u24 (R Z1207 u20 20) 24),(R Z4925 u20 20),(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨(R Z2478 u40 40),(R Z5505 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3226 u94 94),(R Z6562 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z587,Z4308,Z587,Z587⟩,⟨Z1553,(R Z5054 u120 120),Z1553,Z1553⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5838 u42 42),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3420,(R Z6843 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),(R Z4656 u42 42),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5200 u20 20) u103 103),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2921 49),Z6032,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3641,Z7077,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R (R Z7118 u94 94) u98 98),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R (R Z4663 u42 42) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5206 u20 20),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2940 113),Z6052,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3874,(R Z7286 u82 82),(R u100 Z183 100)⟩,⟨Z1065,(R (R Z4792 u42 42) u72 72),Z1065,Z1065⟩,⟨Z2252,Z5352,Z2252,Z2252⟩,⟨Z3096,(R Z6232 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z446 65),(R Z4108 u112 112),(R Z7718 u94 94),(R u65 Z446 65)⟩,⟨(R u90 Z1264 90),(R (R Z4934 u20 20) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2512 49),(R Z5591 u42 42),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3247 63),(R Z6568 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z602,Z4324,Z602,Z602⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5060 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2683 100),(R (R Z5843 u42 42) u112 112),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3451,(R Z6884 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R (R Z7177 u82 82) u94 94),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4712 u112 112) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2107 u42 42),(R Z5245 u20 20),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6108,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z258,(R Z3958 u112 112),(R (R Z7434 u94 94) u98 98),Z258⟩,⟨Z1085,(R Z4827 u72 72),Z1085,Z1085⟩,⟨Z2300,(R (R Z5399 u42 42) u112 112),Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R Z6404 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4172,(R Z7742 u98 98),(R u90 Z491 90)⟩,⟨Z1357,Z4960,Z1357,Z1357⟩,⟨(R u113 Z2534 113),(R (R Z5647 u112 112) u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z6624,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4426,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5085 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),(R Z5860 u120 120),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3496,(R Z6921 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R (R Z7233 u82 82) u92 92),(R u65 Z62 65)⟩,⟨Z950,(R Z4745 u72 72),Z950,Z950⟩,⟨Z2168,(R (R Z5293 u20 20) u42 42),Z2168,Z2168⟩,⟨Z3018,(R Z6172 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z302 15),(R Z4000 u72 72),(R (R Z7639 u92 92) u94 94),(R u15 Z302 15)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z4886 u42 42) u72 72) u120 120),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2351,Z5431,Z2351,Z2351⟩,⟨Z3177,(R Z6476 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4224 u20 20) u103 103),Z7782,(R u15 Z519 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5000,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2550 49),(R Z5694 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3319,Z6696,Z3319,Z3319⟩⟩,⟨⟨Z692,(R Z4498 u112 112),Z692,Z692⟩,⟨(R u100 Z1800 100),(R Z5124 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2789 102),Z5922,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3559,(R Z6987 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R (R Z7253 u82 82) u98 98),(R u65 Z128 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z4769 u20 20) u72 72),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2197,Z5314,Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R Z6204 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4048 u72 72),(R Z7684 u92 92),(R u24 Z365 24)⟩,⟨(R u24 Z1184 24),Z4910,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2401,Z5462,Z2401,Z2401⟩,⟨Z3201,(R Z6540 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z567,(R Z4284 u103 103),Z567,Z567⟩,⟨Z1503,(R Z5043 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2624 113),(R Z5750 u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,(R (R Z6754 u82 82) u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),Z4552,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1891,Z5178,Z1891,Z1891⟩,⟨(R (R Z2855 u103 103) u120 120),Z5994,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3614,Z7034,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R Z7123 u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z4676,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5211 u20 20),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u113 Z2952 113),(R Z6064 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R Z7290 u82 82),(R u1 Z201 1)⟩,⟨Z1072,(R (R Z4796 u72 72) u120 120),Z1072,Z1072⟩,⟨(R u100 Z2270 100),(R Z5366 u42 42),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3108,(R Z6256 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),Z4120,(R Z7724 u94 94),(R u65 Z452 65)⟩,⟨Z1273,Z4939,Z1273,Z1273⟩,⟨(R u49 Z2519 49),(R Z5604 u112 112),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3251 127),Z6584,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z613,(R Z4344 u42 42),Z613,Z613⟩,⟨Z1606,(R (R Z5066 u20 20) u42 42),Z1606,Z1606⟩,⟨(R u100 Z2693 100),(R (R (R Z5847 u42 42) u112 112) u120 120),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3458,(R Z6901 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R (R Z7190 u82 82) u92 92),(R u65 Z34 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4724 u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2113,(R (R Z5255 u20 20) u120 120),Z2113,Z2113⟩,⟨(R u90 Z2998 90),(R Z6125 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3978 u72 72),(R Z7449 u98 98),(R Z271 u38 38)⟩,⟨(R u24 Z1089 24),(R Z4838 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2304,(R Z5404 u112 112),Z2304,Z2304⟩,⟨(R u63 Z3138 63),Z6416,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z498,(R Z4180 u120 120),(R Z7756 u98 98),Z498⟩,⟨Z1382,Z4965,Z1382,Z1382⟩,⟨(R u113 Z2538 113),(R Z5651 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z6660,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5090,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2750,(R Z5865 u112 112),Z2750,Z2750⟩,⟨Z3505,Z6937,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R (R Z7237 u82 82) u92 92),Z88⟩,⟨Z960,(R Z4749 u72 72),Z960,Z960⟩,⟨Z2175,(R (R Z5297 u20 20) u42 42),Z2175,Z2175⟩,⟨(R u63 Z3025 63),(R Z6184 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4008 u72 72),(R (R Z7643 u92 92) u98 98),(R u15 Z314 15)⟩,⟨(R u24 Z1130 24),(R (R Z4891 u72 72) u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5440 u120 120),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3185,(R (R Z6496 u94 94) u98 98),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4241 u20 20) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1466,(R Z5009 u120 120),Z1466,Z1466⟩,⟨(R u113 Z2572 113),(R Z5733 u42 42),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z6712,Z3325,Z3325⟩⟩,⟨⟨Z702,Z4508,Z702,Z702⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5135 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u102 Z2799 102),Z5960,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3575,(R Z6992 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R Z7257 u82 82),Z141⟩,⟨Z1025,(R (R (R Z4777 u20 20) u42 42) u72 72),Z1025,Z1025⟩,⟨Z2210,(R Z5323 u112 112),Z2210,Z2210⟩,⟨Z3075,(R Z6215 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z408 1),Z4060,(R (R Z7691 u94 94) u98 98),(R u1 Z408 1)⟩,⟨(R u24 Z1191 24),(R Z4917 u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5492 u42 42),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3211,(R Z6552 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z576,(R Z4298 u112 112),Z576,Z576⟩,⟨Z1510,(R Z5047 u112 112),Z1510,Z1510⟩,⟨Z2645,(R (R (R Z5819 u42 42) u103 103) u112 112),Z2645,Z2645⟩,⟨Z3395,(R Z6783 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4636 u103 103) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),Z5185,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2870,Z6016,Z2870,Z2870⟩,⟨Z3619,(R Z7045 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7132 u98 98),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4688,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1998 u40 40),(R Z5220 u20 20),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2958 113),Z6087,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R Z7348 u94 94),(R u65 Z226 65)⟩,⟨(R u24 Z1077 24),(R Z4801 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u100 Z2277 100),(R Z5370 u120 120),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3118,Z6280,Z3118,Z3118⟩⟩,⟨⟨(R Z481 u42 42),Z4132,(R Z7728 u94 94),(R Z481 u42 42)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94),Z4946,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94)⟩,⟨(R u113 Z2526 113),(R (R Z5634 u42 42) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),Z6595,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4356 u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5071 u20 20),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2707 49),(R (R Z5851 u42 42) u120 120),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R (R Z6907 u82 82) u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,(R Z7199 u82 82),(R u1 Z38 1)⟩,⟨(R Z889 u26 26),(R Z4733 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2122,(R Z5262 u20 20),Z2122,Z2122⟩,⟨Z3005,Z6136,Z3005,Z3005⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z3984 u20 20) u72 72),Z7474,(R u102 Z282 102)⟩,⟨Z1093,(R Z4854 u72 72),Z1093,Z1093⟩,⟨Z2319,(R Z5409 u120 120),Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6436,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4191 u20 20),(R Z7761 u98 98),(R u90 Z502 90)⟩,⟨(R Z1392 u92 92),(R Z4987 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2542 49),(R Z5659 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),Z6672,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z677,(R Z4460 u120 120),Z677,Z677⟩,⟨Z1765,Z5096,Z1765,Z1765⟩,⟨Z2768,(R Z5871 u112 112),Z2768,Z2768⟩,⟨Z3524,(R Z6960 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3797,(R (R Z7243 u82 82) u94 94),(R u1 Z103 1)⟩,⟨Z965,(R Z4753 u72 72),Z965,Z965⟩,⟨(R Z2184 u98 98),(R (R Z5303 u20 20) u112 112),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3042,(R (R Z6190 u82 82) u94 94),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z320 15),(R Z4030 u72 72),(R (R Z7650 u92 92) u98 98),(R u15 Z320 15)⟩,⟨Z1155,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1155,Z1155⟩,⟨Z2381,(R Z5447 u42 42),Z2381,Z2381⟩,⟨Z3191,(R Z6513 u94 94),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z545 79),(R Z4252 u20 20),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1490,(R (R Z5032 u103 103) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2596 49),(R Z5737 u42 42),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R Z6721 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z715,Z4532,Z715,Z715⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5146,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z2814 63),Z5968,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3582,(R Z6998 u98 98),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3858,(R Z7264 u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨Z1051,(R (R (R Z4781 u20 20) u72 72) u120 120),Z1051,Z1051⟩,⟨Z2236,Z5341,Z2236,Z2236⟩,⟨Z3086,(R Z6220 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z423 1),Z4076,(R (R Z7695 u94 94) u98 98),(R u1 Z423 1)⟩,⟨(R u24 Z1198 24),(R Z4921 u20 20),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2475 u40 40),Z5497,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3220,(R Z6558 u98 98),Z3220,Z3220⟩⟩,⟨⟨Z583,(R Z4303 u120 120),Z583,Z583⟩,⟨Z1520,(R (R Z5051 u112 112) u120 120),Z1520,Z1520⟩,⟨(R Z2668 u36 36),(R (R Z5828 u103 103) u112 112),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3415,(R (R Z6829 u94 94) u98 98),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z750 79),(R Z4648 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1917,(R Z5195 u20 20),Z1917,Z1917⟩,⟨Z2912,Z6023,Z2912,Z2912⟩,⟨Z3635,(R Z7050 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,Z7158,(R u65 Z24 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4700 u120 120),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z2083,(R (R Z5240 u20 20) u42 42),Z2083,Z2083⟩,⟨Z2976,Z6099,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z239 65),Z3902,(R Z7360 u98 98),(R u65 Z239 65)⟩,⟨Z1081,(R (R Z4809 u72 72) u112 112),Z1081,Z1081⟩,⟨Z2284,(R (R Z5394 u103 103) u120 120),Z2284,Z2284⟩,⟨(R Z3122 u92 92),(R Z6312 u98 98),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4160 u103 103),(R Z7736 u98 98),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94),Z4951,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94)⟩,⟨(R u113 Z2530 113),(R Z5639 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z6612,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4364,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5077,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2724,Z5855,Z2724,Z2724⟩,⟨Z3489,(R Z6913 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R (R (R Z7227 u82 82) u92 92) u94 94),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z4738 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2134,(R Z5267 u20 20),Z2134,Z2134⟩,⟨(R u90 Z3009 90),Z6156,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3988 u72 72),(R Z7592 u98 98),(R u102 Z292 102)⟩,⟨Z1112,(R Z4858 u72 72),Z1112,Z1112⟩,⟨Z2344,(R Z5414 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R (R Z6456 u92 92) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R Z4209 u20 20),(R Z7765 u98 98),Z512⟩,⟨Z1404,Z4991,Z1404,Z1404⟩,⟨(R u49 Z2546 49),(R Z5687 u42 42),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),Z6684,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z688,(R Z4484 u103 103),Z688,Z688⟩,⟨(R Z1787 u36 36),Z5100,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2778 u38 38),Z5890,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3551,(R Z6980 u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R (R Z7247 u82 82) u94 94),(R u65 Z117 65)⟩,⟨Z1006,(R (R Z4764 u72 72) u112 112),Z1006,Z1006⟩,⟨Z2189,(R (R Z5309 u20 20) u112 112),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R (R Z6196 u82 82) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z354,(R (R Z4038 u72 72) u120 120),(R Z7673 u92 92),Z354⟩,⟨(R Z1176 u88 88),(R Z4904 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2392 102),(R Z5457 u42 42),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3197,(R Z6535 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),Z4264,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),(R (R Z5039 u42 42) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),(R Z5743 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,(R Z6738 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R Z721 u94 94),(R Z4542 u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 (R Z1868 u98 98) 100),(R (R Z5174 u42 42) u112 112),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u63 Z2824 63),(R Z5984 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3595,Z7007,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3864,(R Z7282 u82 82),(R u100 Z176 100)⟩,⟨Z1058,(R Z4786 u72 72),Z1058,Z1058⟩,⟨Z2241,(R Z5348 u112 112),Z2241,Z2241⟩,⟨Z3091,(R Z6227 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u42 42),(R Z7704 u94 94),(R u65 Z434 65)⟩,⟨Z1235,(R Z4926 u20 20),Z1235,Z1235⟩,⟨(R Z2479 u40 40),(R Z5506 u120 120),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3227 u94 94),(R Z6563 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z588,Z4312,Z588,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5055 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z5839 u42 42) u112 112),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3432,(R Z6844 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4657 u42 42) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5201 u20 20) u42 42),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2926 49),(R Z6034 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3642,Z7078,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R Z7119 u94 94),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R (R Z4664 u42 42) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5207 u20 20),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6056 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3875,(R Z7287 u82 82),(R u100 Z187 100)⟩,⟨Z1069,(R Z4793 u72 72),Z1069,Z1069⟩,⟨Z2261,(R Z5359 u112 112),Z2261,Z2261⟩,⟨Z3099,Z6244,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),(R Z4110 u120 120),(R Z7719 u94 94),(R u65 Z447 65)⟩,⟨(R u90 Z1265 90),(R Z4935 u20 20),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2514 49),(R Z5595 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z6571,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z604,Z4326,Z604,Z604⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5061 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2687 100),(R (R Z5844 u42 42) u120 120),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3452,(R Z6889 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,(R Z7183 u82 82),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4716 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2108 u42 42),(R Z5246 u20 20),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2994,Z6120,Z2994,Z2994⟩⟩,⟨⟨Z261,(R Z3962 u120 120),(R Z7439 u94 94),Z261⟩,⟨Z1086,(R (R Z4831 u42 42) u72 72),Z1086,Z1086⟩,⟨Z2301,(R (R Z5400 u42 42) u120 120),Z2301,Z2301⟩,⟨(R u63 Z3127 63),(R Z6408 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4174 u112 112),(R Z7743 u98 98),(R u90 Z495 90)⟩,⟨Z1364,(R Z4962 u112 112),Z1364,Z1364⟩,⟨(R u113 Z2535 113),(R Z5648 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z6627,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4428,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5086,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z5862,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,Z6929,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R (R Z7234 u82 82) u92 92),(R u65 Z63 65)⟩,⟨Z951,(R Z4746 u72 72),Z951,Z951⟩,⟨Z2169,(R (R (R Z5294 u20 20) u42 42) u112 112),Z2169,Z2169⟩,⟨(R u63 Z3019 63),(R Z6174 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4002 u72 72),(R (R Z7640 u92 92) u94 94),(R u15 Z305 15)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4887 u42 42) u72 72),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2352,Z5432,Z2352,Z2352⟩,⟨Z3182,(R Z6488 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4228 u20 20) u42 42),Z7834,(R u15 Z524 15)⟩,⟨Z1447,(R Z5005 u42 42),Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z5696,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,Z6700,Z3320,Z3320⟩⟩,⟨⟨Z693,(R Z4500 u112 112),Z693,Z693⟩,⟨(R Z1817 u103 103),Z5125,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2796 102),Z5930,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3560,(R Z6989 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R (R Z7254 u82 82) u98 98),(R u65 Z129 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4771 u20 20) u72 72),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2198,Z5315,Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R Z6210 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u24 Z370 24),Z4050,(R Z7685 u92 92),(R u24 Z370 24)⟩,⟨(R u24 Z1185 24),(R Z4914 u42 42),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5463,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3203,(R Z6545 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z568,(R Z4288 u42 42),Z568,Z568⟩,⟨Z1504,(R Z5044 u120 120),Z1504,Z1504⟩,⟨(R u113 Z2633 113),(R Z5751 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,(R Z6759 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4624 u42 42) u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R Z5179 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,Z5996,Z2860,Z2860⟩,⟨Z3615,(R (R Z7041 u82 82) u92 92),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3680,(R Z7124 u94 94),(R u1 Z15 1)⟩,⟨(R u15 Z765 15),(R Z4680 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1989,(R (R Z5215 u20 20) u42 42),Z1989,Z1989⟩,⟨(R u113 Z2953 113),Z6071,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R Z7291 u82 82),(R u1 Z213 1)⟩,⟨Z1074,(R Z4797 u72 72),Z1074,Z1074⟩,⟨Z2271,Z5367,Z2271,Z2271⟩,⟨Z3109,Z6264,Z3109,Z3109⟩⟩,⟨⟨Z459,(R Z4124 u20 20),(R Z7725 u94 94),Z459⟩,⟨Z1287,Z4941,Z1287,Z1287⟩,⟨(R u49 Z2520 49),(R Z5605 u120 120),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3252 127),Z6587,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4348,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u24 Z1617 24),(R Z5068 u20 20),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2695 u120 120),(R (R Z5848 u42 42) u112 112),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3460,(R Z6902 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R (R Z7191 u82 82) u94 94),Z35⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4726 u120 120),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2115,(R Z5256 u20 20),Z2115,Z2115⟩,⟨(R u90 Z3001 90),(R Z6128 u94 94),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3980 u72 72),(R Z7450 u98 98),(R Z272 u38 38)⟩,⟨(R u24 Z1090 24),(R (R Z4846 u72 72) u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2314,(R Z5405 u120 120),Z2314,Z2314⟩,⟨(R u63 Z3140 63),Z6420,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4182,(R Z7758 u98 98),(R u90 Z499 90)⟩,⟨(R Z1388 u92 92),Z4979,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2539 113),Z5652,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3270 63),Z6668,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5091,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,Z5868,Z2753,Z2753⟩,⟨Z3506,Z6940,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R (R (R Z7238 u82 82) u94 94) u98 98),(R u1 Z89 1)⟩,⟨Z961,(R Z4750 u72 72),Z961,Z961⟩,⟨Z2178,(R (R Z5299 u20 20) u112 112),Z2178,Z2178⟩,⟨(R u63 Z3031 63),(R (R Z6186 u82 82) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4020 u72 72) u103 103),(R (R Z7647 u92 92) u98 98),(R u15 Z315 15)⟩,⟨(R u24 Z1132 24),(R Z4892 u72 72),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5441,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3186,(R Z6497 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4242 u20 20) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,Z5010,Z1470,Z1470⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z5734 u42 42) u112 112),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3326,Z6713,Z3326,Z3326⟩⟩,⟨⟨Z704,Z4512,Z704,Z704⟩,⟨(R u100 Z1852 100),(R Z5141 u42 42),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2801 u120 120),(R Z5962 u82 82),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3578,(R Z6995 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z146,Z3848,(R Z7259 u82 82),Z146⟩,⟨Z1037,(R (R Z4778 u20 20) u72 72),Z1037,Z1037⟩,⟨Z2212,(R Z5324 u120 120),Z2212,Z2212⟩,⟨Z3080,(R Z6216 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z411 1),Z4062,(R (R Z7692 u94 94) u98 98),(R u1 Z411 1)⟩,⟨(R u24 Z1192 24),(R Z4918 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5493 u42 42),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,(R Z6554 u98 98),Z3214,Z3214⟩⟩,⟨⟨Z579,(R Z4300 u112 112),Z579,Z579⟩,⟨Z1514,(R Z5048 u120 120),Z1514,Z1514⟩,⟨Z2647,(R (R (R Z5820 u42 42) u103 103) u120 120),Z2647,Z2647⟩,⟨Z3403,(R Z6808 u98 98),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4638 u103 103) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,(R Z5188 u112 112),Z1897,Z1897⟩,⟨(R u24 Z2872 24),Z6017,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3620,(R Z7047 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R Z7133 u98 98),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),Z4692,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1999 u40 40),(R Z5221 u20 20),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2961,Z6088,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R Z7357 u98 98),(R u65 Z227 65)⟩,⟨(R u24 Z1078 24),(R Z4802 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2278,Z5371,Z2278,Z2278⟩,⟨(R Z3119 u92 92),Z6292,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4140,(R Z7731 u94 94),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R Z4948 u112 112),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z5635 u42 42) u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z6600,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z4358 u120 120),Z618,Z618⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R Z5072 u20 20),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2712 49),(R Z5852 u42 42),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,(R Z6908 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7200 u82 82),(R u1 Z39 1)⟩,⟨Z917,(R (R Z4734 u20 20) u72 72),Z917,Z917⟩,⟨Z2130,(R (R Z5264 u20 20) u112 112),Z2130,Z2130⟩,⟨(R u90 Z3006 90),Z6140,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z283 102),(R Z3985 u72 72),Z7480,(R u102 Z283 102)⟩,⟨Z1094,(R (R Z4855 u72 72) u112 112),Z1094,Z1094⟩,⟨Z2339,Z5411,Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z6442,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4192 u20 20),(R Z7762 u98 98),(R u90 Z504 90)⟩,⟨Z1393,(R Z4988 u120 120),Z1393,Z1393⟩,⟨(R u49 Z2543 49),(R Z5660 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),Z6675,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z679,Z4464,Z679,Z679⟩,⟨Z1783,Z5097,Z1783,Z1783⟩,⟨(R Z2774 u38 38),(R Z5872 u120 120),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3525,(R (R Z6971 u92 92) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R (R Z7244 u82 82) u94 94),(R u1 Z104 1)⟩,⟨Z966,(R Z4755 u72 72),Z966,Z966⟩,⟨(R Z2186 u98 98),(R Z5306 u20 20),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u127 Z3045 127),(R (R Z6191 u82 82) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4032 u72 72),(R (R Z7651 u92 92) u98 98),(R u79 Z340 79)⟩,⟨Z1167,(R (R Z4899 u72 72) u112 112),Z1167,Z1167⟩,⟨(R u102 Z2382 102),(R Z5450 u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3194,(R Z6520 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),Z4254,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R Z5034 u103 103),Z1491,Z1491⟩,⟨(R u49 Z2597 49),(R Z5739 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,Z6727,Z3353,Z3353⟩⟩,⟨⟨(R Z718 u94 94),Z4536,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5166 u103 103),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z2815 63),Z5978,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,(R Z6999 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3860,(R Z7266 u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨Z1052,(R (R Z4782 u20 20) u72 72),Z1052,Z1052⟩,⟨Z2237,(R Z5344 u103 103),Z2237,Z2237⟩,⟨Z3087,(R Z6222 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z424 1),Z4078,(R (R Z7696 u94 94) u98 98),(R u1 Z424 1)⟩,⟨(R u24 Z1202 24),(R Z4922 u20 20),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2476 u40 40),(R (R Z5503 u112 112) u120 120),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3224,(R Z6559 u98 98),Z3224,Z3224⟩⟩,⟨⟨Z585,(R Z4304 u120 120),Z585,Z585⟩,⟨(R Z1521 u26 26),(R Z5052 u112 112),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2669 u20 20),(R (R (R Z5832 u103 103) u112 112) u120 120),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3417,(R Z6835 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R Z4652 u42 42),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1923 u103 103),(R Z5196 u20 20),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2917 49),Z6024,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3637,(R Z7051 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,Z7163,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4704,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2095,(R Z5241 u20 20),Z2095,Z2095⟩,⟨(R Z2986 u42 42),Z6100,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z244,Z3930,Z7383,Z244⟩,⟨Z1082,(R (R Z4810 u72 72) u120 120),Z1082,Z1082⟩,⟨(R u100 Z2288 100),(R Z5395 u103 103),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3123 u92 92),Z6332,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z486,(R Z4162 u42 42),(R Z7738 u98 98),Z486⟩,⟨Z1341,Z4954,Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z5641,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z6615,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4366,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5081 u42 42),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z5857 u112 112) u120 120),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3491,(R Z6914 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R (R (R Z7228 u82 82) u92 92) u98 98),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R Z4739 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2135,(R (R Z5286 u20 20) u103 103),Z2135,Z2135⟩,⟨(R u90 Z3010 90),Z6164,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u102 Z293 102),(R Z3990 u72 72),Z7623,(R u102 Z293 102)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z4879 u72 72) u103 103) u112 112),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2345,(R Z5415 u120 120),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z6460 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4210 u20 20),(R Z7766 u98 98),(R u15 Z513 15)⟩,⟨Z1413,(R Z4995 u42 42),Z1413,Z1413⟩,⟨(R u49 Z2547 49),(R (R Z5689 u42 42) u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6688,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z689,(R Z4488 u42 42),Z689,Z689⟩,⟨(R Z1788 u36 36),Z5116,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2779 u38 38),(R Z5914 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3553,(R (R Z6982 u94 94) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R (R Z7248 u82 82) u98 98),(R u65 Z118 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z4765 u72 72) u120 120),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2191,(R (R Z5310 u20 20) u120 120),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6198 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4040 u72 72) u120 120),(R Z7678 u92 92),(R u24 Z356 24)⟩,⟨(R Z1177 u88 88),Z4905,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2393,Z5458,Z2393,Z2393⟩,⟨Z3198,(R Z6536 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),Z4268,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),(R Z5040 u42 42),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2621 113),(R Z5744 u120 120),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z6744,Z3372,Z3372⟩⟩,⟨⟨(R Z722 u94 94),(R Z4544 u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1871,(R (R Z5175 u42 42) u120 120),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z5990 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,Z7027,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3866,(R Z7283 u82 82),(R u100 Z177 100)⟩,⟨Z1059,(R Z4787 u72 72),Z1059,Z1059⟩,⟨Z2242,(R Z5349 u120 120),Z2242,Z2242⟩,⟨Z3092,(R Z6228 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z437 65),Z4098,(R Z7706 u94 94),(R u65 Z437 65)⟩,⟨(R Z1259 u26 26),(R (R Z4930 u20 20) u42 42),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2509 49),(R Z5507 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3228 u94 94),(R Z6564 u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z590,Z4318,Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5056,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z5840 u42 42) u120 120),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3434,(R Z6846 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4658 u42 42) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1958 102),(R Z5202 u20 20),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2929 49),(R Z6035 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3644,(R (R Z7107 u92 92) u94 94),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30366 ok30366)
