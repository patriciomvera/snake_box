import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s36497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067180221) (lf 8560054952304818077732) (lf 57349)) (node (lf 86322065875085) (lf 10939990040) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1062954527366152242) (lf 1925351) (lf 1925351))) (node (node (lf 13745036271621) (lf 3457287) (lf 8707746001783609655338) (lf 13745036271621)) (node (lf 1315106069256880132) (lf 100065222246416) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13490512069) (lf 9298167918430513791028) (lf 13490512069) (lf 13490512069)) (node (lf 16712016101) (lf 14966931530) (lf 16712016101) (lf 16712016101))) (node (node (lf 5301985295) (lf 3424567) (lf 8707755023276515573828) (lf 5301985295)) (node (lf 1466419) (lf 8264961083723387158552) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339913230) (lf 105014367084580) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 93467615510536) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516339626117) (lf 3473761) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 117659421818926) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694859) (lf 9932890132) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147479) (lf 909804095509299212) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597575) (lf 974959) (lf 103365099356196) (lf 1597575)) (node (lf 270351) (lf 524323) (lf 270351) (lf 270351)) (node (lf 614467) (lf 6863008546213539004462) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 129757338239032) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268844169) (lf 3522833) (lf 115460666966066) (lf 10268844169)) (node (lf 11745419399) (lf 9297969740255699828752) (lf 11745419399) (lf 11745419399)) (node (lf 99740291233317385855918146) (lf 9150666024534118629430) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 15571083368) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224996691971784712) (lf 3178821) (lf 134153707094086) (lf 1224996691971784712)) (node (lf 133603213631667) (lf 9150512885654113337368) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174932113) (lf 891817738707189768) (lf 16174932113) (lf 16174932113)) (node (lf 1974505) (lf 103363220307976) (lf 1974505) (lf 1974505))) (node (node (lf 14429659287) (lf 3178861) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023607) (lf 102266795671606) (lf 66524816023607) (lf 66524816023607)) (node (lf 2072795) (lf 891817740586237988) (lf 2072795) (lf 2072795)) (node (lf 2039929) (lf 108861046964236) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630814725) (lf 1958079) (lf 129753378816036) (lf 4630814725)) (node (lf 1237135) (lf 15033983072) (lf 1237135) (lf 1237135)) (node (lf 13758931077) (lf 6863008549512073887796) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 1099000917242314812) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3522845) (lf 1062957271447273528) (lf 13624254603)) (node (lf 127554490237064) (lf 100065759117336) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928551710789) (lf 1135019264605519936) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 7231754255613330292744) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422740499) (lf 3260747) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412501) (lf 119857237147676) (lf 64324987412501) (lf 64324987412501)) (node (lf 63227757748243) (lf 666609717040283660) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315699) (lf 134149546344456) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122774184073) (lf 3309941) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 136351925076026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1004413778718703654) (lf 778331) (lf 778331)) (node (lf 2056315) (lf 9002749779680795328532) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617434119) (lf 17249018081) (lf 108862791794726) (lf 2617434119)) (node (lf 10805813401) (lf 1135019269370642508) (lf 10805813401) (lf 10805813401)) (node (lf 127007486189767) (lf 963869282075672628) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 1099000917779185732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 3309863) (lf 107764756545596) (lf 112710479093893)) (node (lf 25841409253391) (lf 9150368770466037219352) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 7896134317226884448332) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210991) (lf 8707529810309797806088) (lf 7584210991) (lf 7584210991))) (node (node (lf 83417800140907063963435012) (lf 3342675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573477) (lf 918820090991345692) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443285653) (lf 1044940126306500620) (lf 16443285653) (lf 16443285653)) (node (lf 139104664576181) (lf 9002749775282748817420) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537361547) (lf 3539325) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 136352864600136) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 12819185706) (lf 876645) (lf 876645)) (node (lf 16846119099) (lf 7305793440084505690132) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 155655) (lf 141304224653501) (lf 7453286336677250744356) (lf 155655)) (node (lf 12684861595) (lf 918841536568459288) (lf 12684861595) (lf 12684861595)) (node (lf 516143) (lf 136354072559706) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 107758515421240) (lf 1990891) (lf 1990891))) (node (node (lf 9740205138888510980100) (lf 3326217) (lf 846774590507515954) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 112159850332176) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147913) (lf 900819985864589366) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 1098989372571549770) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745222795) (lf 3326265) (lf 8560235113882099269700) (lf 11745222795)) (node (lf 63225878454323) (lf 900803493190172696) (lf 63225878454323) (lf 63225878454323)) (node (lf 16040714439) (lf 134153237332063) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723052) (lf 7453286321284087955464) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 6641530511650192507012) (lf 3162467) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 138550143057966) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002650) (lf 1062954525352886292) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 7986798647) (lf 1098955282677432332) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597587) (lf 2105591) (lf 107763145932836) (lf 1597587)) (node (lf 188431) (lf 13423108168) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 9150404811357684154414) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 891817742196850748) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 3293461) (lf 134152364916786) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 1116971880478670864) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 8265042167208377647162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 16376127604) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940489) (lf 3293509) (lf 134153975529546) (lf 9731940489)) (node (lf 8929061900174174208146) (lf 9150666008041444212760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16175079629) (lf 945830694914506760) (lf 16175079629) (lf 16175079629)) (node (lf 7852679251) (lf 107761266884616) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642887) (lf 3342701) (lf 14429642887) (lf 14429642887)) (node (lf 66524279119897) (lf 113261912113206) (lf 66524279119897) (lf 66524279119897)) (node (lf 2072801) (lf 945860936114782244) (lf 2072801) (lf 2072801)) (node (lf 13872528070710259515496) (lf 115458116829196) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 10000375941) (lf 8658067569) (lf 97867675353126) (lf 10000375941)) (node (lf 1826959) (lf 16644333688) (lf 1826959) (lf 1826959)) (node (lf 47834058006599) (lf 8043600170231632674868) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1004413780731969604) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624369291) (lf 3490079) (lf 1062958370958917688) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 112160387203096) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1495237412451287052) (lf 1117015860944044096) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 139104396091621) (lf 76974940848136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3457357) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 138548935098396) (lf 31339638464533) (lf 31339638464533)) (node (lf 12470512453668770955282) (lf 105012756152332) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329415221) (lf 7231790286609372577804) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 87971199107220) (lf 3424633) (lf 87971199107220) (lf 87971199107220)) (node (lf 103916399583387) (lf 13825065024) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 1062972118746890278) (lf 1827035) (lf 1827035)) (node (lf 8255332443) (lf 93468420816916) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 134151559610406) (lf 9597689991)) (node (lf 1008894837687255184) (lf 6715299469142098378768) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7896134315035445444742) (lf 1116991671687970868) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 13288333382) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918820095555379338) (lf 3260715) (lf 108864268189756) (lf 918820095555379338)) (node (lf 11142328850567594819598) (lf 7379508360984463310872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1941709) (lf 8855446073854818779212) (lf 1941709) (lf 1941709)) (node (lf 16175194347) (lf 7231862342004387381256) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182836931263069331460) (lf 3473751) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702859460757) (lf 9298059818845317169180) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 860277698713649172) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028021) (lf 8707610877302113878028) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14698373275) (lf 3473791) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311925) (lf 119860458373196) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 1044928579018416170) (lf 942183) (lf 942183)) (node (lf 68727732019261) (lf 8707745989688981749780) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 1106053) (lf 16980549821) (lf 882795691481956388) (lf 1106053)) (node (lf 103914654638221) (lf 13087506460) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806208975238779568160) (lf 136355548954736) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 122609103093816) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 3260685) (lf 9002857882564526833714) (lf 9731907719)) (node (lf 56628540203047) (lf 131951059927056) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 1080963973643763766) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255283307) (lf 14966997074) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892968591) (lf 3350935) (lf 134153572876356) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 1080947480969347096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101190349) (lf 666607518017028104) (lf 15101190349) (lf 15101190349)) (node (lf 16175194349) (lf 882780298319167496) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838675991) (lf 3309923) (lf 5838675991) (lf 5838675991)) (node (lf 1107989974220161190) (lf 109963242962996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698569883) (lf 765702102982148132) (lf 14698569883) (lf 14698569883)) (node (lf 16712130775) (lf 8560136003903971360780) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409359877) (lf 2056439) (lf 108862657576996) (lf 1409359877)) (node (lf 1319063) (lf 13691805772) (lf 1319063) (lf 1319063)) (node (lf 11953832472922519257092) (lf 927837185984954414) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241445) (lf 945860937725395004) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033271307) (lf 3424537) (lf 12616958008) (lf 5033271307)) (node (lf 11208532105) (lf 85772107743256) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439435) (lf 1080973869248479296) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792478797) (lf 1062977062656868447) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1187981) (lf 3227975) (lf 134154512400466) (lf 1187981)) (node (lf 31339638579237) (lf 98966515908636) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069697327304) (lf 1044940126038065160) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8255332403) (lf 108860778528776) (lf 8255332403) (lf 8255332403))) (node (node (lf 31337759301641) (lf 3457393) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511308765289750364184) (lf 136351656640566) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16980385949) (lf 14966620196) (lf 16980385949) (lf 16980385949)) (node (lf 136905775554793) (lf 8707908114877520871436) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221666949) (lf 8658034785) (lf 1044926379994841126) (lf 13221666949)) (node (lf 4362346525) (lf 918841538447507508) (lf 4362346525) (lf 4362346525)) (node (lf 47834057990151) (lf 9297978767246163886132) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 13154902084) (lf 16577798375) (lf 16577798375))) (node (node (lf 42332338626571) (lf 3227941) (lf 14093533240) (lf 42332338626571)) (node (lf 129204361715851) (lf 123155503644696) (lf 129204361715851) (lf 129204361715851)) (node (lf 1679563) (lf 1135043453861691456) (lf 1679563) (lf 1679563)) (node (lf 1080994218402152652) (lf 6051198663690790535176) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013723795) (lf 3457359) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299813) (lf 810733699129049116) (lf 64325524299813) (lf 64325524299813)) (node (lf 2007251) (lf 891817738975625228) (lf 2007251) (lf 2007251)) (node (lf 13724936103172250681396) (lf 8707529812508821061644) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 16107044928) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193522637217886) (lf 1004406082405629994) (lf 193522637217886) (lf 193522637217886)) (node (lf 16980599027) (lf 97866467393556) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11408965674) (lf 11208351879)) (node (lf 417827) (lf 85771570872336) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 9298059832039456702516) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 1062958376529264710) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1140973579) (lf 3506479) (lf 115461338054716) (lf 1140973579)) (node (lf 11745419407) (lf 8264952076524132401176) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 8265105228598277226574) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943823) (lf 8560027915313891016712) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319574676) (lf 9298167905236374257692) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 118211661586583) (lf 105013293023252) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 801717703244398604) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025429) (lf 10939924496) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021045) (lf 138552156323916) (lf 139100906021045) (lf 139100906021045)) (node (lf 942147) (lf 1004410480989077554) (lf 942147) (lf 942147)) (node (lf 14020102025499227619436) (lf 8560199058696801173524) (lf 14020102025499227619436) (lf 14020102025499227619436))))) (node (node (node (node (lf 1597573) (lf 1056879) (lf 1044925280483213348) (lf 1597573)) (node (lf 10537312397) (lf 12080930868) (lf 10537312397) (lf 10537312397)) (node (lf 11806492703664705568800) (lf 810743594733699118) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 778296) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907717) (lf 3408145) (lf 108863597101106) (lf 9731907717)) (node (lf 10847144912193109418018) (lf 6715425569931664982032) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829979623499) (lf 9150485880549023481910) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040960235) (lf 1062964968028889170) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143082815497) (lf 3473729) (lf 111063962566726) (lf 18143082815497)) (node (lf 133602945179827) (lf 8265042148516679974936) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174932169) (lf 860285394489851912) (lf 16174932169) (lf 16174932169)) (node (lf 16175177961) (lf 1062924286098341896) (lf 16175177961) (lf 16175177961))) (node (node (lf 5838921751) (lf 3228009) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 123157382692916) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843419) (lf 860290893927120932) (lf 1843419) (lf 1843419)) (node (lf 16577781975) (lf 7453367388276404027404) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483134469) (lf 2023663) (lf 8560199067492894195748) (lf 2483134469)) (node (lf 1269911) (lf 14631329882) (lf 1269911) (lf 1269911)) (node (lf 13758963909) (lf 9150485876150976970798) (lf 13758963909) (lf 13758963909)) (node (lf 16443547845) (lf 12617244732) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3375389) (lf 891820483057057848) (lf 5033517067)) (node (lf 1351817) (lf 8855139800492854706200) (lf 1351817) (lf 1351817)) (node (lf 8634004080183119200394) (lf 963882476215304256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630988) (lf 6124949611188743929864) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1543675923) (lf 3424585) (lf 9003074085033454960744) (lf 1543675923)) (node (lf 33538661834773) (lf 109961632350236) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080987069697294480) (lf 1062972116733624328) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16443662515) (lf 8707773004689676255240) (lf 16443662515) (lf 16443662515))) (node (node (lf 84626873552489231146975240) (lf 3178869) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624059232299) (lf 112162668904506) (lf 67624059232299) (lf 67624059232299)) (node (lf 16980222109) (lf 1062972118612672548) (lf 16980222109) (lf 16980222109)) (node (lf 140754200477940) (lf 6936714443421567451156) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 1006706695) (lf 8657838145) (lf 9002857875967457067046) (lf 1006706695)) (node (lf 6509830169) (lf 1135014320561684532) (lf 6509830169) (lf 6509830169)) (node (lf 98531217785703672605851654) (lf 9297996781644673400884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1044942872669577284) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887580933094851559428) (lf 3162407) (lf 1062977062656868408) (lf 9887580933094851559428)) (node (lf 1053937981793255562) (lf 6715398552731947221016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886871749) (lf 9298077857433082495048) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 3195219) (lf 14161436819) (lf 14161436819)) (node (lf 103915996995749) (lf 8855247889082935050268) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443400341) (lf 945832893937762316) (lf 16443400341) (lf 16443400341)) (node (lf 139104933028083) (lf 7453223273088327909388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959644179) (lf 3416479) (lf 3959644179) (lf 3959644179)) (node (lf 1548349) (lf 113263120072776) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922144) (lf 891817740988891178) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16846315739) (lf 1044916484390191124) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 7305793452179133595690) (lf 13356032135)) (node (lf 1466531) (lf 8264843985735028801552) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 8855355988668131672116) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 945866978798223434) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3154239499) (lf 3309875) (lf 134153036005436) (lf 3154239499)) (node (lf 1974447) (lf 819738699360550936) (lf 1974447) (lf 1974447)) (node (lf 43435743043599) (lf 9150593986731289870426) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 91268592222216) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537345173) (lf 3318163) (lf 10537345173) (lf 10537345173)) (node (lf 1499191) (lf 11677466670) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1004410478975811604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618513076) (lf 8707664920497642422284) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 33537050976269) (lf 927831143100301328) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429913244) (lf 136353267253326) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925349) (lf 1004413779524010034) (lf 1925349) (lf 1925349)) (node (lf 139105067245805) (lf 134150351650836) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 90117) (lf 16980598973) (lf 801730897383931940) (lf 90117)) (node (lf 10537361557) (lf 10201096216) (lf 10537361557) (lf 10537361557)) (node (lf 532543) (lf 138552827412566) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1098983324385181746) (lf 1990887) (lf 1990887))) (node (node (lf 40133852209157) (lf 3178761) (lf 8560181056392919564330) (lf 40133852209157)) (node (lf 10773348927598900822020) (lf 102264245534736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 110514274869385) (lf 837769590544482358) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 1044946177043005514) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956875) (lf 3522871) (lf 111063828348996) (lf 9731956875)) (node (lf 32439284441139) (lf 8855256894083166552088) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893198023) (lf 107764958093380) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 8560054936911655288840) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537312389) (lf 3490145) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 123156980039726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 14966489108) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147447) (lf 9395699724) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204363) (lf 909407) (lf 9002857874867945439268) (lf 1204363)) (node (lf 778273) (lf 1335360) (lf 778273) (lf 778273)) (node (lf 680003) (lf 819750793988456494) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 134153237332024) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 3178773) (lf 8560235103986494619698) (lf 110511187435657)) (node (lf 15503581351) (lf 819734301314039824) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 9298276005921082507318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 15839256684) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224996691971768328) (lf 3195205) (lf 8707908146763358076998) (lf 1224996691971768328)) (node (lf 6863008549520194945170) (lf 8855446045267516456984) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101173961) (lf 909832137216704520) (lf 15101173961) (lf 15101173961)) (node (lf 2105585) (lf 8560136001704948105224) (lf 2105585) (lf 2105585))) (node (node (lf 12282159251) (lf 3195245) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 12214337590) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794205) (lf 909832139095752740) (lf 1794205) (lf 1794205)) (node (lf 66528440295481) (lf 8560181039900245147660) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 9463472261) (lf 9445859000902036996286) (lf 134151425392676) (lf 9463472261)) (node (lf 1564823) (lf 16107462768) (lf 1564823) (lf 1564823)) (node (lf 15369543813) (lf 819754092523339828) (lf 15369543813) (lf 15369543813)) (node (lf 7986815079) (lf 891820491177246788) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3359007) (lf 1098986069003108408) (lf 11476787339)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1117005965339246656) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314358860) (lf 7305541231908302716936) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 3422773267) (lf 3293515) (lf 3422773267) (lf 3422773267)) (node (lf 33538930286629) (lf 123155772080156) (lf 33538930286629) (lf 33538930286629)) (node (lf 12470512453668972421186) (lf 860277698176778252) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520954912905) (lf 3342709) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648939) (lf 138550948364346) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 12819152934) (lf 778327) (lf 778327)) (node (lf 8389615731) (lf 7231871355800711905300) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4764917767) (lf 17248952545) (lf 8560181054193896308774) (lf 4764917767)) (node (lf 10805780625) (lf 5756068777307456864272) (lf 10805780625) (lf 10805780625)) (node (lf 113812943986823) (lf 981883680853590068) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 1004413780866187334) (lf 1908841) (lf 1908841))) (node (node (lf 702640716170477700) (lf 3162411) (lf 8560172059089269456956) (lf 702640716170477700)) (node (lf 61026049810471) (lf 9297942723055982067736) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679557) (lf 8043708269816829296716) (lf 1679557) (lf 1679557)) (node (lf 7449960527) (lf 6272631650169745866760) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836931263069331474) (lf 3359063) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702322573461) (lf 1008892084880932892) (lf 134702322573461) (lf 134702322573461)) (node (lf 134154513055892) (lf 1062954524816015372) (lf 134154513055892) (lf 134154513055892)) (node (lf 16443662517) (lf 747674507715854348) (lf 16443662517) (lf 16443662517))) (node (node (lf 12550643867) (lf 3359103) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 138551887888456) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 11409285162) (lf 942181) (lf 942181)) (node (lf 9298289549712696230074) (lf 7453367392674450538516) (lf 9298289549712696230074) (lf 9298289549712696230074))))) (node (node (node (node (lf 548871) (lf 17249050813) (lf 97867541135396) (lf 548871)) (node (lf 88521223348365) (lf 10469269532) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 131956428636256) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 122608700391480) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143286557491204) (lf 3178765) (lf 11945836594) (lf 9740205143286557491204)) (node (lf 1026919682161262724) (lf 113259361976336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012101) (lf 918834384642506806) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 1099000918181838922) (lf 16712016073) (lf 16712016073))) (node (node (lf 13892706443) (lf 3359035) (lf 8707809066472044118084) (lf 13892706443)) (node (lf 63225878470707) (lf 918817891968090136) (lf 63225878470707) (lf 63225878470707)) (node (lf 13893165199) (lf 860264503768612872) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200723048) (lf 97865662087176) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 100067638165556) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844702937114) (lf 1098983322371915796) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 7986667575) (lf 7231970430594467725324) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 2105583) (lf 8560172045895129923620) (lf 7158066364012550996100)) (node (lf 778255) (lf 13422362691) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 9297978763947629002798) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1004411581171810364) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3326229) (lf 8707908135768241799218) (lf 1138699)) (node (lf 127005875364007) (lf 1134986279256588304) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 9150593969139103825978) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234301610) (lf 16375513183) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940489) (lf 3342661) (lf 8707908148962381332554) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 9298239960631389061144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101173905) (lf 12818907144) (lf 15101173905) (lf 15101173905)) (node (lf 7852679219) (lf 8560172030501967134728) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429905047) (lf 3285391) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 117659958689846) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843357) (lf 945846088077295652) (lf 1843357) (lf 1843357)) (node (lf 113643749955258445950943288) (lf 127552744914956) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11074117765) (lf 8658067553) (lf 846767993437749286) (lf 11074117765)) (node (lf 8191210140627507527822) (lf 16912769148) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630151028807) (lf 8264961099116549947444) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798631) (lf 945863686705791044) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3522847) (lf 13556596792) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 113259898847256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1495254455082893324) (lf 1135030259721961536) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 139104127590605) (lf 8559919828922833928200) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403094675) (lf 3359055) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864357) (lf 6641611578635998052380) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698602707) (lf 860290892316508172) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867061) (lf 7453151215494289850380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84122707067016) (lf 3449251) (lf 84122707067016) (lf 84122707067016)) (node (lf 138001394393259) (lf 14362001472) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 1099000915765919782) (lf 1827031) (lf 1827031)) (node (lf 8255332411) (lf 801722101290909716) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 9003056034351061729318) (lf 10134560903)) (node (lf 303139) (lf 684626312492679184) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 1135006070465888308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 14966898758) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 918820095354028164) (lf 3309867) (lf 8560181066288524214332) (lf 918820095354028164)) (node (lf 11745452199) (lf 7527082313574408159256) (lf 11745452199) (lf 11745452199)) (node (lf 1679501) (lf 9150593979034708475980) (lf 1679501) (lf 1679501)) (node (lf 16175194343) (lf 7305649318299359805448) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657363) (lf 3490135) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 8265060165114212745244) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 738671709124853780) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 9002758782482003574796) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 3506559) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 123158993305676) (lf 68723839311901) (lf 68723839311901)) (node (lf 843811) (lf 1098983323848310826) (lf 843811) (lf 843811)) (node (lf 70926889558125) (lf 9002893894868871446548) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1138821) (lf 16980484285) (lf 891802890870915108) (lf 1138821)) (node (lf 10805813389) (lf 878300893853155356) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705601592) (lf 138554572243056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 115461539381304) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778631) (lf 3293453) (lf 107764085456946) (lf 10268778631)) (node (lf 56628003266567) (lf 136349106503696) (lf 56628003266567) (lf 56628003266567)) (node (lf 1663051) (lf 1116992771199598646) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1044950575089516626) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842263877932630150) (lf 3375425) (lf 8707908145663846449220) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 1116976278525181976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16174932173) (lf 1004384089891045384) (lf 16174932173) (lf 16174932173)) (node (lf 16175194349) (lf 891787497708126216) (lf 16175194349) (lf 16175194349))) (node (node (lf 3691175955) (lf 3342691) (lf 3691175955) (lf 3691175955)) (node (lf 1107989974220161174) (lf 112162266251316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16846119115) (lf 860285396368900132) (lf 16846119115) (lf 16846119115)) (node (lf 16712130743) (lf 8707709956493916209164) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483101701) (lf 2056431) (lf 8560181053094384680996) (lf 2483101701)) (node (lf 1319055) (lf 13825761358) (lf 1319055) (lf 1319055)) (node (lf 97926681079912863791333380) (lf 1116988373153087534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1004418178241675324) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3473689) (lf 1044938474622779448) (lf 2885804043)) (node (lf 1368201) (lf 702645109048705048) (lf 1368201) (lf 1368201)) (node (lf 129206509461643) (lf 1117002666804314176) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930661) (lf 1099005865245966440) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187977) (lf 3260743) (lf 129757942218856) (lf 1187977)) (node (lf 31339638579221) (lf 100066027552796) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008919579920498832) (lf 1044909887320743944) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 7718199347) (lf 8707754990291166740488) (lf 7718199347) (lf 7718199347))) (node (node (lf 31338296188949) (lf 3482023) (lf 31338296188949) (lf 31338296188949)) (node (lf 11511308769138242387992) (lf 138550679928886) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 2072781) (lf 1044940127917113380) (lf 2072781) (lf 2072781)) (node (lf 141303956283625) (lf 9003056020057410568204) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13221798021) (lf 8658034753) (lf 1062940778772758566) (lf 13221798021)) (node (lf 6509830173) (lf 981891933230809140) (lf 6509830173) (lf 6509830173)) (node (lf 56630687883271) (lf 837768491032854580) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 13154115652) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932939) (lf 3260709) (lf 15570108472) (lf 42333143932939)) (node (lf 129205167022219) (lf 131951596797976) (lf 129205167022219) (lf 129205167022219)) (node (lf 15906480331) (lf 8043699260418551283784) (lf 15906480331) (lf 15906480331)) (node (lf 1135039063399416012) (lf 6272559592575707807752) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 14161207443) (lf 3490127) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299797) (lf 7379508363183486566428) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728661) (lf 909832137485139980) (lf 1728661) (lf 1728661)) (node (lf 13724918087124272316468) (lf 6567779557548658819084) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1946378259) (lf 3219847) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 16643981376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556818464) (lf 882810541734133802) (lf 193520556818464) (lf 193520556818464)) (node (lf 16980599019) (lf 8560090972305744085012) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 1044928579018096682) (lf 13355835527)) (node (lf 1351843) (lf 6641530507245635469328) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 7600977391653600460852) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 1062958370959122502) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1140973575) (lf 3522863) (lf 9002956967253887303740) (lf 1140973575)) (node (lf 16040452263) (lf 8855247886883911794712) (lf 16040452263) (lf 16040452263)) (node (lf 15906480269) (lf 8265123242996786741326) (lf 15906480269) (lf 15906480269)) (node (lf 16040943791) (lf 8707601867903835865096) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 3473755) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 98967723868206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 860290892853379092) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 6936777489418304241676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 33537051025421) (lf 13087408144) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971869) (lf 117661569302606) (lf 139100905971869) (lf 139100905971869)) (node (lf 942115) (lf 891817741525762098) (lf 942115) (lf 942115)) (node (lf 114852675792889672658419772) (lf 8707773011286746021908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1138823) (lf 1056863) (lf 1062939679261130788) (lf 1138823)) (node (lf 12684861589) (lf 13087703092) (lf 12684861589) (lf 12684861589)) (node (lf 1597507) (lf 7527082325669036064814) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1826872) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778629) (lf 3440913) (lf 9002902918560800620594) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 810727102059282448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50032947060747) (lf 9150503894947532996662) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846266603) (lf 1098993770618060882) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035172900632860393480) (lf 3506497) (lf 115462009143366) (lf 10035172900632860393480)) (node (lf 102816485367955) (lf 9150485864056349065240) (lf 102816485367955) (lf 102816485367955)) (node (lf 13893181585) (lf 105012487716872) (lf 13893181585) (lf 13893181585)) (node (lf 16175177961) (lf 7231970428395444469768) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268893331) (lf 3260777) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 131953475846196) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980386011) (lf 846766896274964516) (lf 16980386011) (lf 16980386011)) (node (lf 16577781943) (lf 107761535320076) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630618117) (lf 2023647) (lf 8707773020082839044132) (lf 4630618117)) (node (lf 1269903) (lf 15033172003) (lf 1269903) (lf 1269903)) (node (lf 15369576645) (lf 8265060175009817395246) (lf 15369576645) (lf 15369576645)) (node (lf 16443547813) (lf 1044940129527726140) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3391773) (lf 909834881834975288) (lf 9597722763)) (node (lf 1908901) (lf 9297861658262689251352) (lf 1908901) (lf 1908901)) (node (lf 8634058123378647646346) (lf 1008918473160097856) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788193594314408036) (lf 6567671468958578475016) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 64325524299827) (lf 112160655638556) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080987069563076752) (lf 1098983321566609416) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16577880275) (lf 115457848393736) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330320810210796666888) (lf 3195253) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 32439015923739) (lf 113262180548666) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266031079580) (lf 1098983323445657636) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 136905708437736) (lf 7231862348601457147924) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2617319431) (lf 17249050873) (lf 7305793449980110340134) (lf 2617319431)) (node (lf 4362346513) (lf 963882483530252364) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 900818886352961588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1062957277017636932) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797105876965343236) (lf 3211559) (lf 1099008059235991608) (lf 9887797105876965343236)) (node (lf 1053944578863022218) (lf 783709902341521432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 8855446071655795523656) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211051) (lf 7453151213295266594824) (lf 7584211051) (lf 7584211051))) (node (node (lf 7748434236364146507923) (lf 3227987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 819740898383806492) (lf 103915996995733) (lf 103915996995733)) (node (lf 2007237) (lf 12818939916) (lf 2007237) (lf 2007237)) (node (lf 16712114419) (lf 90169349013516) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107127827) (lf 3441021) (lf 6107127827) (lf 6107127827)) (node (lf 35738222026805) (lf 117661166649416) (lf 35738222026805) (lf 35738222026805)) (node (lf 2105569) (lf 909820589593149482) (lf 2105569) (lf 2105569)) (node (lf 16846315707) (lf 1062930883168108564) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7453367404769078444074) (lf 7305658333200028598407)) (node (lf 1351717) (lf 9297861653864642740240) (lf 1351717) (lf 1351717)) (node (lf 1477237857281687620) (lf 9298077846437966217268) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712016103) (lf 1004418179181199434) (lf 16712016103) (lf 16712016103))) (node (node (lf 5301723147) (lf 3326259) (lf 9003056046445689634876) (lf 5301723147)) (node (lf 16174669969) (lf 7379517368183718068248) (lf 16174669969) (lf 16174669969)) (node (lf 12322920488879339946054) (lf 9150666047623862812768) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855513644349823500462) (lf 7231889363602151653384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190661) (lf 3375457) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 109962840309806) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 909808494965243924) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 846753699786588172) (lf 2023543) (lf 2023543))) (node (node (lf 10477894764999764770828) (lf 981874338628845584) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138551150198940) (lf 138552290541646) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990885) (lf 12819251250) (lf 1990885) (lf 1990885)) (node (lf 16980599029) (lf 91270471270436) (lf 16980599029) (lf 16980599029)))))) (node (node (node (node (node (lf 155653) (lf 141304224719037) (lf 6936777502612443775012) (lf 155653)) (node (lf 103914386186381) (lf 13087473688) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 123159932829786) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 105015977410616) (lf 1892547) (lf 1892547))) (node (node (lf 40133852274697) (lf 3211529) (lf 127554758180906) (lf 40133852274697)) (node (lf 10773348927598900822020) (lf 9664200720) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012103) (lf 7527109351664846848054) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 1044946171204460618) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956871) (lf 3178809) (lf 8560199085085080240196) (lf 9731956871)) (node (lf 63225610018867) (lf 9150404799263056248856) (lf 63225610018867) (lf 63225610018867)) (node (lf 16040714443) (lf 1564767) (lf 16040714443) (lf 16040714443)) (node (lf 13577380161132323242088) (lf 8707628889501600137224) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12147990677) (lf 3514795) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 131953073193006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844703002698) (lf 1044940126843371540) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 7986896951) (lf 1044912086343680012) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1335435) (lf 115457138689183988937637950) (lf 7305793448880598712356) (lf 1335435)) (node (lf 221207) (lf 548928) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 7527091332868290822190) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 134155384815672) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490069641) (lf 3195157) (lf 127555295051826) (lf 13490069641)) (node (lf 12282290311) (lf 9150404794865009737744) (lf 12282290311) (lf 12282290311)) (node (lf 99740291179273090748661770) (lf 1116994970222854202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 15838576735) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956873) (lf 3227973) (lf 127556905664586) (lf 9731956873)) (node (lf 8929061901273753084066) (lf 9150593950447406153752) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16174915785) (lf 1004413776705437704) (lf 16174915785) (lf 16174915785)) (node (lf 1990771) (lf 7305793433487435923464) (lf 1990771) (lf 1990771))) (node (node (lf 14429642899) (lf 3244397) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542169) (lf 109963377180726) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980336797) (lf 909817291058266148) (lf 16980336797) (lf 16980336797)) (node (lf 66528306077753) (lf 111060070252556) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000343173) (lf 2105473) (lf 8707908128071660404772) (lf 10000343173)) (node (lf 1826967) (lf 16107724912) (lf 1826967) (lf 1826967)) (node (lf 8412634141899923931268) (lf 7379517383576880857140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1004411581708681284) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3440927) (lf 13288128568) (lf 13624270987)) (node (lf 58827831894059) (lf 10201071640) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710733) (lf 1117012562409111616) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 7453115184498247565320) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570256915) (lf 3342667) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286613) (lf 131951865233436) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470404365078690807826) (lf 860280996711710732) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 720660063086346376) (lf 3252619) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399648923) (lf 13422362688) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 11140849702) (lf 778319) (lf 778319)) (node (lf 8389615707) (lf 91269397528596) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4765048839) (lf 1157563659344281824) (lf 127554489745446) (lf 4765048839)) (node (lf 15100813465) (lf 83572547584016) (lf 15100813465) (lf 15100813465)) (node (lf 127008023060679) (lf 1008905279020466228) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 945864786217418822) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7526974222789667537028) (lf 3195179) (lf 8707746011679214305340) (lf 7526974222789667537028)) (node (lf 11142112669538808283150) (lf 6715425574329711493144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906480325) (lf 8265105227498765598796) (lf 15906480325) (lf 15906480325)) (node (lf 7449927727) (lf 6567779555349635563528) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 3408215) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 7527172387765978988572) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1062926485121916940) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 6936723446222775697420) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627475) (lf 3383707) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 113263388508236) (lf 68723570860061) (lf 68723570860061)) (node (lf 827427) (lf 14966669354) (lf 827427) (lf 827427)) (node (lf 2072701) (lf 107762072190996) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155659) (lf 16980549869) (lf 9002812838871671652388) (lf 155659)) (node (lf 103914654638229) (lf 10940022812) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 136354475212896) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 108864469516344) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143287027277828) (lf 3195149) (lf 1098976173398360114) (lf 9740205143287027277828)) (node (lf 1368103) (lf 117657408552976) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 927841584031465526) (lf 13490495625) (lf 13490495625)) (node (lf 9150666052579048063176) (lf 14094426194) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11745222791) (lf 3391803) (lf 127556503011396) (lf 11745222791)) (node (lf 92484965266054652776169490) (lf 927825091357048856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092016033906830) (lf 666607515869544456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 8707664918298619166728) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1677910023) (lf 3228003) (lf 1677910023) (lf 1677910023)) (node (lf 135801968418967) (lf 102266661453876) (lf 135801968418967) (lf 135801968418967)) (node (lf 14698569931) (lf 1099000914557960212) (lf 14698569931) (lf 14698569931)) (node (lf 16712130803) (lf 7453331359479384997900) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1089541) (lf 2105567) (lf 8707745998485074772004) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 13423370312) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 900815587818078254) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 909830485197799484) (lf 16443580645) (lf 16443580645))) (node (node (lf 1812045835) (lf 3375385) (lf 882808885621522488) (lf 1812045835)) (node (lf 8486322024707295297670) (lf 7527172381168909221904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 918844280247222336) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941613) (lf 16376389748) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3162439) (lf 127557442535506) (lf 10805715085)) (node (lf 1482805) (lf 9298275989428408090648) (lf 1482805) (lf 1482805)) (node (lf 16175079625) (lf 9127583752) (lf 16175079625) (lf 16175079625)) (node (lf 7986896947) (lf 8707745983091911983112) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026202252887867526) (lf 3375473) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511056563710617616408) (lf 123157516910646) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16980385997) (lf 12819136548) (lf 16980385997) (lf 16980385997)) (node (lf 13872528070710259515448) (lf 129751768203276) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 13221601413) (lf 8658067521) (lf 882796790993584166) (lf 13221601413)) (node (lf 2214830105) (lf 16913031292) (lf 2214830105) (lf 2214830105)) (node (lf 56630687899719) (lf 8855256909476329340980) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 945863680263340100) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3178789) (lf 1044946171204288568) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 117657945423896) (lf 102816082649227) (lf 102816082649227)) (node (lf 1495254455082844172) (lf 1117024657037197376) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 9298240007368016167116) (lf 8707493781512778776584) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013707411) (lf 3408207) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 6715425576528734748700) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 882810539720867852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 81373255860236) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87971199107208) (lf 3506553) (lf 87971199107208) (lf 87971199107208)) (node (lf 138001260109995) (lf 14630469696) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 860285396771553322) (lf 1827023) (lf 1827023)) (node (lf 8255266875) (lf 7231925398996240449556) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 97867943788586) (lf 11208302727)) (node (lf 319523) (lf 8264825971336519286800) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 7527172400960118521908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 1044943978019749958) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918820095555379332) (lf 3359023) (lf 111063291478076) (lf 918820095555379332)) (node (lf 11745452175) (lf 7896017195049270280216) (lf 11745452175) (lf 11745452175)) (node (lf 15906480269) (lf 9298167931624653324364) (lf 15906480269) (lf 15906480269)) (node (lf 16175194319) (lf 7453223270889304653832) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190675) (lf 3539287) (lf 99516071190675) (lf 99516071190675)) (node (lf 846776247694688404) (lf 9150503880653881835548) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104422856248573974) (lf 860280997248581652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641205941) (lf 7231889365801174908940) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1286173) (lf 1597475) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 131955086458956) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 105015306289202) (lf 942187) (lf 942187)) (node (lf 70926889492541) (lf 108861583835156) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131196) (lf 909817289648832548) (lf 1204357)) (node (lf 12684894365) (lf 11678277678) (lf 12684894365) (lf 12684894365)) (node (lf 96718788228421268288241696) (lf 138555109113976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 516152) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 3326221) (lf 8560172053591711318066) (lf 110511187370119)) (node (lf 56628540137479) (lf 138548129792016) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033081294923) (lf 1135007169977516086) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 1044950569250971730) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3408193) (lf 9003056050843736145988) (lf 1187857)) (node (lf 102816619602099) (lf 1134990677303099416) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893214353) (lf 860277697908342792) (lf 13893214353) (lf 13893214353)) (node (lf 16175194345) (lf 9127264264) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838659603) (lf 3178857) (lf 5838659603) (lf 5838659603)) (node (lf 1107989974220062870) (lf 113261777895476) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698504347) (lf 105014366765092) (lf 14698504347) (lf 14698504347)) (node (lf 16577880279) (lf 9002857861673805905932) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630585349) (lf 2056415) (lf 9002902910864219226148) (lf 4630585349)) (node (lf 1564833) (lf 13826023502) (lf 1564833) (lf 1564833)) (node (lf 11953940559313576148996) (lf 1135002771931004974) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 12616982588) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 3490073) (lf 1062952873400696888) (lf 5033287691)) (node (lf 1908903) (lf 7379400274593406222360) (lf 1908903) (lf 1908903)) (node (lf 8634058124478226456770) (lf 1135017065582231616) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722662989) (lf 1099008064269221996) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1319057) (lf 3293511) (lf 134155988795496) (lf 1319057)) (node (lf 64325255864371) (lf 102265050841116) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080977173958426768) (lf 1062954524547579912) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16577896691) (lf 111059801817096) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 3506545) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 12482773050) (lf 1531963) (lf 1531963)) (node (lf 1679517) (lf 1044925280483532836) (lf 1679517) (lf 1679517)) (node (lf 1153058410315284712) (lf 9003074034455920082956) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 7231862348606289805445) (lf 8657969249) (lf 7231970444888118886438) (lf 7231862348606289805445)) (node (lf 2214797329) (lf 1008913530995081268) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768226848834) (lf 7379535397975390371892) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 14966882372) (lf 15638257831) (lf 15638257831))) (node (node (lf 42332338626565) (lf 3309861) (lf 15838576696) (lf 42332338626565)) (node (lf 837765199679471754) (lf 136349643374616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980237) (lf 8265060189303468556360) (lf 13758980237) (lf 13758980237)) (node (lf 1135037413930598604) (lf 6567707497755597504520) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013756563) (lf 3539279) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 7527082315773431414812) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443400389) (lf 909804096918732812) (lf 16443400389) (lf 16443400389)) (node (lf 13724936101522781798452) (lf 738667308461096972) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3959660571) (lf 3375485) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 16912449600) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585337444088922144) (lf 882798991828877354) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980599003) (lf 846758097833099284) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 7231970447087142141994) (lf 11208417415)) (node (lf 1368227) (lf 6862891436130552741904) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 7896125296833490157620) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044872) (lf 1098987173548294214) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3154255887) (lf 3162419) (lf 127555966140476) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 9150395792063801491480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 9150593980134220103758) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 9002749773083725561864) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321931657349) (lf 3490139) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 100067235512366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 882810540257738772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549813) (lf 7231925394598193938444) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 878300893047848976) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916332548252) (lf 123159127523406) (lf 103916332548252) (lf 103916332548252)) (node (lf 106994141370981130044981282) (lf 909832140035276850) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020102025499227619388) (lf 127553281785876) (lf 14020102025499227619388) (lf 14020102025499227619388))))) (node (node (node (node (lf 1204359) (lf 1007735) (lf 1098968476816965668) (lf 1204359)) (node (lf 12684861581) (lf 12215148598) (lf 12684861581) (lf 12684861581)) (node (lf 565315) (lf 8043591159733843034158) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 127556167467064) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370117) (lf 3457297) (lf 111062620389426) (lf 110511187370117)) (node (lf 10847144912192639614982) (lf 7527082309176361648144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979639883) (lf 9150512902146787754038) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 15570821224) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224988445433233416) (lf 3522881) (lf 127556637229126) (lf 1224988445433233416)) (node (lf 133603213615283) (lf 8265060162915189489688) (lf 133603213615283) (lf 133603213615283)) (node (lf 16175079631) (lf 882810539452432392) (lf 16175079631) (lf 16175079631)) (node (lf 17248952557) (lf 7305757404690416893960) (lf 17248952557) (lf 17248952557))) (node (node (lf 10268893319) (lf 3309929) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136309) (lf 136351522422836) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101288605) (lf 882810541331480612) (lf 15101288605) (lf 15101288605)) (node (lf 16577650871) (lf 8560172032700990390284) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 2023615) (lf 115459727441956) (lf 2483200005)) (node (lf 1564827) (lf 15033720928) (lf 1564827) (lf 1564827)) (node (lf 13490495621) (lf 9150512897748741242926) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 1062954528037240892) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403029131) (lf 3473693) (lf 13153894456) (lf 10403029131)) (node (lf 15637717129) (lf 95667712540696) (lf 15637717129) (lf 15637717129)) (node (lf 8634058124478159274122) (lf 1080976068271767616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148749317144652) (lf 630578718380752904) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 113260167282716) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1099000913752653832) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 127552476479496) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428900450345598996) (lf 3228021) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67623924949035) (lf 123157785346106) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 1099000915631702052) (lf 1826911) (lf 1826911)) (node (lf 140754200477928) (lf 90169885884436) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 4764803079) (lf 17249050865) (lf 107763280150566) (lf 4764803079)) (node (lf 6509830161) (lf 1008918479804039244) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 918833285130879028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 1062972120760156228) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797112474035109892) (lf 3227943) (lf 7305793462074738245692) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 7379481339386699038744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906480331) (lf 9150593976835685220424) (lf 15906480331) (lf 15906480331)) (node (lf 7584211047) (lf 81372987424776) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 3277139) (lf 1220629) (lf 1220629)) (node (lf 134702859460787) (lf 9297978754052024352796) (lf 134702859460787) (lf 134702859460787)) (node (lf 1613973) (lf 9396019212) (lf 1613973) (lf 1613973)) (node (lf 136905641320629) (lf 8560027917512914272268) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6107389979) (lf 3473789) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 123158724870216) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843361) (lf 1004413778987139114) (lf 1843361) (lf 1843361)) (node (lf 16846250203) (lf 103364025614356) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1122313) (lf 3383707) (lf 107763548586026) (lf 1122313)) (node (lf 1315079680977813508) (lf 95667175669776) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1477220814650114056) (lf 8855419039062914973748) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638257865) (lf 13557555274) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154239495) (lf 3424565) (lf 108864805060676) (lf 3154239495)) (node (lf 1974417) (lf 7527091320773662916632) (lf 1974417) (lf 1974417)) (node (lf 12322848423038629232654) (lf 9298276037806919712880) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974385) (lf 7305676339897124077576) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 3408225) (lf 10268876933) (lf 10268876933)) (node (lf 31339772698647) (lf 112161863598126) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 945860935041040404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 882782497342423052) (lf 8121147507) (lf 8121147507))) (node (node (lf 10478020867438799962132) (lf 1134996725959720976) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1135011022429913244) (lf 123159664394326) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876163) (lf 11946156082) (lf 1876163) (lf 1876163)) (node (lf 139105067245757) (lf 765702100364902436) (lf 139105067245757) (lf 139105067245757)))))) (node (node (node (node (node (lf 286725) (lf 17249050861) (lf 7305712384087305895972) (lf 286725)) (node (lf 10537361549) (lf 918823944382414872) (lf 10537361549) (lf 10537361549)) (node (lf 516151) (lf 131956025983066) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 107764957872184) (lf 1892515) (lf 1892515))) (node (node (lf 9739988966106397196292) (lf 3293449) (lf 134151828045866) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 109960827043856) (lf 12148056197) (lf 12148056197)) (node (lf 13490512009) (lf 9150422830154240180278) (lf 13490512009) (lf 13490512009)) (node (lf 16712081641) (lf 1062960575552520266) (lf 16712081641) (lf 16712081641))) (node (node (lf 13892722831) (lf 3277113) (lf 115461874925636) (lf 13892722831)) (node (lf 32439150206995) (lf 9297978751853001097240) (lf 32439150206995) (lf 32439150206995)) (node (lf 13893197967) (lf 134155384815679) (lf 13893197967) (lf 13893197967)) (node (lf 1657386792662171752) (lf 7231925392399170682888) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12147925125) (lf 3539297) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730988573316399126) (lf 136351119769646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287405265141786) (lf 1044916484390510612) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986798679) (lf 1062926485121597452) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597579) (lf 2105595) (lf 7453367401470543560740) (lf 1597579)) (node (lf 221199) (lf 1597504) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 882810542942093372) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490135177) (lf 3277077) (lf 129754318340146) (lf 13490135177)) (node (lf 15503646887) (lf 1008885487811166224) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233316286277107722) (lf 7527172404258653405242) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 15839518828) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187983) (lf 3260741) (lf 129755928952906) (lf 1187983)) (node (lf 8929043885775664726162) (lf 9298167903037351002136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13758963857) (lf 945860934235734024) (lf 13758963857) (lf 13758963857)) (node (lf 8255348851) (lf 7453367386077380771848) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282159239) (lf 3309933) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 112162400469046) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843405) (lf 1004413778584485924) (lf 1843405) (lf 1843405)) (node (lf 70926621024313) (lf 8560199054298754662412) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 13221568645) (lf 8658067577) (lf 9003074047650059616292) (lf 13221568645)) (node (lf 1564815) (lf 16643981347) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 7527091336166825705524) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 909834889686761540) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3473695) (lf 1044943972181000248) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 109961363914776) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928551661581) (lf 1080987063388209216) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 7748263089678137262088) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570453523) (lf 3391821) (lf 5570453523) (lf 5570453523)) (node (lf 64325524332597) (lf 136349911810076) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512451469747699730) (lf 860285394758287372) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867123) (lf 6124985642184786214924) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 720660063086346376) (lf 3375481) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001394393267) (lf 13690830912) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 14966636582) (lf 1843423) (lf 1843423)) (node (lf 8389615675) (lf 8707610881700160389140) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 79187223900077411688054791) (lf 3162371) (lf 129753513033766) (lf 79187223900077411688054791)) (node (lf 15100813457) (lf 6641512492847125954576) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093634) (lf 1080962874132135988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129454243913) (lf 13289119814) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 918813498284261508) (lf 3244331) (lf 9002893916859104002108) (lf 918813498284261508)) (node (lf 11142328850567594852366) (lf 810731500105793560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758931085) (lf 8265123241897275113548) (lf 13758931085) (lf 13758931085)) (node (lf 7449731119) (lf 738665109437841416) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931262867980292) (lf 3424599) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702859460773) (lf 8265042150715703230492) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 1098983321835044876) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980582645) (lf 91268860657676) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627467) (lf 3408255) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 117661435084876) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 1044940128319766570) (lf 876647) (lf 876647)) (node (lf 68727732084845) (lf 8560172037099036901396) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 846766893926121508) (lf 77978150488493595035746308)) (node (lf 10805813397) (lf 10469531676) (lf 10805813397) (lf 10805813397)) (node (lf 1564847) (lf 138553498501216) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 111063492804664) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 3244301) (lf 103366038880306) (lf 84122371432583)) (node (lf 30239724199943) (lf 123154966773776) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012041) (lf 1008906378532094006) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 14093639762) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3506491) (lf 129755526299716) (lf 13892706439)) (node (lf 92487031319406406334308386) (lf 1008889885857677336) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13893214409) (lf 860268901815189512) (lf 13893214409) (lf 13893214409)) (node (lf 132507192107241) (lf 846751500763332616) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691192343) (lf 3260771) (lf 3691192343) (lf 3691192343)) (node (lf 855784546461073558) (lf 12080119860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16846119123) (lf 860280998322323492) (lf 16846119123) (lf 16846119123)) (node (lf 16712130791) (lf 103363488743436) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 872488965) (lf 2105535) (lf 9002893903664964468772) (lf 872488965)) (node (lf 1319067) (lf 13691543628) (lf 1319067) (lf 1319067)) (node (lf 11953940561512800755778) (lf 918829986595995694) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241477) (lf 1004413780195098684) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885787659) (lf 3408153) (lf 909830483788398648) (lf 2885787659)) (node (lf 1368229) (lf 8265123208911926280208) (lf 1368229) (lf 1368229)) (node (lf 129207314800843) (lf 1008916274136809536) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722712141) (lf 1062977068226936936) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10805715085) (lf 3211591) (lf 129756465823826) (lf 10805715085)) (node (lf 33538930286643) (lf 95667980976156) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101141137) (lf 14966390792) (lf 15101141137) (lf 15101141137)) (node (lf 8255332435) (lf 7453376393276635529224) (lf 8255332435) (lf 8255332435))) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (node (lf 11511308769138242404404) (lf 131953610063926) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15101173917) (lf 11006631972) (lf 15101173917) (lf 15101173917)) (node (lf 13872528070710259417144) (lf 134149814779916) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 11074183301) (lf 8658034801) (lf 11140530214) (lf 11074183301)) (node (lf 2214830097) (lf 900827139937992756) (lf 2214830097) (lf 2214830097)) (node (lf 47833655336967) (lf 9150404814656219037748) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040927463) (lf 1004418178778546244) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3195173) (lf 1062960569982206008) (lf 1155085)) (node (lf 129205167055019) (lf 119856968712216) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980293) (lf 1135039055815114816) (lf 13758980293) (lf 13758980293)) (node (lf 1135039063399416036) (lf 9002641686692668473352) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161191059) (lf 3440975) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 6862999529118679597084) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728709) (lf 882782499154460684) (lf 1728709) (lf 1728709)) (node (lf 112434676557187077582389300) (lf 8559955859918876213260) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 87971199090824) (lf 3539321) (lf 87971199090824) (lf 87971199090824)) (node (lf 7010609527555859234970) (lf 15033172032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 105014769418282) (lf 1843297) (lf 1843297)) (node (lf 8255135803) (lf 7305712375291212873748) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 882798990016839722) (lf 13355786375)) (node (lf 352291) (lf 9150269686876188377104) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 8265042163909842763828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 1044943972181205062) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1171471) (lf 3457327) (lf 8707773033276978577468) (lf 1171471)) (node (lf 16040452267) (lf 8043591147639215128600) (lf 16040452267) (lf 16040452267)) (node (lf 13758931085) (lf 9150666036628746534988) (lf 13758931085) (lf 13758931085)) (node (lf 16175194287) (lf 90169080578056) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268876947) (lf 3359067) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675319574692) (lf 9298077833243826683932) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164807) (lf 860285395295158292) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114357) (lf 93467883945996) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944730714125) (lf 734172510832263184) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665309) (lf 136353133035596) (lf 103916399665309) (lf 103916399665309)) (node (lf 876579) (lf 882810542271004722) (lf 876579) (lf 876579)) (node (lf 68727329366077) (lf 8560181044298291658772) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1335429) (lf 1056891) (lf 11006312484) (lf 1335429)) (node (lf 103914386137229) (lf 13087653934) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601568) (lf 6862999539014284247086) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 1564728) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3375377) (lf 8707746006181656166450) (lf 13490004103)) (node (lf 10846928735012479320070) (lf 6641611572038928285712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829174317131) (lf 7527172402059630149686) (lf 58829174317131) (lf 58829174317131)) (node (lf 7181262891) (lf 1062964973599031378) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 3440961) (lf 9003074065242245660740) (lf 9346855575561)) (node (lf 100617462112403) (lf 7527172385566955733016) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101190345) (lf 860280996443275272) (lf 15101190345) (lf 15101190345)) (node (lf 1974511) (lf 1044909887320424456) (lf 1974511) (lf 1974511))) (node (node (lf 5838659591) (lf 3211625) (lf 5838659591) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 119858847760436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 90166329278500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577880247) (lf 7305793435686459179020) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409392645) (lf 2056383) (lf 111061680865316) (lf 1409392645)) (node (lf 1826977) (lf 14631067738) (lf 1826977) (lf 1826977)) (node (lf 11953940561512599404548) (lf 7600959373956556062766) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676901) (lf 12819333180) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885902347) (lf 3522841) (lf 1098981670956531768) (lf 2885902347)) (node (lf 15637733513) (lf 8264843990133075312664) (lf 15637733513) (lf 15637733513)) (node (lf 8043708269824413548682) (lf 927853678659469376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 6051162634893771505672) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1204243) (lf 3342663) (lf 134156257230956) (lf 1204243)) (node (lf 33538661834789) (lf 10469507100) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080987069697327248) (lf 1062924286098661384) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16846332147) (lf 8560199052099731406856) (lf 16846332147) (lf 16846332147))) (node (node (lf 31338296188937) (lf 3539313) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064487979) (lf 109963645616186) (lf 33539064487979) (lf 33539064487979)) (node (lf 2072733) (lf 1062954526426628132) (lf 2072733) (lf 2072733)) (node (lf 1153058410315284712) (lf 738671706507608084) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1105927) (lf 8657969217) (lf 103365233573926) (lf 1105927)) (node (lf 4362346521) (lf 1080971125033140276) (lf 4362346521) (lf 4362346521)) (node (lf 98530627489893313900199942) (lf 8264979113515059462196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 1044942878508122180) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3326245) (lf 16375513144) (lf 42333143965709)) (node (lf 1053944579064422562) (lf 138548666662936) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758980293) (lf 9150503904843137646664) (lf 13758980293) (lf 13758980293)) (node (lf 1135039063399366860) (lf 7231790284410349322248) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14161240211) (lf 3162451) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 8264952078723155656732) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14161584277) (lf 945860934504169484) (lf 14161584277) (lf 14161584277)) (node (lf 13724936103172250566708) (lf 7231862344203410636812) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 6107144219) (lf 3391869) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 112163608428616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585337444088922144) (lf 1004410480452206634) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980598971) (lf 9932570644) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355901063) (lf 3326211) (lf 103365502009386) (lf 13355901063)) (node (lf 1400995) (lf 702640711002193936) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 8265060178308352278580) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028488) (lf 1099000917913403462) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5301739535) (lf 3277107) (lf 129754989428796) (lf 5301739535)) (node (lf 1433745) (lf 6863008534118911098904) (lf 1433745) (lf 1433745)) (node (lf 61028197556295) (lf 8855446081551400173658) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 7231871349203642138632) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339658901) (lf 3539291) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319459988) (lf 102266258800686) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 999917328870719638) (lf 882786897200971796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547829) (lf 97865930522636) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477269) (lf 918823943845543952) (lf 33537319477269) (lf 33537319477269)) (node (lf 138551150198964) (lf 131955220676686) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892581) (lf 909824987639660594) (lf 1892581) (lf 1892581)) (node (lf 14020102025499227553852) (lf 129752305074196) (lf 14020102025499227553852) (lf 14020102025499227553852))))) (node (node (node (node (lf 1335431) (lf 1007727) (lf 7231970443788607258660) (lf 1335431)) (node (lf 6936696433977169445004) (lf 12483584058) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 8264952088618760306734) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 129755190755384) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490004101) (lf 3490065) (lf 9002920932959310135346) (lf 13490004101)) (node (lf 12282355879) (lf 8855247882485865283600) (lf 12282355879) (lf 12282355879)) (node (lf 50033081278475) (lf 9150593966940080570422) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 15570108511) (lf 15906726059) (lf 15906726059))) (node (node (lf 1224996691971784716) (lf 3547567) (lf 129755660517446) (lf 1224996691971784716)) (node (lf 102816619585683) (lf 9150503878454858579992) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101190289) (lf 1004410478170505224) (lf 15101190289) (lf 15101190289)) (node (lf 1974509) (lf 7453331357280361742344) (lf 1974509) (lf 1974509))) (node (node (lf 12282175639) (lf 3342697) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 138550545711156) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794253) (lf 1004410480049553444) (lf 1794253) (lf 1794253)) (node (lf 9150697582724241866934) (lf 9002893890470824935436) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4630683653) (lf 1958111) (lf 127554355527716) (lf 4630683653)) (node (lf 1826971) (lf 15033172035) (lf 1826971) (lf 1826971)) (node (lf 15369609413) (lf 9150593962542034059310) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041038983332) (lf 1098983325056270396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3490077) (lf 1044942872669356088) (lf 11476770955)) (node (lf 1908873) (lf 98966247473176) (lf 1908873) (lf 1908873)) (node (lf 1679437) (lf 1117004865827602496) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408012) (lf 6936606350433440595976) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5570207763) (lf 3244363) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412517) (lf 117658213859356) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618214931) (lf 860268902083624972) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 129751499767816) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330428900450345598984) (lf 3277173) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 131953878499386) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1004410480183771174) (lf 794719) (lf 794719)) (node (lf 140754200461544) (lf 8707601874500905631764) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 2617368583) (lf 17249018097) (lf 8560172046994641551398) (lf 2617368583)) (node (lf 6510092321) (lf 1080976071694614604) (lf 6510092321) (lf 6510092321)) (node (lf 118211393167559) (lf 927840484519837748) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 1098986074036666436) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 3260711) (lf 7453367414664683094076) (lf 112710479093899)) (node (lf 1433647) (lf 8264925054926368129048) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 9298167929425630068808) (lf 13758980237) (lf 13758980237)) (node (lf 7584211023) (lf 8559955857719852957704) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004497941) (lf 3293523) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 900805692213428252) (lf 99517816152213) (lf 99517816152213)) (node (lf 2007189) (lf 14966423564) (lf 2007189) (lf 2007189)) (node (lf 16980549875) (lf 8707601870102859120652) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361555) (lf 3506557) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 131954818023496) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 945860936517435434) (lf 843877) (lf 843877)) (node (lf 16846250171) (lf 9002857866071852417044) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13745036271623) (lf 3408135) (lf 8560172049193664806954) (lf 13745036271623)) (node (lf 1315106070263537698) (lf 98965710602256) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1477237857281671176) (lf 8855446060660679245876) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136905372803301) (lf 13556768842) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301723143) (lf 3359031) (lf 8560181070686570725444) (lf 5301723143)) (node (lf 16107552912) (lf 7600878297068635340824) (lf 16107552912) (lf 16107552912)) (node (lf 12322920488879339945998) (lf 105012756471820) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 7453250292487068925960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147957909) (lf 3440993) (lf 12147957909) (lf 12147957909)) (node (lf 30239992635415) (lf 113261375242286) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 12819005460) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 891789696731381772) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478020867438799962124) (lf 10200834072) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138551150149788) (lf 131955757547606) (lf 138551150149788) (lf 138551150149788)) (node (lf 1876131) (lf 1044940128856637490) (lf 1876131) (lf 1876131)) (node (lf 16980599021) (lf 93469494558756) (lf 16980599021) (lf 16980599021)))))))
set_option maxRecDepth 524288 in
private def p36497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac3f7908b0bde42c28edc12b01cd476621986c123af24948e9c9c5134904b68e9806d209e0a0485e812d0572405a106c06b00d2004470b8e1b0252038c1088205049504b6036904f04da01ac034801d002246fc86b86150bfe17ec70b8e1b05060cb41aa8351067e3f5c858908b06520f0c1e29071049622bc0e1820d025a3e0a140c26d0c2a18f41409016a3ab18f480b51d3803a015c03790c523a642f431a90d5119a21a44c488e311b201b4827826d0c8a107c00891bf21ae18542ff85fb053a0de48e790710d2a17d4395908b06560ed416580af01723e0c865812909b6039a8e9c8d510ea24a420f861508e610d28e8c5ff0bf20b628e7c5f90bfe01bc862864500da413c466886911b2015c136829b05be0b628e6c35123971fbc3aa51bf8c6643548df863b202e18e485e91c9808246e2225c4710895471e4948875238b235480651c38982131c86580c11f05470627a8503218a191402e8458a37f235443a89290c76405c31c90bd0082107430a91bf2196130421b51bf8c76405c31c90bd0082107431690d30c2a17f42fb843508e211cc23c90c51e2a140c037846a92bb25748cc51bd90e226fc3aa51b98c2a40328dad0170d5a00e486b826b0c2a17fc2fd841d085a131c31f91b9236a4674142908b1fae0cb41a8814d065242c41da83c320e202bc34a91bb8596238c4348921086d46e6263841d0c2a235443a8929086d46d613886150c6218b480b90d7067e0a128d7c6630d5a09c430a87450e5618fc2fa864723530abc82747498f3a06ac1c945ef8bfe17ec1ac83c30651112e22590cb235e24a443a88d50c2a46a2225d1b9083a18542fb80ab004e006c8da8921124a24a4434886f10ea24ec4c489a511aa17bc86986310c5618b480b90d521ae09ac34986c1050a12943a484f50bea11ac22590c48bdf46e48da892910ea235449088691276107430a85f70156009c00d80131c2e386c2398479218a3c54235846d09ea042c25285ef0d2e1a4c83890d5018e18dc319901721ae04cc05481a10506092c1aa81c31fad46e670b8e1b007600fc01a8f831fae3c548dbc0bd10f946d620e91b38c2a10da8d7c41d0c2a03047c1803b086d46b62fb80ab0c7a18c431d8637217a434c86b90d5083a1a548d78f830182432c8d98433124221a449d84a509ea46b28d9c0c1219602f420e80ab004e006c70b8e1b08e611e48628f1508d621f427a8fd7094a06348d8c93b13a224828d7c63121a618f485e85f7004e006c8d88473218a11ac281863d217a107486591af086d46c631e90bd083a10cc8d790cb09a22f5a8d7c92910ea23544908869127602ac34b84a509ea46b44579016a35b249443789a50c6e435435e86fd235714d42d38538a35303047c1803b019641c413785f7004e006c14090170c62434c23990c5234f140c23551a58652422a8d1c63d202e468c2ae8fd6a34718d486a8693084218e486b8615015609ac70a8e19007a0d548d18f83017e41c48ce88cd11a621a4438886711c6229c4df82cb0a9e465486881d50e5204fc3aa87ef00b1468e31a90d50d2602ac8c648af807609bc314828090fb006c00980bb025602a443dc1c30382092a0c6c625007e10da02cc16702ca003c126818d03fe22e445d887d10f6230c457822d00b206fa8d0c7410fc20ca28cfc13f02cd467631383550509466e3ce81ab0af146662bf858d21a2465e2118729027e15228cac26b0ab6153c86b90d106aa04fc142919382ce4646469918f9356229a8c6c623007209ac21084c50ab6435c1aa8285119a2344434886f1276262444789a5094a036c35e84f5022a1bf4271854f0a6a122c24090d121a6431439486450be9462e3d887b3108546260268444a30f06443c081bf230b1ebc8c1c8b5130a27328c0c0bf01c51b0e21491808d7f1b0c2f086bea3031aa406584b8a2ff17a4339414b8fbe0f42096c1890046052409680e28293052c0a4824aa2fb1c7c8bdc5b70dad45e647a89d1137145a68b488d8a2ef173437c850ca17709e41b190baa2eb067c0e2517391c224d64bc8934a2e327944d6516f93a224ea8b6c36b0c76451a8adc8691259001e00380050676456a8b5c92d22d327444ca4949936625228b3c9d111c524f6497893c92130684125487990f224228b2c6950d2641ea8b1c87112b945863228458a2bf21b44cb515d8ce617a43a6514f8c5e453a8adc3b70e560c4a8acc2af20bd23de43888f6925f21b44975157928623aa8aac6c122a724ec4e889a0a2a3212438548db93a6236a8a7c4250916139c222494390ea250a472c8db13a623928a6c84f0f59452e4e888d8920b23644e88904a2932714473514784e60a2a8a2c1232287260489fc9b31139437e0d281a900551b5e36b85f90da5324e0d381a300552c160ce819b0055105e07a81208133100c20b4091812202640154af9960a324c1d4839d15f1324e5828c9307362c4a582c3a707320e9458250cf88da143c23750bb829a1ce419350b7a16e433c26390baa16f131426190c0a123131c86f508d88e611e4798500d84d60a02197c32f216e44fc811833121210cbe8468347065e0d0c8065141905e209c0f183d2a27f0cd41a59004a16f42dc846d08d06760d44801508da03a0cdc84650b7a01e422419f90b680e301c403a824aa27b067c0e54431883a10c289dc25f0829) (ReplayFast.packedGroup 6 0x21b44cb917e8f7f1f5c42147bb8f7e20a43dd45f190fa18dc86a80031e2a18f485e84790896001c86584210c2a1304219892110d2262446c91bf21ae17fc2fd8289055e17c4827866500b60a744ae83790e5647ac193908a90fb09b48d445f18c2a000c78a844b000e432c210863d217a11e431b90d5098210cc4938871137e248c4368997237e457486b444b806a00cc8ea90bc800f001c2fe85f90896107420f90bd218a133c2f7c5030971112e00380031e2a18542fe85f9089642f431e9017099e12e480688cd10d224b48e0850308ee431226bd1d311a1112e00380031e2a11e40a7892110d224b42fe85f90896167c8e084b88897001c2fe85f909a212ea0a7c6150869001e0018f150c2a03047c1802f000e42f420e8479086a000c78a80c11f0600bc30a892910ea23540a790d50c6e403480b414f924a21bc4d2892110d226244718007217a10740608f83019641c413780ab004646fc86b91c3236a1a5426b91af2115001e0018f1501823e0c01780cb20e209bc00d91bf21ae18542fe85f70c7a18d480b90d50d2a403446688691312153c86884230e5217d432290c50902469a001d1bf21ae17fc2fe85fb0bee385c001801b004602ac0a785e90bda17cc394872b21a2422c00390bd0c7a405c22590cb019603048388f83007246e4466886911b2238c16582b3076a413c1958379053a0194862848308da15c42b783948897000c00391a32179001e8df90d7029e1ca48688003004617f42fd8007219603042c68f830a9a00ec2b291bf21ae1ca4868858d0be217a430a85fd0bf2134425a84f50a064314239843508aa08368ad8920800f46fc86b814f0e56422c2f985f10bda000c0558023002618542ff85fb1c2e386c1068f83017a02fc838844b097e130486a8637000e04ac80b91992162479446688d510d221d4471892905960ed41948377086a11c443e444b800608347c1842d237e435c0a7872921a2004c30a844b085e24a443a88d50aa63f5c01f85ef0c6e13cc80b91e5235a42c22f7d1bf0cc60ae431f44d78c2a17fc2fd893a841b10b48df90d7029e1cac84585f30be217b42f480030156008c33186150bfe17ec261844b0bde10bc26b90d50c7e248443488e3041a41c449dc6c105961fbc1da90b106b20ca2106c03b23b9053e001814f21aa18d485e893b234a41c405f80cb0419469649d84bf029e435431b901704d6001c00180ab0046004c8df90d70c2a17fc2fd91ed2162479446688d510d221d4471892923de3e0c0608129219603b434b82cb04320ed41db8377234947be49d84bf029e435431a90bd083a001c30a84c321961c7c099843508e211cc29a8503218947b625f871f10261b5a8d6c12923330874076493b829e43542f7c615000618d485e844b085e24a443a88d50c6e405c003900c829f000c0558615029e405c31e90bd083a470c225842f12422494434886f131217bc44790cb019603048388f8304de1a5401d80db0bea045432291ad090e4312217c41d085d17be3498003029e405c31e90bd238610740558023003646fc86b86151276262425284f52332431432284730bea135c2f790b123d31fbc36051998bfa17dc243846a8bdf09bc13890710bde422a26bc41d0c2a26944378925085d053e3568003237e198c13d863f2346053a140c9a113a226220a7d0cb029e0acc827414f800603047c18039019641c434a86630d5a46fc13d863f04d6006c30a85fd0bee191c80688cd10d226242fa841f218a120c8d34003a37e435c30a85ff0bfa17e400182b9202e09ac8cc814f217a18d402390d5005647a47eb803d23d60acc827864705022334469886910e2262426b895d88421a4c2fa44d7a196135c4ae51eb8e521cac8688159211525764ae84baa3d346fc86b80030572405c8cc814f0aba42f28f3c26b00720a128f1c6930d7946662ff85fd06aa0cfc7eb908b008a0534015414fa3c612fc8df90d70bfa17e48f388cd10d2255c0a78043008a3e0c7eb84c32196466425d414fa3ce235443a892911a621c445391e30572405c020841d000618542ff85fd0bee00ac09b814f1fae10d40b2847108e606bc86280a908d604ac281820d9f06130c865414f826e235443a8929119a21a44ab841d237e435c30a814d029e422c868872b0a8e10d42b2820ca3cf0ae480b804104d6185414151db8086476a8f1c2b9202e010420e826b237e435c30a91e3008a3f5c1aa818d125221d446a8282a3c70ae480b804104d6000c8df90d70c2a17fc2fe802b23c224a443a88d505060d5419f91e31fad479613583510509478e0a6908aa3c3107421b51df8d2a1af28e7c7ef0d7d08362fe85f708e211cc23690c4825b06bc0b2409184c20722001c5ff0bfa004400e812d000e435400190b1041a18f485e803b007e3e0c7eb82170122038a106c12d202e00e47c1800721aa000c10690b0800f18dc31a9017008242f2001d1cf20e204b403790c50c8a01b4827806b00d2015c00e80111c2e386c00191df202d000e34a800304da46fc86b86150bfe17ec1a8827f119a21a446c88e311ea0a74165800706f20ed4195908aa39f01b4827826d237e435c30a91e1202e0d448e7827ea3c304b403580690022385c70d91df8c7a42f401d803f1f063f5c09480e30402082c12551dd8c2a10cc4908869131218dc86a85f523b2)) (q (ReplayFast.packedGroup 6 0xb6e13b82da864709e4191432784f20c9a2a6c42b0a9911b6213846c8afb172c2be457b8b9615ea2bcc5cb0af10e3e206838e872710341c9432b84f20caa192c27906490ca613c832885bb09dc16e446f884e11ba235c42708d5119e213846688d3109c23444b9885212e225dc429097515d62e585748aef172c2bb45978b92165a90ec427243947de13b91f6a337172c8cd46cb84f21b2a3a4c40d0e91453e026914ea45b18b43bc522b92fe22c64e588b0a45300fc21a5227827e22ea4b5c98512d524064e58900a44b1d4c21a89291381488e45489c0a4431b143648612a43f01b403c8490a43b01e432f846e821b0434084802a886b107421a521b881a1e4c0cf83928bab16fc42c85d4a43309441ee81d503f9230648f88c0a42f097c903521584c60712909c7d707a117662df85d8a4231bac3748612a41f10340cf838ea41b25fc4e4c9cb1391482e17582d69177107401f8165117610d2904cbc1168d481e2df88590baa21bc04c520588521aa43094bc197a60f745e043d388160f4a32ec32b00560b340f383d48cb3197432c8842862309c4188520384c20712900c7d707a547fe04591fd933a221e4bc8886a2e3098c0e648eda2e223b28fdc0f505d10f5620583d4a3f3102c3eb83d4a3ef1aa406582daa3eb16c42dc853aa3e7211c3a587f4851709cc31d8361051547c630d8672a3df1bdc3798612a3db09bc05782ca98d331a4886847721f931a623c84752239313e7c181b51e992bd623c861b08692b9657c8ae515ea310c1d58c4e95eb0e7c1d18c6895cb2be457a8ae507422b9a8f5c04f031147a641888270f7947760d08578a3ab00ec21b51c9845e08e40e351c384de02e416548e784e6239a21bc621086d46ee26386210d2a107413780af007646ea494c979125147061178239039946fe09f803d06aa46748c88164915325e445448e780960a2a45dc92b11572444455489d87ba09440ee840512f625f44f289d9121622ec40481fd060205741b8478584ba21542df86e1081203d41da897b130227944d988c311da278c44e89b123720ba408f81210e121c2c161864700b602bc01786950c2e0b2c47588e712f22714439898d11ba003c2fa829d03261e14116882503a21f041ea51b98dc2102407a82e6a36b213420a45d78b7e21542eb51b38c3e47a28d7c6230d2a09bc05791e70592459c46651ad92ba216c42151a7884e17342e5846ea34b02e416448f593a223d288bcbeb0d6e303a0e7c1cf0c4e188c88b41cfa05a187c81741cb839608c40e751a382b215321c1c40707054666003892290d3100c4345195806a10ca8c6c42700e60444237517f818212da8aec9e511d907ee2df85d703f6274e4be89a593b222ea4cbc1a10399260e8b8894a92bb1f4c3e8861281db1a8437d40e981d2004c076493b818212e2496c6a5097212d401287d90c25238e113811e91b3075c2c548a78dc21c2a442c0c1097521d6315869d0da121c62df825f10d2175c437c91b10db26144c1486984be1062404c7cf03ba0efa400c05108891b2e3a18159064d0a062fa82810d811ae61a0813d02cd0a0e30e82828be31934032845a8bdf40340a7c08900b3233c003c9d31109000e003800321a618bc85e86310c5a18ac86a91b51f06235443a89290bde42c402c800321a6235443a8929029d17be46a88751252234c43889bf0006434c31790bd083a18c480b80410c2a10dc00190d30c5a435c31790bd0c56435431890170c2a17f42fc84bf0982470c86584bb239a163439490d080b312fc26090cb043a470c00190d30c5e42f4318862d0c5643548da8f8300b23c54021844b825603920a7c62f217a18c420e9017008246ca02cc00321a618bc85e841d0c62405c02086150bfa17e40a7843708ea12fc2f790c4800f000c869862f217a18c48e490168007198c00185f10582000c78a844b000e432c3659071017217c480b86150d7218d486a900d11a621c445388d110de2694466886912ae219c34991bf21ae10fc22191a300b21b042628f830da704c407340598d2609ac2108e151c321fbc2a7855d21a23f5c394813f232a46341aa805903ae1522365c0031e2a112c35c8007219617fc2fc82eb23460b6235cc0031e2a17c480b826b089646fc86b86630c2a17fc2fd90bd0c7e1ae43698283065a0d541a8833f1fae42c4845814d06520c9c1e181ab20e222bc7c18049042e06240e6826307fe1b2c07646d380063c5485e84790896001c86584210c2a200235cc0031e2a42f423c86630be246fc31f844b000e432c21086150bfa17dc35c886d00f211b423785090a321b4c400c8d510ea24a421a46d380063c542f8901704d6112c8df90d70c2a17fc2fd85f91c2e386c141832d06aa0d4419f86d31fae42c4845880110120534193838b108521b60018f15217a11e422580072196108430a90c500ba238c43488d9022a0224442886d124610d2471c921086923660018f15218a01743318491217a11e42f891bf0c7e112c00390cb084224b48b084f50e3e14d235cc6630be246fc274863e8be3000c78a863d217a11e422580072196108430a863721aa1304219892510de269434988d90be21ae246cc615237e435c0018f150896001c865863721aa18f485e847908421304219892110d22624491886d132e46a4136864712ba1d1c339487d9246) (q (ReplayFast.packedGroup 6 0x4c0e8af8922a5a7102c9695301a46a176297fc8b1122e106297ec65b08d94bee29e8562a5f3067c0e452f792ce25fa960d2c109fd4bd64b8897ca5e7498c43452f1813207fc45f891aa5df03dc08f52eda54210d2975c96325d325ec2ec41e183be078401552e7831e06fa462d13f11894b964c184fea5c725c44a652e1935a1c2296fc25d0bb14b76130817925b7472410f52d98f2a210a96bc49525ab1b9c27f52d38fb60f4c968c73d10854b3e37382e6a59b013c8a352cb8ce64b268af88cea58f1f7c1ea52c590ce233414252c383aa0f740ff527787d649da960d245023d1e261f28788a57f03d408f52bd87d64a5295dc0f5023e44fc4c09230878307543e383c0a5731a7c16b49098b96242295bc84d256b02643fb92b393562452958c9110b1105d60ba816b00554abe4b3856ca55b0214090488da2be2232955c1790395492e9258708a553097404292a78bb248ac0df52858dc24a12952d15f13454a1642b9284a50f089c94352a3850a4a8646b892aa28b02148a2529fa286176294ed15d112d4a6e3e784950b154a666498394a52f0404280529584a2481a949c7e10b2d4a46224928f8f162bd60cc856c8f131f1c0ea84051096094c2df897b12fa242c4d289ab07820efc0fe81ff0fee1fd457a80af0d2a1cac09e80d70d7a26848b388f511960b2418887890dca2632946c19f07254a2e2fd8326a51303d4943c09924c6047a942d26913c3493438448c191822782941c1dd0f9e0f02940c1dd0b1549fe18f838ea4fb08cc12081c6a4f7067c1ca5279832206fa93bc84d013149d636f84fea4e7197c23652718f8a162a937c62324db48bc92fc4d70d8125de129925e916f4574173470d916e25da383c70d10321c1a935c2530bb149a6128926790ae0262932c7f7103e1c22931c89f1235498642c8098a4bf48c44e981fea4bb219c4518164a4b721b4478525980360b6a92bd13f02414956925870aa4a726c43855251818203aa927c1ff13a61762926c91d136d22d645a891aa4971764924c86d1369491e4508120a48b252c44b52438dce0ba2920c12111421c2a91fd163124d48f63e28588a47713ac07452398482073291bc5d90fee48d64d5897ca44b48c4905d143024147ee48d886d0bb1479649488c6a3b300ac0b781c8a28b45142ec51d580d201ac12551cd90e6231a471c8e303fd46fe8a29230a36b08b44c751a5823e1c24450c8a1136d46763129224a32b117c2bd51618f8a236289dc0f70241433e42585d895eb1fd430f87f68f0b102c3c2465d84f219724f5c41d23b107ee12981fa8bdf00cc2f749e98c4e4732438c40310e1279e26391d493cb00d457a49e384ea482a4ecc40923f5275e20191b493a309ac8df4437883a10da4e5c41d2329271634b91a491b3170446c49bf883e45824d9c03d2339261631391e4850709ac141492d885224b235cc03f0d710c36138830c84fb09ac13e441988061062173c40905cd0b1e13782c6859709bc16542c984de0b22254c421095125e612d841688ab107c22a445b883e116a1c2c40707090a76136829c853309b414c429b84da0a6a14bc26d052d0ba620482e885cb102417244a5884212921c3c407070d09fe135827e850b09ac142431384e20c4a187c271061d25d6201913a882b100c20a44138806104a208c4030821247e21390ce8867107421945478846151a22bc41f08ad116620f845888bb107c22e45438846150a2a2c4230a89161e2e085868b1717042c544ff8b8a13fa2c2c5c10b09230e48f88c2923b247c48e4903923e240a479c91f11e522de48f88b69143247c450422d930a08b245fc985117d254e4c28952922326144ba489f930a227a45ac9851169003e488800e91af244446b489592222252444c911111123ee48888fa90e725e4439489392f2224a4afc97912bd21de4d98876936326cc4d8495193662542477c9b311dd23f64e588fc92cf272c4b34939939624e24d5c9d913ad25c64ec8970928f27644a3490d93b224324c6c9e5131921fe4f2887e92df27944b7496393ca258a4a5c9e51295242e4f2890a91ff279447f4993935626fa483c9ab120d24fe4e2893e911f271444748cb93a2232a433c9d110cd255e4e88956904b27a4412499193ce20924c7c9eb104926364f188248beb263c2fa498b931a17d24c4c98b0be9232e4c485f49193264c2fa48c7932217d2116c8c904592316463822c9187232c1164881918a08b243fc8c30459019e43f806690ef2204033400f90ee003a439c873001d21ae435800e90cf219c00743bf880a0efa1e0c405078116262e085888ad7170c2b5456d8b8615b227ec5c509f913ee2e284fa8a03171428044a38842128a253c421094d128621084a08a93108c2a445d18b7e17422e9c5bf0ba548ce12f85d4a427102c90951dd8b964772902c277240948062059200a46309742eb486990b221a28e1c697238545fe214917ea3471d0c8d14885885222120c6c41d031948be31191e6a34309e48d04809880a202249dc429127517c620f85f0900310944005189884a46220a5c40b02950bd620782f48a1b173428642d584ee0b5216cc27705b10b5e13b82d6888b109422244bd885212f225bc429096d12d621484b4872310341c84395881a0e521cbc40d072d0f5e20583d687a3102c1e843cf88160f3a156c2750559) (ReplayFast.packedGroup 6 0x471c4f252c191ae40324dfc64508ee017446688d5119e456c443915f137e022c044867104aa03dc37f92c0a877102c20794398d52032c16e53b1881610042078e5f1cea34246dd8eb5083a010423c805d0c8a50e46f5943b1396131c2608d671d1203049d8543b9256248c44488d722be022c14186730752388aa1cc64500ba09c434a900d119a2354467915b1196221c398d15f137e116c39987310e5a022c33886730dbe4da44278e8792d6263a69ac645083e3a1a687cdc32832343c30a863d0c5e18e431a840f081a17dc156806d081617e400d82dd0bf600741958d3500ae3a74733840b081e0b746f08dad08ee00cc754826f0c8a107ca1c8dfb067e0a0c4668e87a2b6232c4df86970d2a13d425c8e86a8731cac6fd4d359a7634d46908d311a2a345c68c8695083e1914135872b067e232c466827ea60f4c1c3395437a59219c2a1ac695119550ce15a8dc2a86300442224d0f9a1e35166a28dc2a85f22a40b3542d8d2e12926a2c2b31a55343e6878dc3105e103441e807d1a8a122ca0f855d1afe1ef470b81b516162bf41d08b1ea8572c7ca12d4251935351603e9419081610342078801231211140088013002a00b402982ad0c02180c32a82dd0656351474e8e671b5a35fc6f08dfb083e0174135861d015e0cf409e92c4a853180425c5425873e0e8c65f4d0f9b860acca128d2b1a1e1114245855d0ab635fc02e84711d3a3aa432294290c32267ca0a8672a85300c4444808b036a385aa13d16312654b2e30e92cb050550966e19423a832399aa10c0330505507e12182350399016602c900ca83b0efc8e14d5194d20e845354d0fa832102c206840f0022004c00a802d00a2011c029804d087a0ab430086030c8219541958d451cce35446c28d0f1ad2187423b805d201a233446a88cf22b6221c8af8459011219c46a9c4f5022a1bf429a4d519a56107c205840d065601742ad8dfb1b5a09ac19e813d1aa20a0c14286271d65354646688d510ce22a406981669a8b102c20782dd1ac234fc6a88d471a16350c6a28477067a017425c828309ea23348ad89be9a8b358469f8d511a8e354c6858d431a8a107c138833d027a017405c8283283721cc46a5419881a103ca0bc65f00f20ab2a0ace171d521e9474e5191807a0d240da9190a8271a143da54118d3a2212a07c0a9281b006c072540b881e1c7c09882fea8130cb4a03d2a323c1501646b8284a8071c8429854018a061b0a9ffd2ed050911563228454a7fb163444253fb80de11b29fcc0b101b94fde40993f5843a0fea9f9c71b0dad4fc610e93ef881620441fd53ed825602a29edc1ed27b54fae46989930e9d4fa661183a315b54f9e09980a8a7cb0fcc59b53e387ca2ed29f0c40b081a4f7e0ac874306554f760238444a7b71f941fd53d9825613ac07253d7a766036a278c4f108894f5666683a319214f4e20793d18e420bfa9e7c1b515a94f36205840f27554f2e5e9839f17614f26205840f257123e6395813d278e0c4447c88f5115226e40b283ab0ea54f1e1d0839f278b05949118752a787085c1fa53c18c7a239a9dfc40b043a0fd29dec73906494eee31b88e6a77302bc06e53b7876e4ed634a91eca767223c46853b18d520b729d7c40b07ed4eb640983f8a75702fc16a519182ca464414153a988ee191402e845aa74f00f40b293a5a3220a129d1c4730c8a47c29b1c04126c54e86329846ca73f1ccc0a38546a73b20bc41e87bca7373114574839f18b54e66417883d0f714e5e14287531326234a9cac80f07ed4e4e3708708a72310143e3898ca71f0f7c0cc878b06060e641c189d7271b23fc48952d18082471c21747418e824b429c5c03d04f94e2606b824f03fd4e1e31c9188a70b1e043d452d582024b529c1c4c71fc9071e0d081c6a6034c043f8532184ba03dc99085d8a70300cc313834b26ff022c02c8284a6fb09649bdc1bd116225fc2ec537990b61d9c3dc5235909648d29bbc8610f714dd608181050055498e9318418a6e707543e383bea5d321644a592e8a6e3169c29a536f90b24b7a9b6c25d25dd4dae3c5819907094da60c887810ad54d9e27686d6a6cb235c46453638c5210d29b0cc9300560c5c1c9535f8dbe1c229aed11718154d6e12981d7249d4d661d1818f0f060e122bec1ab0af948de3e2923697571e043d64157831e06445d5415382ae054c1255127a24e3eb4261910ea6af1adc60a535595ae1adc56953538a9615d29a8c851254f0964953534f83c60fbc10f534d84ae0fa442683a508294ad642687c525694d2e0f183d4a69302149735347853e0bd29a2c35f25994d0e34682c0a6830cb498d832ea67f243448a533d817e1a7c16c526184be4982970c98d25c1238e127889f117e238a99dc0d7049e433c99cd143023d4cde236850ca66b05bc0be802aa667231408f533184ba4a7c090532f93021762996c54b0af14cae02d829ca65302140df53278d4e0b6a992c253219d4c8e02280a8a64313fc98fc95113014c764da8708a63705341915319835615ea98bc1a10af548d62ec92350fe948de4259236a3b347640e681cb02fa2c128ecc09301362c148ec531581524c4e00e8188a55f4abc4a7531191862552987c07d02414c369228120a617016c32391cca6130124071519583424652983d15f13114c16165805b10e623aa954c39b2551)))) (q (q (ReplayFast.packedGroup 6 0x5146a1994411a6200cc03684bf0c46514446a892909c6395c736ce6d08655146a208623289f00cc806544d8c8a19c2a24cd1d00ba390a49ec93d0949511668e84771c85510e9db88eb11264ee2a20cdc3055e36b2736d4331b86506423c84751cd950fe1cf8a8080db370c15a806ca87b32241d18cb2a84704fc9ffc40b081a4f8419587391d35364e09e813f1b264f846d453b1843203929d1c0af0162374ca1d8e46a72b00d421a919901114dfe38c868c80db370c157806c9d0724d44634e7582fe0712738c0d310cd248e01a892b124622248af808b074647c2714c3a307562e8a687c8c90e631a3c368406d9a1e01b4182c3050c3a186c6ce43059cae18a46d9406d9a1e370c1828d151b5a01b472b8041283239b414288d512520acc6988475086901b66e18d0f1b5a0c1468a87311c521074020828511aa24a44f2806c9a4325444b4406d860a34546d68041050a233c8af9419081a103ca278d2100da0ab42fb86011ce21bf43684e718cde19c43d284731c193486020828511aa24a4a0c8d2108e610d2714cdc31a1e39c471482849ce3370ca0c8d0f1c861914467915f1ce234043374e71919e457c6e194191a1e390c322840d081e1bf4680867308ee347403682ad1ccb17dc30086d08e63370c687941928b6370c6878dad0e620c1468a91e51a1e397c31987751b8650646878e430c8a3994467915f0ce21bf436b4e65881a103c14280331a3a1b5403694429c5300cca294dff881610346f6c14d065537660c88bab230606f2642c69d12751cc66d683051a2a1cc4a118c8527623a7269ac05d01153216417883d1cae397c70387b70f4a2e7262ac03d036a4dfa398c3051a2a34d46428731287a3a72398c07d0e8a1cc468a94191cda11e49e48dd9283231546f68e2898ab102c1db849118a93216a0c8e651bfe3212732c2b31a6137fe9d88d35a832390c72b94530c8a1034019847700ba0a1446a88cf110e457c0458673035e1e845728e069a2b102c19694631a6a36746f78d15066e397c9ca8e269a6b34d46d64ded901e4eba69ac32d1a461cc419b83311c4634d49d78e049a6b203c7024731a8c65064a2f8dff00825112182ce75060a0cb4a318d150e6236cc19f8dfe8e630cb4a3194191a4636846db8d930e561cc2691c32d28c60cfc1a58dec9a2b367419f8dee860b39d4a0c83051c86395c6ce86450566347423b8033050a233c8af86731a031e9470343059cea506469a872b1cca34046d09449283239c4182944d1a461a54a1d8dd89a0339946808db70082387c14287a5119e457c9d14d019cca1cac9d8873185663454680864504e2107420087311b4650ec6c786952882231a732d4191cda36cc75782b31a6211d4a288d61098e48bc95089ca9a6b107473a94191a6a39b46d98eaf1bfe01049f08e930e520a1446a88d31252264c21a843713ce27a423a84c11ac238ec6988e83008604ac060821d01c934d620e94191a6a36846f98e7104d601049f08e650e520a1446688d511a624a44c989e5086e1d54a2786b18d62232a69ac4731a3234d46db91e580824ffa69ad3e108e6191420e840b081a103c9d88da90e5234d415686010c060cac011814d05ba35a46c7803f04de1a548f284349a6b11cc20e840b081a103c02b801b003a01b41958d150c12279416e89211b1e09bc69a53b1808211cc9ff4e75a832102c20693b128ae5174a33832d1a3250fc00e806d06561ce472f8e751a7636ec75a8035137e0a12a1fd467065a3464a0c840b081a103c156860306560534a1f8e431b3a35d413f803d1c0e235444382b31a3a51a602e81b5011550fe205840d081e0ab4301832b029a04dc19694691ad222ec6ca81b5287d51a602092ed05053466a0c8def1be6364c70080411a320a0aa33d41928be5184a318d931c0201048068d19937e0acc68c5465937e4032a31c40b081a103c19283230c06007415654618816103472f93bd1bdd517e205840d1be64ef473a545da832516ea2d8e4308ee514aa2dd41928b311cc23c8c84a8af102c2068e571b663acc7578dff083a010439c832506560d8c1968015026e008c6c28e1d050a2354454892902ce05944f381ed036a3584072812b1a614ec6a0c93b11cae39b46d98eaf00820acc698847528a2358426391c713955146a0c8e6d08ea0104a288e830982272c49588d7050a0cc470e5455817e0b72a28d4191cda11d402e8041081a103ca2a900d00222334156915b28a1515606094191cda11d402e8041201a387446a88870112022c08a81b501ca08646c254518c02190449d84f508b1512e05780daa7634ec4a25945128a70acc68e4d238566348aa28c04128320acc690944588e65112a26c041083a513c1389450860b010420e944f04e21304349944d060a514696088c8a89f5064206840f0c821914156806d1a415136260804128320a1446a8929086611cc642c2b31a410c16205840d06120c14642544ba76250fe1598d14a76350649d8943f1c863684a24c479288f0104a22d2ed201950fe200943f1b3a34046db8731288a368a398c0350c8a11dc02e841f04e213043498433124224ac491915b1196222439854458c8a107c138943b1b1e1a54a2088c70e6615446d454438c020ab2a20c03508ee24a421a49bf806a11dc46a89291396131c26089bea87f3944a1ec033083e) (ReplayFast.packedGroup 6 0x59c8f081ed26ff12fc07451cb8086503a74dc01500460392744c40b081a0cb41a483250e72388a736d1e123ae1af2721c8d51beb24a48f04df3843a03a268acd031a2a04c469f4d1580da37cc08a8dcd00820c141a4828511aa234c45488871326021c6fa8e4300da010408a8349050a23544438087125222a468a91e09c8f04dca114d15897e0d24020812927c2102c2068d271a7604fc39c8167065607b468a4e43a7c2102c20681291a4e04fc394919f02ca1d4c3aa81b319070e8c1d588b907ca320a700c8130da922e6180840b081a0e8c1d58c8303aa07fc45c890b077e4dcc39387549beb01b4020811506920a1446a8887010e358415f8d0a9be704c46a44def8b86151a05ac3550169377e315937e9b9b340c1828e571a9a35d46e693d2816b0a14394813f084601b41368401119a235446989571152264c2a38549233e05943a987550f0206443e281d7049a211c3d79187139a016c488822d10ce02d42c54dcd822a0c046e6803d00da381c14288d5110e021c0948d1c810f016c0da80869b9b0cb41aa94609b871a5436083e5238534c639491ca9a070c149f0840b081a42ec6ff931b0e4a1824196835b1a06395c6a68e4b1cbe381c7138d170846374c13f88cd11aa234c46888871326474c15f8d1d0066370c7138e5f081e0bfc37e871b1a62396a6e1c06d00b6452c205840d022a021c6e182c5073e0eac5d083df0e9d0b16036826d081610345d18bb505220b144654dc380da103c14b839f16f134c63f786950d75340e206840b26360cb40208d031a3350144e14d03881a102c98d835b1bfe42ec6818d191a620afc71d4d4587420eac56c4d318e4a0cb43aa87e5008226144f488d51252478425f8d23057e3aba691c5fb0c121b5268cc2bf1d65345e205840f28a9340e206840b26360cb46ff85fb0c0642ec020828511aa24a4417883d086a1ee4238827b00da0a34160870d8e421a32225c05b01150c16036826d081610343238305083a010422590bb1bfe4c6c392832d0506233446a88d3119e232c494899322be1c346b384991a911c36331940b282a01b4323866f23c21d4c3578eb489331e943a9444b9afe0c14020841d00da191c9f0826d1a060a0c46688d511a622a44948993089606344f28e8d12ae04fc394919f02ca232c2a385490ea61d54126819109321f1446c87a50e1a06fa225c0410506235449488a9083a4f84205840d0896355c6b3813f0e72279421a81650656342c23881af1a03005400e93e68897010414188d5125222a468093cd083a4f84205840d1bbe37ac09f873902ce47844f2832b03da12fc68b80150046112a680c0410506235449488a91a024ffc09b816723c207b425f8d149a03235449488a900da191c205840d027e059c8f081ed097e34041958d15802a008c09880e49a031c9439c8d009a070c14020806d0c8e4f84205840d081e0cb41aa8323064a04dc01187250c121ce416e8d671bd63a6c8068d01883a01b413688cd11aa255c46589290a921a5434b91e10afe3ad474484bf28210c16180840b081a0c14196931b28c20d546ba4305a7c2392c2118d4d00da191c136840b081a103c182832326360c9409b80231aea1c94304803d05ba0a0c6e988cd12ae232c2a486950d2e15fc72d8e47115f1384a08430584fe353420788d5119e22a48af83051a3a340437e88ae9a034f84725806d0c8e102c20686710cde11c46808e5f06c61ce46ba832b007a007409f8043025b04a409680a8915f04a417f430580fa198c13d806d02870a34160406d9b865104182861d1a8a00cc69888af00da518c196828311aa24a473694571a9901b64578d3102865104182861d04f601b46e18d4709da34641968d2328cd22be6988d4502865104182861d00da370ca0c8d031bea50ec2698d151be638046f78dcd137e22ba68ac06d1a0637d4269943b1a6251046a2803300fa0c1430e826b1b8650649f09463065a0a0c46688d522b624a47368e43289251149d18e5b1c96374c20f864508b621cc34a8d149beb34c4a208d450066050c182861d00da12fc6e18e471bea11e44e5946312560cb446b82829a0734c4a208d450066050c182861d1b8650640588d03286637cc70094651bdd50ce2108d3128823514019807d060a18741358dc328324f84a31832d0506233446a915b125239b47219449288a396c725864508b6219c3498d158a82232a681c0b1084234c4a208d45006601f40a183050c3a09ec13594331b86506420086ad1a2a0a0c46688d5119e456c443892922be39b46f78e431a065124a2293e10c8a116c22c8d3510ce022433886731c96065436f84f904aa0514427822d2639516646b827ea8a709fc26bc4d70d79514623b8d348287050c698c4e300d9050ea2b8d3128820c1430e826b1b865064200945100fa403446688d5119e456c443892922be39b46818e431a9a5124a22841f0c8a34d49d1845b011219cc12a819110ce045c0a18147118625b49b454519a625104182861d201a34c4a2083050c3a01b425f8dc328322354494945128a6370aa2bc4eb00d95146a2c84329a63370c1599441006600e4020806d1a3a139c68543059b860acca1994511d5e34c4a19944104f601b427283049a6350cca288eaf288234c4019900d286601b446a89291cda139472b4e6da88200cc03684bf1cd9)) (q (ReplayFast.packedGroup 6 0x2d46b68d6f1a8e34fc6a48d669adf35b41b993be9adb4fc46ad4d698c5201041424d498e560cf409e8d489ac7102c9fb4d439a8635bc1aa8e029ac323d44664d49807a189c6a482849aaf49dc43f89129a9b09449784d4b826203a26a4c40b11aa234c454899302ce4f6c3aa4d43867e0cf46c5428f8c52010420e826d051e4b125e0c147178134ee31480412019348e8e391e09a2f102c10e8c8390220fe25e0c7330a910c2e26086930d810a46036826d0816103c14842dd80da09b4205840f06160f7460c829185220a3c46488670d1e02ac16e49cf8d3a1b524afc3df171d22e648e89ce915f137c9fe488590a61eb44e7891d083120de42984188e9b0fac5e140b384da02cc02f800e8beb0da41fc4305881610346208c4307ba2d32162c5e9062102d6205840d016a320c1628d9d1a860c1419685f51b760d8c39c835d1ad20cac72380150046502c6b48d99279a363c6db86950e9a12fc369474d807e102c8f0892b124a22ac8e981670d820fac9f145f5816a0b146a185f5279a363a2fac0b5058a36746418d43060a1d346ff8d69007e102c206832b004604dc00a93e11b521ca419688850ea617d425f84f3031a36dc4958d311156059c0b2824d117236522fac0b527c20b146d487291906350c182832d1b3a1d346ff8d69081610341958015026e008c01f802904f217d441b8db7115e15fc2a4896111562f0241bc0b527c20b146d487291906350c182832d1b3a1d346ff8d69081610341958015026e008c44287550fca34c469d45f59b521ca444287530f420b0c01f841d00da09b441b88411b461a5c68b89270bea257c21a86410c8e1aac2388ddf1b65345e01f918f1783059c4dec1ed01d5257e20e806d04da249c2fa818d0c82191c26086131b6618ac6db4885807e2704454892902ce06340f684bf01d51d369f08da90e520cb420e86090bf6345c6c7874d1b6e26f42798bc10eaa26e44ab85490afe22146d1869712bd342e43388a2937b1d346db93e11b521ca419680051b2635a44de892713261d545e0c7e5178126f630485fb1b521ca4196841d23c212fc4de87550fca348a4dec9b90092345c6c7895f0d2e368c4ddc0c1043203aa4afc06d04da232c3238db30e361b423a6c6091a2e363c2fd860327c236a4394832d083a01b4136869512be00146c98d6906b636643f787550e9a26e44de89291196474c8f084350c9a1aec25f84c108e2368437e8da30262140c29a495f8c12345c6c786950bf6180c9f08da90e520cb46858d6906b636643f787550e9a26f44af91d30a9246cc2bf84bf1375342e30493e11b521ca41968d0b13821d543f28d489a171ca46854d4988161fbc69dd3f51b310c169f0840b081a0c8c98d8325002a04dc0118739277e0c12685c9291a1612fc0c6474d883a01b413689a71382231c35d874d0c9a191c37e87a11b4236cc693c4850d19342e4af89290a9206342bf89bb898222146d143059b7636a46ce8d69007e1c946cc835313760c146db8bc189e6348a4ddc837105e1f9440a875509e6270407588a903da467a162c40b081a0b141918325002a17ec8a34305807e102c1a987ef1a62316463589c107ba50ba162cbc11a2a320c9f0806d04da0cb41ac8305058a381c6b88e131a92381420e803f0e5204fc9e68d311b9e26e44e0869512ae232c49485470c8219340c684350aca3834260847108ce140c70742c5860a0d641968bc119fe345464193e100da09b41628d4d1c96389c9e684230e5234c46e989b90d2a232c32382bb1cad0b16196806d04da10741628d7d1a7e35cc39493cd0fde35b43aa86951372232c15d86471b090b1620e882f0d5a20dc40a832d081a20f401f89bb1a161ca409f8d5b279a0aec3db8de71c761fbc6988d271372305416283a11765349e206840f186a4f1c6154d0b85763a4a4ddc82f0d5a20dc40a832d00da09b441e86630c8e1e943db89bb0e5238c4681c7ef182926ee20e8753137227044dd88cb1252457c0c686af0cdd0c161968cff1a2a320c05a83051b16388c72382bb1d66340c15c8d3a9a0706d46814bc199fe2f046b3940b1d6933fe205840d0e720d841924bc19a2a320c9f0840b105e20f43a28cff1a1636246b18e97007e04fc3948e1f069a349c1ac8e3d05761edc5e08eae9a4f102c20683250bf6239a685cd152816342c6a44d1da2960a6a68ac40b081a0d7c98d4d0b8816342c1ac881307ed342e11a823d1a96087c3a2840b105e20f415d8d610f6e1e949044d0388f222ea5e0c7a517821d4c911816699ff1d14121882f046a20f472d8637268a35d470382bb0572395c3db8d1d038a1e949e74c83816a320c30c86251cae0aec6ce4c83816a0c1430d8c831b760aec7594c838816103439c832506c236b2182c3011b3a51841b08e5e816b02d43148e50816b4f84205840d1a0637340208d151a4e355c69f813f016a359c39c832b1a923a2400a801d050a2354454892902ca10d40d781b508e202a468540b59b9a340c1828d151a4e34fc9f08d57027e33fc020840b081a0d543948285016a235446988a9132605940b387530eaa09346414d279a4e35fa9bfc0150046039a693c04127c24e8c1aa828511aa22a4494818d086a12fc238937f03da467c0b48e13035e06d469393ff808602a49e9c01b01cd4e8e0208e471d120a1446a88a91252) (q (ReplayFast.packedGroup 6 0xca271dc69f0d9d38c617582ac9c4f18748f34e238c760d9c8a34e1f876e470a709c739029a0d8c1944e0f80864fb2706c5c70b9213cc40685ba9c0f019432684589c0721446f5c5d9241a1eba6f3c21b07fd374e0c8825910964dea6e7c4c323c1373624693dc9b77157c40a48ad8b92173425ec0cb0d5212f22b4c7390651159e26988ac89ef15a42b384f909ee46d26dbc01b01c503fe240844481f703ec07f88669b6718ec4734da987860fda6d1d3a502c126462e585c9132136861e183f49a4701046914d9d87260e5418c8d99854e184a6cac101259d013e027916c9b27094c92a4d8f843203a26bec9e90831343642a9231194f492438549e9a4a624624ead2b30fe927060a691ea932310ac8d1490f8c6e4b32486c63711ff0d9496648ad8b92173443bc69d0969202603784688fef035c127884907d61efe94392f08f0f1e040c888530756106448b88b112ce27240df856d08ee1eba3bfc7e103d20f52372c6930c4239b2226c7ad088348342ec440580f249ca1e0c3f1240107d642f87bc832f21743df40fd8c3614cc29c84bf0dfa10bc033d3030ce100b66ce80671b261ca4016826b0c4e03f40cb83551ada07d41808405078226cc46688d511a6459c4ab88a9132615248cf87550ea607bc42387c50fee277c4ea8911121650742c5440586aa1ca4220843d008e00b4009922f119a255c2a4857f09760d5491788cd22de09ac2268f34878307d401680fd1b26189c0cb8d6d00ce011c0098f0105b60f0c79041f581fa364c0cb802d0c4e35b41aa826b0e52011c4d989d1119a2354469914b11ea255c45489930a92151c8cf87550ea617040c881f503de1f1442387811e160c4c1888405074606fc45688ff1216258c43f898d26d60f042b682e10c920efe032829a832f011c0288edc81fb014402380fc80cf011c028806701fb04fc76e40679b2603f4394843d008e014c028802d0022019c7688edb04d6189c0588d950c021a3c21189571196219c2a3856508a635f2033cd9d1b26189c033834104e21a3c394802d084626cc4e888cd11aa234c47a8957119622a44c983110a8e467c3aa875307460efc0fa88470c8a461a0a2c71f0dad019e0cb8d9d0c4e0d54029804700ce051407e868f0e5210f4016842312c2270c46485470ea61e841df864508a60a1430088cd10ce02c479c8ddf1e6d0efe21e80110c02159423680471e61065e0168d9d0c4e0d54a02414584d609bc779869f1dc5019e023805300ce09ac77740678c3e1a3c3948423028a232c033802d0c3e270407e86010e52110421e804700a60044211916f12ae15242a3856508da065c1df886708a63bac797844d8c3e26cc46a88d11126363a1dfc0b11dda3c2478f8eff1e5e0d546c283c3089a034c65341978b8245bc20288090f9e07744878911032e219c058858a832f065c2298eeb1e5e0d546c28c5303ea03fc1164067805a187c4e0868f0e52108c13783bf00ce232a1dfc26f028b23344d98d9c80cf02bc137916723da019c16440fd828a3672033c42312ae219c2a48547032e03f4149845310122434033414590ee0c0400a802d00a2014c0238d990d521a743478729084609ac3138787050a04fc0a288cd11a634446868ee11da6459c465899313d246bc8f687550ea61b943e388470efe264448683be90ef011c0288d9d0f0e051c09f8ed48f0f189c0088015005a01440298047087a3664394869d0d520a1446989930ea61d54423826b0d1e108c46688cb12ae18042a485470b8215943e2846d1b423c043c3826b015e46bc43384090dca065c07e829308a621dc4124da19e0a3ccc057845310cd367602980471ddd36666cc8d9d067e0d047684d9d9daa0d547724d99865a182419483b51b323b441a68ee69b331aa434e83550c4e3b8476993b522ce3656466900c9b27011c7a04d8fa3a635226c5c89323893626329846a9b0b464c9174d7d88da3b626bad4270a851b5640986d49ae70d4c0fc919e8dab1a7c36a4d718d3e1b426b7c61d201935b61a781f91acf464c1424d618d5212ea6a9d2c92019352634984c518a6350c6a986bc9a8702c426280da815b108c0a280ad10cd34fe323805b0535314e058869318a534c6322847700ba1162684c693094927061a98d3103f22704454919e990711dc88f4c598c8e4caa62bc64508ee19ca435c8db10d5314e26284a49883131c2194c35906220a460bc773102915f606480cb07a90dfe3ce857c86eb17e42fb850308d60c1600d84b885bb02c434984c522aa1292148c03900663b02147c147066e0c4c6b0828483ef236c46741f186d2102c10d8c8281f336b405a8e511a7e03e46fd81f1066e0cf46b941f19c6e37ec03681f703e20dec70b41f7808218a414288d51152233446b8dfb1afe107409e81670eea23d420785511d1a1ccc1898311076e0f941ee8de1052230d20f8c40b081a07c207cc3751a8603e46fd41f1860a310462185b707be314207cc62900821074036840b0802103c6a48d8b1c7e342409e8285119a235446b88a902ce07b40fb81f1060a0dfc16e8c53182e0fac1478c5901f216a44618c57130e175216ec1ed060a0edc16e8dea9a9335fc3958629008201b409e8d49050a233447a831106f638126a4c13d0e5618a40208285119a235446988f51152264c18986b91a8f0f943aa4d3f9b5a) (ReplayFast.packedGroup 6 0x4d22797c25b25113a263278e889e3f097495d4f09807240326e4c03d1b91351e3198d469b9f00ec6e74dd78c36375a0cbc40b032d35ce01b8d72861718841854f0582024b5a77fc1dd25353bce12d92be9ddb09749034edd8c523b7273bc1a71ced0a4602082909dcb0f949b94ee384a249da770c265132d279e20e89e693cb10744f249c584de27124d9c26b136525d642c897480c705740314edd808210ca76ac3f707fe078c1eb453f8c3614fa717c6291c5d3b4e0578eb58d2a0b22759c79d26313abe327865110853a5e2ec931f0a013a4e30285fd0d193a2e03b84689d131a6431586129cf701cc1254e77854a0e5272fce5f1fa20cdc7de4e5f869e0ce48054e5d88f211d48314e4f8e820ca2724c2570379298e128825b04ae298a722c6f10c25390607b86df0a0138ce0648595097538be02094069c57216c3da4e278fae0c541f883d304720e3a710c76f0f75384636f8d0c83ff075c0ff4e0d84a607f2705c25d219d07fe12981fe9bf309449614df187420e7c5924de58e560c426eec85104b24bac9b44dd788e648a207ec55b1b8e0acc71f84470cc6124472a80fd1c7d374609f93a69b971ce43bc4d67807a359a6e4c3490509370e428935a9b8310e40734dbf926a23526dec03128d136e619691469b4f00cc6b74d9f8c3a0d248c8800918a935b6a1b82849abf00f46b64d47901e1b3a69cc1291a4b085c9844d078a9a158a4dcc76707fd24de00388a491f702fc16c4835911224da278c635009a13c217dc2fb01cd159e46b8d6e84e3360c031c063009609ec750882d0b8e08fc41d85c90aa6086441a85670c6e157448693bb09e638349a2832d0b7603ac47d87b707821f9400d80bf1cbe48241388e331ba238bc3948757084609bc34b89b91196190432291a71c5520d60318219009620d4122882d0b8e08dc2e48d070b76157c40a836501d203ac011818901420732683c4eb00c530262398e5480c7018c6af4a4784ba46fa4f1c26f0c2e50d24a6c14d06be4a2c9a248c5864e0f5a456c1312301227617e86d680c7018c2b38d831d423a9c031855d0aa6227474887290abe3ab244ece55115a379420e861704de1a544f389211196191c3228e3e91334c0c8f8473180b617ba2dec14d031113de1f08d4684e336f44868e4080c7360c138806309ee16f42ae8db113c61a4c44e8ea10c2e154c135900d0842233446a89291b9e393c7308e450e52232a2dec55f1b0513de44e89e31b4e157c27b453f88f2272a27bc5531cf63a8430b8e8b0e523a8470887a506964e5a031cd830a7e157c03182b91a49018e6c1827113c61a4c05885530aba14fc39884c7113a3a8430b85bd118a2484495892522de22548e98c53094e350c06e86bd0d8203dc12781d70dfe1c043e28121112e22644a5896f134a14042c481fd0c8a1fbc68384f700c514fe6c182710aba22744f185531d0210840588693129a393c2af8ea11c8a185c41685cb1076172473087291c161edc3d28c011812291c29f82af1192003c02d8dbe929b3a846c1827113c6131434980b100fa227430b85c70b9a11e44e589eb124224ac4929167229645bc44a91d318a6129c6a180dd0d7a075c08a8119022e1bf437f855f0a7212442238501129a25544d288f303fa1fbc6e18dcb259e34fa4f1c9e3005e00e469c82b91b71278e2a98ea10aba367c49588d71ade278c6dc4d9f8aa63a842ae8e5d0c3623124f1cea111f639744628e2112420abc15c914b1b9234e462c864700b6248e23c8922913b157401c889c932317a43a948fb8c3a23ea138cd830aba3a844f1889d04e223ee30d86191b3e013c730489d807600bc6cf87318572347a138cd8313c626442ae85531d4223ec49088f51bae10742af889d097e130c6e08e8b1b4e37e4395863704e21c7c39888ca913b360c4f188fb125622542af8991106a171c11f85c91b62243448784e907a62fac5f48bb91bba2f1c44e92329bbb03749dc80ab01623774687c69f05b523ee4f189910aba154c68788fb118a375e7278d9f1be2051c399890f065a0abc705831106f636fa687c9e3132215742a98ea11a1e231425f8e491c9e39146cf8df108421ccc31b827111921c7c3984d0f93c626442ae85531d42171c2e6871f09d214c423884331c92393c7228d9f1be21084399863704e2343a4f1c5530abe00e4750861d0aba278c6eb8e6093c700e4750861d0aba278c6ebd1c71189278e750861d04d626442ae8e491c9e39146f88421028e1ccc19f8e27119a23d4465831306221a3c34b83b51bae278c6df837b1c15231675085c70b9a373c8f08435118a12fc2388e6d826614ca4c8c9911cda243c6d84e6d86be36c24c8c55f0aba3a8430e8039201a234c4c988d51252264473b8dcf1cf638447368e8a9cef18747308e4f1c1639b6394834b0931231673d8e491a4a108c4f2445b84be216420c886f2465018e01d8ea10c36130c2398433124245bc62984f9125622548ad80b10b7a116c02e806301ba093c46281209cc7172c2e6943108d103fe31e805309c603fa72fcead0f4a386a6e0c5cb0b9a191c3228dc1243a398a72dd31109fd395e29f845110cd392e07b93309c8b172c2e686470c8a36fc90e8e4481fb34bc02e864508e6186c2e385cd01fa04549ca4e3f8b9617346e3921d1cd5372e2e585cd1b96487473b4e3d829a))))) (q (q (q (ReplayFast.packedGroup 6 0x22e222ec06508b92a8e02180a894df29bc6a883ab07462a8a537caa914de0e7c5524a7b90963a5a539ca7b07d20fac5394a7b94f60f9c550405980b2022a683c59f1a0d538e231807aa81b0044a0654e18d2a4732a6fc3a918b553767d084771f55536e78a90c508ee434aa6ccfbd00723d32a6bc8471995535686290d308e642f2a69c041007a3f92876cf8f21da130c87054d189863fa2a67c739064d331e4288853198d22e642988b8a99b041403d541196060e8458853d5a8224f52a55c0752955532e02e805b20c1532612f825304b22aca9b0ce7726c1531e87a90e108f23c82a62c62d2905530e3179482a983195c23354b78bee52da00fc01f003600441528c9300f552fe55983ed162951ae58c83ab19b9517ea35945ea97b191c83054bb961e09345b14ae987560e9c57454b9874e3262420c62b290520fe4208833107e20ac7579483296f17e437d54b58c42469aa55c841106620fc41594aaa96702f405d824aa11b1e04224908d0ad952c635182d8a95f031c12554ada4924fdaa55c659055952a6053949487830c541e094a784720e4aa52c4791d91528e42385d891831f140eb88c0a9431a8c16b518180964602a4fc775102952761cd8ba2a93728b45148612a82720ac41c9412a933254c48d54978892176498f9296a92b05fc0e551dd84ca14b437586ed1072477498b51f381ea2dfa20ac6030c121bea0dec15f07ce093420a8917123622c445f81bc918307f446091f2a9270e945ce548fa91e2cc41ee8b8ca9230f9c508548f87ce0f6c59a548d8ef20cba0efc3d103be0f4aa45c1e705b14dae425815f26d552261cb823907ad521e0f183ef062a0f4aa42c27504f20e429b5c24d0bb225fc4be88b1134a06f69b581bca907193c34654818d321b42722c6f51c8951fe18e83d2a4572d141f58c12a34748ac0dd50efa1de468c87240eb8032009c075547d873e2ecaa3dc3ed166d460e3ae93769c93460c7245479a1aa42f42638f82a7b70e649ed5473853e51ca944c18f04b20e6c94454778cda46faa3ac29f277551ce18c8390a8e34c7c27d546f8af215d40d4846aa8db2f141cf8ba4a8d710ac2138574a79738a49e55469905620e4a33c68b0f7928165008a050c25290651e8a410c25519618c8392a37f0e848df546386a6410aa30c341201540ce819847520554abe07b92ae8e871d0c2b1545fa1be15ea9c1cff727063d328eec839230e119c8ee8553038d517606b8fa0a8b7212c2e8545784a629da77fceff25c74b8c782545582024abe0cc84490f164abaa29ce5d20bd512e42592a6a89351241d583a7157d512656283a9171d51161f58b42a8830f0c16b543790a21762a1ac0d7167150ce18a8748844b057c1f6932512fe25f445889a5037608947065431833215aaa17c5230dad508e02e93a9106b20d4044541d905620e43db54198be20efa957d2af0a0150461d5839f1941503e1f59222a8173f947f684731fe950160c89404a80f0c541e0540588924ff63c0856ca7ef21542e853f58cda2f0a9f8cb3307d62eca846c2290a0131a6634908ca04b11e423b9024a7db1914965520d80ba4834a2650b7829206b25e1c8551786176221dc43b0eee18fa21fc777087e18fa7c3c3a5073e2e2a7c0d0b71f0e3df42608f80a7b70f9c91153cf96f20eac55e445d8c9a11729e3c4c1086d24ee26a893aa77f00cc6d3847700ba053a3d6c1bf23061eb20fbc1f705094eee0d583949a3b34744665123803a02a27a1cf43222611d4891411b8bb2450c08d43bf8c9a0efa9d2d12b1f62130c889531182aa4c424ebc25107d6275a9d1d1331f56131c886539592e224526c5c0391b16512a9bdcf3f221e11d488f537387860dca60bc8331056305a9b5c22503f94d6e1e183faa69308741ff40e3817a038a998c047015140ee8168f5f098640ea8ccc1e907ad02368cc808ca30b1e0c8c28f36a633016c8d35169a2d219c2962c85304ae4b1245cc41511721eba226c74b0899423679e908d1e514c461e28328a553063c954530391060222978c84725d71e0c0c791b4a5372144809c2590bb136de0088db697634a6c5d8839917a5081680890131dcd038e10280e2a5d313044e548e591ca0a6a2f8c8e1126a17c28c9c4c509fd40d600991929deb3bd423a9034a5af3bbc814847520614b3e5f083ab17894b169ac938d0829404e23a9012a5870e8456052bb905620e43b686810f6d4ace0188ee8a5370e741d38ba2a5172e7c35b8b92a513057c9bd52878d6e2f5293bc4490ad949ce0a68326a4a705240c4510188ee11e48805223a46621bc4ba520da3fa0222903c7a5226d47c62d585b50a6d47ae0a9854ca3cf05fc1bb51c7853e0e528e2c29f24f546fe3c187aea34f00d48d34489891201bc6c451b389a20dd28d3c089204f46644e54bc393021c0e4d8870287c70f8c1f483db17850f8e5da83e317a93e367c684c11f153d667ac9027098a3d5a7acc4c709823d628d1c4c31f25467e05f80e69a17342c0b35193803602a28c8c151064d24ee282893aa30f01bc235406780ce10ca006c167001a03728b6c13d1bc9271e4e387ac83bf031c16c415b83be056a8aac62328a50a3e399828e9b0b00e46c248f9869a23e28a2c255228927ae31089ea8933186424c46e589821b924dfc621137d418e12b92e898ab0d2462a4f3784aa) (ReplayFast.packedGroup 6 0x385c12555618c561a32438c85710e1557e3c7878d0c25228642b89791142229aaaec4190452245c4589328a5ff096c1cf92ff1e6d488642f92210f1a1d643db526384b6498aaadc7810f5d55663c887b4a4c7498c09055578f2647129fec19127f94ca612a9328916b22d495d555589621432aa9c84f25be25fc4c089c913621ea4aa8c8210e15553e1d58868aa9b422c86b833f202d552e3c8857aaa930fbc9a5554788ce5304aa2c65b1085550e757868caa8309d417a553fa3ee0bd2a9ec07308d154ee12d809891db1b8417488ed25a3213c96855298dce4b54a9482e8a11b1b7c427866d0e1626bc4da8967211954e6931811e9b4700f46d1534384ea181c2ff8273268542364a9908caa6f19b43d74a2d97222f141f48be2945328a4516802aaa6b1ce4195495f971a257c5cf55338d4a12d273bc84f1ced54c615981c4aa5f1d9c715552d90a621c2a95cd9525aa54a64a988f09ba303f475049e190ae278420941698c5237420b1c169000a058aa0dd41b04f9364e42a8d92aa4f089c27f5509a26a11dc8904ccf90aa212c66740878062021aa7fc7112a11539e31494fea7cb1ab49f254d790a2535a663c25529cd27064278cc690830d7c4e0470f8e1e2102a39c79728e551d63c99474a52f1b9c94b55258c463c229ddc79d277524ee350893a9cb7171472d4e57883e395aa91c77506ed468e12c91a2aa4312d4066551f89be4942a8ec6a10969546e5e38bb9167554660df88b50821493692692baaa2f0c549095515a42e2f12a89cbc508b62f720a7c61d08ee01740a75511a35e3c02a87c6570a121beaa86c4e90da15196a328bce9d9749349334ec39d8611cc765478784ae1e1aa84c4e52a11493692694fca85b02e4a16550b9be22f42a84c63529014bb66b4862900824bb2950cd6925423b72a7fc6210c364112a7dc61d0c4618a488954f98e521d52a7bc3a115fd53d602d814ea9b73ef40da9016829f00cc0a78284a9933f940da90bca98b2c140e6408d939600d404647098b661c22a53c03d1dad527e3118284a7ef0db44088372a7cb18840e752c3a42e2b12934c2890ee618fa646cc8d17894956a7a94a6a3934f2c5624709905620e4a8187089bf3215492a49e990ae27a49344dc3a63e4b5267dc3a11665323659c83dd176d22e612888b88e131c240509494982f05fc8e44ab584e60a1c01548d9874632323e7d3cb25862b52384c2fd156a1c2405285a90b6e1b643e78bd327ee2f123e7c83310561dd440a83d907e233ea384cc17293e0fcc1f883d905fa1b646fc85a107b20fc41f994a7179e2f4c5e8884f0bb225ec4c0896f13624f945e38bb5179a1f3c6e188d90e1137e617e8cfb8b4220e467d89191362246c48888bf0db2485c5a18c0b29fa2fac6028bbd0f9e37e446cc4c511b1527e55a949ea977095c1d592baa94f5324a5d4bb987ba2ee260bc52f182d37c6a7d8b44982f16a417e8ab51be22f142988c1707b2526e90b8bdc982f1bd437888331056205460b8761293537c62d482fd0a6216a417e85b71be2529aa4fc8331056527aa53c5b70db22f4c9fbcbcf299221445e88e778bae19b46534df18b520bf436c88391be2198ca6283d9242e33ec48c8c0d1362214c3858c0a9be32ad417e85a90dea20cc41588390eea20541ec921719f6303456883ab27ee153c6f88e77233611b4a6d4df1a42e37c29fbc50918d14b46336870a9be3245c4e494f899f753d467d88530131327e6f88c9f07562c02967d2cf158d38360eb8e0ca577215c20c524b8c524b42924c3a107562bf2041c083037d2c4e9fb8ab7a4921c1a55ac4e9026604d417e82f70d321b44144862b156a2adc1604ab585ee0bf434c86d1296e147c95d8ab50d5a16dc36c8b1324962f3a7d1c4751f45492ea64885124962f42a45c27504e60b02589cb13199a33248fdc259157139d60c28376957321549254ab58b6e13a4099813529ee0bf417b86990da20a2495d862b05822ad455bd4a71ce92ad634c86d1296e146c35686d9107253d4a7f885329160f0455b91fb10a6106404c83ab15722ad255bc85318161c244db891d083202641d58ab9156d522e35686990da252dc28d94ff29ea1b64a4594f50d5a1b64a7f88530832246c48c886d13621c242ec8c0aa9ff53d436c883929fe33eaa32d4651685541e3b487b6aa0b191c96555038ed21ee2a80d24d24cd53ee1ee8bbea8cb0f745de4d9da90a36726ccd48503564eeca328d98a9170eac1d094faa7eb484ca45920099f753d49fa950107824824930926719f554069e58ad4a9ff246c48c886d1362175467d94fd90ae1c229fac41910ae304255cc3dd15852ad655a8ab727ea2ae2a7dcafb16024fd458154f990a62eb45ee9477181553de17e82f70d3214ac368851f296d53d6a64825704a22adaa79c1590ac553c63e281d70b115316419882b1082531440a4c9f9be2327a226c851089953be11c8241019a2c12a76c6a10a0a12d2927c25d249d53ae7d784c52251493e06b924e95572aac1f68a9aa9d3019414e50afa15a42d426090aea9af214ca6b48c187da230253ac3df07d629d2a73c257049a29daa72cc6b073a32527eacfd521120cf480754df84be1762952d2a50d7537ae42887811bd552aea6f8b08a94f067ca554d5182ee480a554c98d0fce1ea2552c315294e0f4a45cc7830742)) (q (ReplayFast.packedGroup 6 0x50e473e8d7f027a0ce49e684c10c421074036826d1ab602c40fc80dd1116224c43388d500b60a1469582b91b59003e0598ea927de02cc754840f081650e473e806d279a356c0ed8d7f001e0f642608d050486091c2008235047a07b44088e1706f61224199837b027a02c401d84c10d26188420e826d01ba222c448889511ea45bc4658867231e241c4d4830d094e314c3e4872d00c2017c0b0830b03ba1b9c0d983af2369003e207840b2872076c6bf813d279a356c1ec8e7d098202cc754806d102207c4007829505261222007c40f081650e473e80b100761304310841d00da09b4007892b23c11226205840d081e30946108c2b184616bc3e38c2704be48d20f8c40b07f5076e05981f11d5102ce310841d0816103420780b31bc250e473e869309824f346ad803b13ce02c4490892b124e45bc4558993094e314c27a81db1afe1224196834106a637ec71b83250c125102244c9570d2601b41368d05080212246fd93e11d1a1ca409f854729f2160472b88cb0ea605943c093fd0fd61924743448991ea09b4395813d1196219c14a8de483b7235c036826d1a0a100435c8dad1a2a37ec39588cb0c9a191c32586491cce3a742448d2b00b6003c0a381db13761d4c3aa88470fce4ac44c749bb8486091c11a823d066a385a35cc40b081a48bc196833f211102ce05995cb097e131c2608d5b1cfa01244dd40b38d2a1884682806d080235fc35c84c713ce55440598dad2b9237ea35ccd7f0d2a1884216841d1a0a01b42008d5b01f202d40258dfb0e5604f41a080b3031a13044de8e7d1d1a2bd445186b903da547a57ac26d11ea255c465956d06262f049cf864d0c960ef4940896515e902ce1a0813d0e5600fc20e826d124224ac49388f5119622ac05989931bca0c4c32486b902ca1d4c3aa81d5077a093497849bd8e56012c34a8621083a01b413684bf098239f4060858d096e140c733864d1196228c4de86b8ab9755446d695c91bf61cac31095cb23c200d4ae6c2b91a55572e34a8621083a01b413689211196191c15d8e9cab931a54310842d083a01b41368d1527c202d46bf8e8d007602bc4f3813f0e522484433916711960a4c769555188161034717832d06aa0cfc6bf9089a63637ea181c30321114b662e592d8a78b1d041954b298e5204fc9e243c58ae611ba110c3c50655048e9ea8b28823b047411081228f5f213c48b8919139226c4aa887aeab8f08e41e94d4d909a075c6a6547f892a4bd2986c0f7261a390297ac5d925ea162a55bc7db28fd26b655b9230916f088445b89ac9307260c78254af85aa030ca5755c58ed21eeaae1c7930f7928263708d0c940f2824503802a963f570ca498b1eab870e9c1d58aeaab83051cab655bf8c3a09faadecfb10f4a3ed2addcb0b19160e6c62e55b98cf61a0430950b7a16e092a9d9c6070bfe1a328e4c7cf2391036601c828527660362adbd3571821556e5e38bef07562b22aa0c6010bf21a32724c2772a81218e20788630dde210a464c68703e921ae3c98392862f0c5c1c7431190a60644724955a85c3029c0e5405380a618f4222414190d60a6a005c03904fa23348b38ed305c21a5431188d123a623d48a588d704da362c8ef824f1092050414e800b00c256dc46441418bd2192c188898f028208b21d7c84d108e0ebaadbc72d23692d3e19c81f9169d4976136805b036a4972adac62309ae5492ad9c39f15a556c65d38bc707422fbaad7c6470ce156b628184b894db095c12d8a6ca8ab1b9ca2a55ab8d2a1b02ad4c64706f619cc4ca914b11ea0a740048310ab4f09bc0578866ab4b059449b808aab470cb4ab255a189161112951c2bf1d4110de95184369a33189c68c94f8ab3f085c472c1312611179e315871b0d9d178639485488593179c2f085df11ca0b222f3d00d1a3a23342f3916705914b2630e8da72592315a68ecd1d2019567612992348e0b1fcc40f870490df48c443792baa66703d499949718f2215d24b2c97112c91d6e3b5875b0c251bde20786f71085566e3298466aafb010cabe5599818a12e2acbc6330d99273e26e89cea30b0e8c8c255958476165a949c1e925251f663ec87dd0c25339e2a58ce6a47f189491f55938ca21e5430955918a96338aac7c8d72841563601d84a3236210caac5d3451af51c4e3898842ab1317142e080b90d2e12a2ac3c34d09315616060804901cd560e06080e6a8430d54a1044a38b8a17042514d598aa63562ac0c5531d1d48fe21a923f2aff1ca42e085c30a8555f6060802aaaf717042e18729086e48fc2a15579a2c655d2250c5c50b821a4c25044558b8a170c22a44a38162128aabbc03f086248fcabac5c10b8604fc2a25573a2b64ea2ab8c05d08ad0b2e1d18672816f459c05b82cb03b2219aab7c63509ca1112ab6c7330621023e0479170aad71a4c2535569805e0222ab3c50309024c9a491c64700b62484491914b26555596029863d228d18c615e8631259a072a97bc5d725ee15b235dc7ef0c3e1aeaa94c1012a51558e2068793108535860658d60a64f01e499353978cfe19e4309407180e20ab2819d07920fe11dc77d50259f363e842398faa9dd73bac8129032a64f197c2354eeb9de23ba42398eea87970f2c9934d678c4e4e5a39dc73f0e76210a39bc3551acd1cd639b87351085490e3eb83d69c3704049214e179c36) (q (ReplayFast.packedGroup 6 0x40aa3b2c7590eca184a3f3d03f0f4a410a3e3d20722651d56579839916211cb66268b03074a324235cc65b0f2211ba358c04f0f7513862708c8481b702c406d464b8076192630d864700cd17d6a1691571389178640695968b271e442bc44a78b660ffa244c25d286d110e3c081910dbe03dc27f8d210ad5100639583352b510fe623c88990a7d0c1e16f8306877b0174211915b10ce15049d443bb9aea4ea21d7c65f0e920ab21bad435150d0c2e2818e8a861314cc17e8530860f34c48b98d3e85c71a942c984ba852b140c993429381961aa416c4247818a141c25b41dd8c0617ec34641db8b2654ca07cc4c7212603e42ae8fd082c30dd428184450022004ca14846a81f303e412384bf098a058400980f9088a42748d9909881f3058401b84c5097e153c0ee81db2016014c07c90a10c8a187c20f80ab027e1ca484e848d01963c2c836805d04de53820edc1dd0a9e107c0b08013097e09ac1aa89b3119a234c4ab8993052a0b8c09f872903b60a4c229854685c7428c31795a0852b107c32290a10527187c39486b129f107762ad90a882c3153c85081dd02c21a3c01b84c5097e108c09f829300ba0a5402980f9213a185c322855b0d5242a4836872904de02bc8e64295a016156c0ed90a8852742640b084bf098a0b8c0ee829305290b8e2fc860105c61204222801108d6140c84e42e38ab6426a14ac5f90c02120402984452012004411ac50308d5077625f81610bf20a520b0c23502c212fc0ee82959b9a3c2a0eec1dd08e2156c09f84c5097e0a5402e90a9213a03e425d84b90c8a15fc27a8459284e178214ac1dd048f120484c41dd8ab612fc0298161088a00b40ee84c5048e0a4c84f95ad21350a4e26281db00b6412484e95672131091e80495ad200d077602e81dd2151058631c90a902c208d62a790a082c3109422185ff02c200ac02b863d03bb402c0edc13f084600dc13583551366361473888cc82c318e431e84c50a9e427409b84bf097615fc80590a9136623344ab85e1214103e624590a4816b1e4c93d40b38f0254da030c39f2499017e1cf92e68017017c0058e510486091c4178235047a103441e855d1c2e1ee40e491c880bf002c2ad8e50801701b41218247046a08f420e800b1d46017c9e48de1016a00ec05780611afe02cc19680f91bf604f470b925d2b9903e6030805f085a03e2059c06100be10b40598dfb01f333fc9f085628167002c75180b31c6e4f246f083b700c235fc05a80cf081608d411e8e37043e2d3a030c00b1d46017c9e48de1121a38dc68a80611bf502d60058ea300be4f246f0842d00da090c2058247105e08d411e840d107a02d46fd80f91c6e0edc0b0804f1c2e1ee41bd8c87057650520b0c00b1d46017c9e48de1085a02d46fd80f91c6e0edc03682430816091c11a823d081a35fc70b81c906f62bdc0da95cc81f3002c7518d631ab5017e216816100be076c6ad80f906d207720edc00b1d46017c0b0880f03b60cb49d741db9b5a002c751805f0c52010414288d5125205846e7880f0c66273c73e405f82c236b402f8dfb008218a40058ea31c6e0a541db828f0aa23a320b0cdad00be3aa40b081db05260dba14ad3c91bc10a4e0058ea30c523aa402f8dfb067e010414288d51252204c3958e2f1ace373c25f8e7d0d3a50540f8c62b0e321b320edcdad00163a8c6ad81db1ac638da0edc00b1d46103c99e8de100be37ec0208629130a0edc466828f22ce3a348e18e7d0d3a22ba0b0cdad00be37ec19f800b1d46102c207816103b6356c99e8de103ba38dc1db8b8c83bb102c9e141db80be37ec19f80410c52076c71b8e2f098639f4a1d8de1076e0a3c2a98e8c83b7002c751840b04364eb20b0cdad00be37ec314800b1d4610b46bf80f9027a357c71b80b390264eba02fc40b081a017c75480b3065a0d5498d8d7e81674f84746805f1d521ca4020862900163a8c417883d016637fc30187b923ca359c2388ddf282902ce9f0805f085a158a02fc42d016a18a4205840d0e8a384c39c8d7f064a391c1ae8d5f1c6d002e216840b081a02cc754800b1bf633fc05a87391b5a131c192832d1c5d003e1968db28017002c0078de101663aa402f8dad0c76018471b836711cd018603682430816091c11a823d081a0edc5d0837b1c2d017e00580cf085a09ec07c8219001e3784310804100be0a1446891d30016033c216827b01f201240598ea900c256ac18584bf24a239f2030c7e502c238dc1db806082c3102c2fa405f801602cc754832d066e345c71b400b801e378434a8621083a01b46ad84c7007602bc02f8dad001607b49dc888b1126459c46a93b51da60774142400b801e37846ad805f1b5a058471b80af0076131c34a8621083a34140368243048e100411a823d03b6459c9da8ed307760ef417181dd245e49b446a889301ba385c1bd800a83bb09b4184830711960a4c43341db881623344d082852b560cb43f283f882c34edc19b9167119a48ba02fcd5b0076131c0078de101663aa4310805f03da058471b83b723750586205836707e9017e20593b92886225471b89a906ce56ac3f283f6801f003c01d93cd1ab5003e0078e37081e102ca1c8e7d098202cc754862100be4f346ad8161009e36b20b0c0b10d260cdc917926d11aa224c06e83e500c315641478e8c80bf003c71b840f0816) (ReplayFast.packedGroup 6 0x646af82851f362354454812c88a310dc2128e3686ff10942af8fe52052114450d42d984d6188c349936505090b2e88c8473057e44920c4c6291a45028e15f8436805310dc0138029097e476c2128429005203ac05184bf0bfa182c2db871f0d99028e01484bf0596109421480a301d60b640c48a272922286a16cc5fd0c1638020f8c351069e3fe20c4c425085243b2075d1271a42440c2628f9a814712fc0754029946216d416c81f1059616cc1ec860f0bfa1094215859f0b4e028c3bc856302ba00a45098a5914a629544258e0d13a649aa014c60f00521094214818906960cc4854912922220ca476e83b5078624846b190868313183c0148425085210c485e83291dba0ed41e1892122ce0dfa051c5a70b3e0f6421284290856492c881910701461d142af8fe5031211461a490bc8313284c52c8a5314aa1604ace40a388561094883842922061e8421b8029003244442b18729031242f43dd834b149e284c5298a551ace028c3428583007227d44bb8a568863422c19f90d686ff432c8e1907085b307c421282d92496438216cc1f105960b641bf834324960cda1bfca510b66284c52c83eb144d0cde21290bc85b307c416582d90b6a294216cc34306a20cdc1a78fd70b6a183c0148021004e0064213842b02f2281c2db855f0b5629848548a5d064e374c1bf8a5a83e30b2c30281f12042286c5188a2707d20f9c52685b9142107c62129029059610dc0148021004e00640f8803b007e3d6c7de8217261228a4051818883e307c47ff8605084e40c4215903d085240dc2129029004e182c20d89ed05b20b6c6119293078628d451c900b093e1274218442f8dfa13d429c41f18c0a109c818842b207a10a481b842520520b2c3078029083609bc05c869703e223ac8e183b50652402c1db9021085e10c60a38431124245bc4ab8867094a11449cf442f884a40a421b8027007600fc7ad8d391f7907c621290290c1624a4217862503e118162149037084a39f481441f183e2410a27cc027003213ac9d841f18c42186c820903f09d220340f842cb85960cb421384f925da40c227cc0270052008400c8a2905960cb421b807d0c1e17f4305860508524bb481b8d7502661494291850f13e629145208a3504ba48c427c920a9a4313046904d75885240dc21b80271462476c6ba4e43a24a130c7d542cb884a40a421b8425059638de30e8a05857e4432165c425065a10dc16582b320b90b2e212842721fa193401380290042006451484370c1e17f4305860504fe0afc05388cd119e443485e8a052296457c1658d7e9bff1a147104df58066188c26b900c9aeb130c7ad4d21898e3e9250bc69309821af221bc60f005210942138e3718d20aec15a92d71a420de421b8f31218a43f48308e87006618a41bd909928120c9a21bc425084e38dc6348437142e4dea6b1d1672385285e3908d74886f34841bc8425084e38dc6348a170e420aec96b826b056a3a4c3078029083610a42158623086e00cc23a9103220e42f482e869306f619348498327065a527c46688cb0e521dbc8884437884a109c71b8c6905764b5c3118d2106f20ad430780291e523c5477c8dff1cce0dec7858327065a10da690c425084e38dc63482bb25ae0ad46b18df51a424dec7218e671e5134866fa84bf084a109c71b8c690bfa1c846904df5884e109471b8c690e4237d46ba937a9beb358c21284271c6e31a415d92d7056a188c7218f291df237fc6bf8df511c1390e3118027084a00cc23a90bd20ba35fc8a588cd293e54946e483431f363f94acf90e09ac710942138e3718d21c8415d92d71e6243f401a8e871aea447c7218d631f41390e3148e432a493a1e212842721fa10a488c8e3718d21c842fe860b097e1304368937a9cfb130c6b18f5a9ce30c541c8838f1062571a733c4291e6a130479f871f1ae9395e2af8fe49c8f16ac1ff4e37942e00a40108027003228a2464c793119137fe01a80411ddd37ee31092e89bc33ca479a84c11e7d36b6314900c9397188435e91d713953616813808a994f20c441387b8990f216ca814a17884e109424886630e42183c2fe860b0c0a291450b85230a4e143c52089f31c2228d250bca450c1e17f4013860b084a181400c84290da228c450b8c23144e28d442b86df0e1626d4436889f12a6537c520852f01ce27cc893825b01ee047c2629274942f17f43058a450c1e181450b86e1194e14bc5208855190d329e50b8a310bfa182c3688a450c1e009c2128605003210a407389f3224e28246538a410b5229326bfc64d29d135d62fe860b2a19358e0138019026213ac0734d5b8f6e34ae41888149a43182c3684d1784ba047a68ac25d26721762682c6e1157133fe24a92e322c1329e35b8a30990f329c2e84c858dbe2ae2615c1a10aed309e18a836e98471be46114c2584ba4892611c427085204442864c21822245da435c31510d52f0635b8ab897434dcc1bb4b4f9eb240ea581c1a103912bde81790c306923faa57ac8070ffe210a579c19f072a196c3ce93fa939f0d3c0b449bd8cb61e449fd4161899e058234dc6990d36210a4ddc629288d24367fc8fbd067e3f4244cc34b068643e244ac79326f11d564a5929682b305648cd472d8e5a1d541cf839b18cd164e0d285929123030c06286aa901f20e441587bc8fd753eca73902d0c2e)))) (q (q (ReplayFast.packedGroup 6 0x367600c8d9c9b3300646cc4ab580322ad200fc019003d3b9600c93609c8b00647224e8980323a22754c01926e905d600c81749d47006499a4e9d803247ba749c01923b13a3600c92108cbb006432e4e87803246b24aec01912b9324e00c8c92960b00645824e7d8032437a015c0190055184e00c861290ef19b49c247f18dbe1adc42487c50b06277c3f844dd89ba21da39fc73f0b1e1532733c01923161a9c3ad4e5d84ae5462342c6851c931e440fa4e4384b61062530c84d14c1036e1f580da86ff1b841bf43af80f20eba059c84f016538de261958c90df097c43743c58cb60f12110c1550441261601c8984811f06740474a6d84be29b2431c5c710c50c5e0d183169c1b13cc6f94ccf90b2333a700c3f12a2d05862408160821b006416f89f10219374e20392ea844b094c1124dcf90a651da0dec3a5037936b61f6936a9b4711dca114d85849a528a6bec3a31e6d35d608794e29ac71e348c14d5f873e4b12611c853237d0e5e4188396943f425c07c8f748c23287c2db8610943f287c2d486109787485c5114a1f947a09e413b86112426287c5114a5f93e2293e16f82fe943f2f0c90b4a19909a3cba1edc2fd14bd0c0e1ed83028703244c8ae891b081203d412d89d9070208b2308c27904e6288c5258c23149e2834771891b122a22fc4d5861114320db41b7815d0e8a036c51b89632432287a308ca231496308c5278a0d1dc624544d5827904e609d419786110e8a028406d8a1d146e0c0c4b18a1e949f357c50f8a4b1846288c13c8275149e2864308830301422872527c27904e6293a181c3990605357e13c82770041308e511827904ee308c1f583cf03c62832308c61104f209cc2ff832d2919308e6118a22945f09e413a80a0942b09e413a920e93e328bc51e8a1505ee27c26abc1a12a95296e3b387ba93e3355c51189f104be175c4c08855142a296c4d8913f04e609d436f913b0e1601f433182c09aaf285417c8a429a9b0f6490b4a5b94b628ca69cd24307e9348e12d8a4c9a4303dc9314c2387be287a5e1ca0d07ba287a52ec25b257528be2d38a15145e0be452e4b6f84820bd252ec2f70b52290c52e8a5b13e228cc52580f710924d7c4da89b712a6247493a8495146e258c50f8a2314c30f7ca9d4a5d8d6e292a52dc1110df2392252cc6df29f9293e0c2836c93db0dec7bc496383d2293a49ac6f305e91b8e4299262861f11244a589630a02208493b41b793da4dba0d8c72b08ea19343128035083a016c136833506f635fc47088df11b624d4443892911ee26247038d35011210cc6f2830f0dc6125c07b81b70362076472d4a57880a2bca4eac6470c3a19ca209c84d13aa104a52ac3e916dd294e00c87db0fbe4e5a4f5c03513d529461298251049e2a9a527c27904ee1f841eb411b84a6035c08d4a4d90ae35f2366c62b0d9929165228f1b08ee438a522c47508e63c8a520c625086928e612985d6946b11dc85c4a31a8a6397423b905a94533c4c2398f16944f11d423c90c693071b844c194fc9437217c34387b694270afc71049c38dc2270a508c85b2a0d281e94b924512f128164bc929d13b127d623c908293e7217c17f49eda28625e24e9c68b1c41273e430946693870a3417449778806075c6ab49758f260e52475c0351b091fd6427866d23091f3612b92ba8f9726343e587cd05011de68b58c568ea74c7c2e945338b6614ca2b6c4770ad9183e92780d7068a07ea305c3e9074e25d2302c259294517f615682c08b731b9ca4b458392a6244424a952724e11606976910e89f312fc07344a587d63532228c261043e113e11c81c8886f157c3dd442b8a6214ec214c1070a19109e34587ba884b2134931441b88924a5a1bfc8570e150cde36f8bc285970fa490b41fd81ee495a096c25103ae07f206dc7c5109a1fd2051d33f1dc902863c983908053452c6bf4027a2de24846e7402183c60f3a00cc019057210da00cc4370042009c00c842b005211c409680a10146036c05481af21a2405c7c1833709f242c44e78fd681b710dc0958f828147028480b80a10852432c0968629007636b446a89291b9d028605080a3086e00640148471004202a408a812d084a109c214841b0c52010480688d511260b2c23991250256409472180da859704b421380290836010408a8437084a10a488c812b204a130c06d40a1825a109c01480a3083601043148425059606bc21b8027003210ac050900d11aa24a4227902506fe11cc896833709d613e487a80e51fea0d0c0f6813f1b450dfe2128427204a10ac88d837f21d213e41a181691fd9113e3148dce859710dc21384290595106e8188473207d0dfe21b80270032109c7d08337843a4f62189c40708060eb2096c425205204b419b911106260cf472b4313884a0cdc888812d205200a42af842504d6534c7f28313119a4e2a189c42b084a441c0a387330852440c21390fd004e182c20d88f512ae0c4c2a383b5089e219c05c82db20f90cde212812d2052189c19f90bd04fe10ac21291070e6610dc46688d311ea264cae0849906f6443415b905c825b10948149093025a44441bf834b066d0dfe2129029212604b4888842b084a441c3948627217a0dfc3a9945913850dfe21b84250f4a2812096c425205200a4238855f29a63f941bf832d06ba114421290e10856441c09f84370042) (q (ReplayFast.packedGroup 6 0x19a616c34d20452b766168add075630e28bbcd1f01cd45ce343885f23d2232432c82aca2db07841254fb1829a00aa7afcfb11ebe185c7ae4fb18c3a188c7d845698ad20c940d190b693731dbc4dc416782ce1d6a048cb05012145ae5608abd158e2b2ca2a8acc97172ec45c58b8f22af0e845ce51298dce4c82893ca8515020e84549511987fe4d6c1b95107803a1532876c349069a410a006c0371152224c00650df82a206b2863c6271a39048e9ea941102453276661839f193942de4ba83950ca21a32851c79128dd428634995b4a13f1d6c2e5509d8192031443d509b86aa43e2845c741064d42261ef8b349807300c5f18bfb171251545d94a538816294c4165087921a0d5419ec33d2151420e19e8349211540ee0f381e50055409e3dc878d064d15ce2b992fc82eb3c8423a90e881cb01240e081c31a3e05d4072820113c93fb61cf83ab1935370e6e193249e6f10340cf824a9d5f042c08185389d5b05b40bd810c9d4f05fc3b781cb06ee0af43dd47dd895e1f74aca850c82eb062c68f804902ea0392750c26516053a4608682f49d0f0bac1494e818a06487273dc57f0a9939b63129228818f031c1254e6b8ede28ca733cbdf17ae398e35b8be29cc30d549764e558f221ef2727c1e7049538fea6d8eee80c7018c73d4e2580c63fb2389c0630e25385e0318e668d37018c34d4af580c62bd26e8c063216d371e03194ae9b63018c9e246f780c61bda6c1c0631c9d34be03195429a3f018ca59473580c61cd2689c0632a8d01c6031807099ff018cab1487b80c621ea604c0631d5d065e03181968e83018c3a0415380c6054a534c06325a5279603191d48cb3018c32c48bb80c63a1a421c063231520ee03191b68293018c0a4482d80c6210a125c06304951cee031873b23d5202642e86870ed22844418878f1e6e20522e6c8130b8d172e79a87b8893f018c100925283df018c73d846a82cf018c3518e66827704ec0f78166848b0eac22d4063848a11c424f842d0b9a172c03188091cd6302495145e58256363a122c5e5048a36c22f2c2b900c5177e21692fa8b8f13a436b4245848a127e72a80630b8e1734271848d1cd903660fc80d8846f00e49eb40fd8c9a232a031cd2f01fa29a411b803300c63ab424f862725da0a1472a88d50aba22a467f8d8300024e0211bc2371b611726467915f2899127e69785cb0b9a11c424f8ea108ee11e47358e5509c6119c2fb8e62893f11c424f8dd089df00cc96544dd89de462224fc5c70b9a138ca01424580c64bb211bca69057608dc1578dc6846f03f441d882d0f6e08dc122828d072a4722124c72b06f645b48bc9586847f248c21a4237848a08dc0e640fd9a5e154474880fd1d42156c6e8855f1a26018c11f805b1b0633fc09f95a4847f157c2ad8d1301fa3a846e88d1f0846018c2e485cd1b0633fc71f813f117601740b285e50bc6177c31088a31d4e456c4ab886709ba11642a4849f1d0103f668f80fd0492091411b823f1a5e27944918e169ba311c4813903b1cd53636263924a9a7b16d41ff4d1f8ab63952225c03308952f0e01182da80c7018c534c249048a08dc11f8e1685630044989427194d20e6453540639b1a0aec6c6832d1d42018c138834d1c4a37446e38e3f2aca39842398dd7125622241588d1f178634f2712c83b048a0a341ca8d8d00c620b411b81c90f7a2be26dec92313c916f602280a70b7936366c68db10692360a6c6c55f1d5a0d2c6d84bc38062022c6de8bc29a3f389468f8d8c9af304fc1aa93a69a3300cc68c4d1f836a34f2689cd1f007e00d46894d1f9af200c468f506d86f657026bfc37b1afd00a601488cca0930e6c6474cff8492091411b823f19fd40ee69784751ca9409e2e585cd2b353f2e33e86129ee300e46b34cff9c2e34bc0da8d82963f2c7c65f8b0b075231725e1c05b1c7d2ca60c8937c94bf18242fd86d0949f00449e94a4b8f1650c2389c71d0e251dfe3b6875d0c251de63bc93a88a430d340da8b28834b14840d2857683d307a43f0877f07a60a4c3659292947b144c17f4a3780fa5252519c6870f7527f651e861107b2488c51149fb9eaa3e2419f8f7093f30d547e543818f221ee20c5ca5f031614741c049f78cda554a4f7c6b7249925de12788c092c7063c0c885f0831727c40c586fd149d062e0c58381947a18441ec8bc28317290c2d485ab031618441fd89630a5227ba0c5c5ab13ee18441fd896313e203d420485ff0c1a28dc5068a4b1466288c2e087c503ae093c77186e7109a25dc489818b131a1dec1c08d9d143927de1ff861093df27c44fb89ef13f227f467f89fa9cf701dc73d48e381ae238a691c3a71a450e5ea43831519260e5a4ebc26125b5043e087802a8f2b075c91e939513ad094e0eb825325e90bee05f933d05f635c2290c5751d661e5419344db8182013426d80e70c6a1a7429086d08003000400481649d073a0c22c4549827e15223eac7d51029318660c8c5b18be310ca2a8c608b071b7c2c150098f8a26344bd90cea00f09aca0d4fff84aa021433bd24725a117c62f88d7e8ceb19dc2ef86749fdb195caa24feba2e60efa3b2c2b505e9006600c87649f4b0064adc475b80321d6a7d0c0192af91f6600c87d89eb30064ac941e18032078279bc01924413cd600c955e9e63006494c4f2380325312789c01929dd) (ReplayFast.packedGroup 6 0x49fe99f8ac4a3f72fbc5648bc7048a2faa006c1f90019466637091faa06717ec3674e8d8ac616642a64d99a9b200dc7ad4d19a5da44321a7c231043d03661a780d884930d341244ccb869634622f9c4c70be5018612b80608487090c8cc413b806e04ea3b2c6f90ec921de427887686230eac18849cb8f3a36623eec6f10fb9068e0d1927e89bf137cac243c580ee0f12052c09f012e02940c5802a8cb30a3432c414184da05022f9c69513950ef62f983bc80c31b8403040b784de02da640cbeb08b62f1a5b2d36b17a52c5e17e818b1d1908861b9822106ed23066368cd919ae2d9458b8cd3049a23025b8cb7119020fa41f58b5687270e4ca428c92990331941f68b6296e32dc466583e719013cc6a75913699d70e3c1ca827923dd326ea428f308b2f153c2cb4b1b874a2c6a63bd033073252e25b6cc7716da311c8ab8c5c96db322c64d8cbf27b62db2645c3a7073a322a63bcceb18ee0e9c65d4c9fa02e26ec85e4c8f993e323a824d04916034e64578839916014e661cf83a518952bee9cd8399074a2bea811d02300324e629d6c1550495231601181e711893c6678884c71e3105b60b681c8917331946258b9d11722d5a940d0f520423c840a790e89e733d6c26290369d8b211c3a587aa9d1b3a349404b0b84b22c2a638cc711d8a13047664c71898e130c79c4b5396a6316c1f58c70a603212c98053a7978a2f841d38b90a73f2f849cbcbc507422e92524ca0114920eac5115395a8922b54a498bd2a70b2b4460683ab179d2a6654c882ca5eb4bf497a53658b4a30124afcb9f26ca2e3a1f1c3e312bd2b0e5618ac4a5fb4bf4a3d8bd4a7033cd4a9752f5a5ea2e6299ed33d179d0cae1b983f106554df606484b6a6eb408471790e0a6274c4c5625373862a4fd29b5cb4707d630523a6c3dd0e994d961f58b3082ef05dc0e553618fae33d29afc45b18194d6e9dd8bcaa67f116c5684ac395ae0f7c561533da88a303a99cc3df177905c60b8818100554cd6429884d18294c4e56b83eb15614c265f183eb16714bf61f483e716913d664188f58a5f705ec0b6802aa5eb2e3c5cf940f166134e669c83fea5472f4c90b8c0c83c3078495152f1a9362f1232cc06d0cb14bae5cc845b171d4ba6712900285b3108416c52e784b22b12910c6eb244143765f59217178d1c7611c80cd19251c4e36486c50e3a1c6c79a90dd0ff21c4a971c3d503ca422c1e84e5d831e397296dc75b0f693f261108fc8a5b30ffc1fd928d862a4a32969c5bb0a9e4a4a3ccc03f1e8911963cc846494a73cd452952c58816092a8b4c077034211ba0a9c64722d231620a4c14902a6158a958c60108dd372e1ae8dcaa54740ec1fd45218062148294ecb05005605240e4509198ee116c62e4f8da1223e32924c63908894246262909099ab42d47bd84c7215932b666a9217195933e666b874b19b11cfe39f85628f3f19443cf4cf590ba205264ccc9916362bec1d08b0899571e440d64c3f99f233d46558eff187d3266a1e839f0756326276fd42b1dbe49245854edf9dbe509294cc02305a94a063558612a4ef18ac3684d2f8c4a18a49f290468ffb18b43fe8d2ea4eb0f5c3ed8ff2a4e30304286526d859e0fea92ec1b502d1494e18a83faa4a31e44643524f907220ac3dc52478fb61f7c7d2415982b21d22921c83d048615ea7acc6ab1eb148f60b9802aa44b0e4486fc831244943268608f1908ea43226e3d0df1b8d48d634e8f12a4531a6c36752258d5647ba8ccc15121151f863f09198a4431ba43ad9412a3a3004407348c182be230280ecfab0f4a3eba801c06308d93ede008801b23a2451a038c65900e1202e401880a9f471dfc3db4f97a03a400c1a08fb69d873e5c76184791f45486679f910f08f244ca508c7931421421e42d8cfe9f2f3e5c7ce84771d81069636581a4a09331948248b0e95334b643cc8612889b1e0c1ce844c921b243484394612085299e54d8a67073e2a6258acb1519a111962328660a42353747644f7f8096467a647cc8f1efe3322906ccaf010a2c3a903c25914d5463600c941c8ef31e943bc4ff38fbe184a7f7c40f1c4a46327f6d1ad1e7d313e6278ec89017202c4164edf9fda3b7a7f0d4d11fe53d2e7a48f5109823d2a76fc3a319153b66712846a9daf3b5c7f38edf08ea3fba76bced708f211cc76c4ed79dae11dc7f051ef8f361e5c30943c985be27c420782cd07922c141254dc1809a37028f5c60906551a96352882ca3cb156c3dd51a3a346404a24cc9930931476681f902908e640c2880ceef207e11e481450df8792092a819cc89073a32ca7e4d0df04953dfe1d18b0e9e8708cc1208ead03893cce7e48f209e073af47be84751efd15ce03b8572985342c487a87a521f12b86614839f15c13bf67a191011e5a11cc79949f5a0663c0c4fa8efc9e0711cc23a8f02a3af16d402950dd9e6a1eda78eca451e3a43728eacfab294a3e6a200c7a50c3210028e6c79f15e946fe8d690d4a377463c4188a10962b32541d18b14a36f18dc71d51b38d620b828d6c1b51fed3f260da8fdc9e033c040da8fc889c30a34036874107161a6c30944db89b613828c7c7692317216c40a51899062209c3db51858426081c125518388ee48328bcc349274d43ae02684e7233d1cde09f87369e3b43ac23c8f1ca0473cd445d4c398c6a139436840678c36))) (q (ReplayFast.packedGroup 6 0x1bf43908b1b198242441f48bc69a370be45928ae90dfa1c8458d806710be14942898d1b2ab216d45b892fd08b6318268dcdb30c951bae68d8e508dd30bf40c586e90dd64632389c7130ece462467a4d1b80da346c9e98e1c9ef33ed47b484011ef1437e56b947d17a941de12a808501ea482ca2d506795620e7c5994cc9999229927f5cac91f232f1c1cf8ba69e330be41494ced97aa116c6074cc19982116c6764d1f9a3e2b42788c3cd0fc5381e89d91f3024137ce42f81f523d231a43c88d129b7b4b0c5684d1f979e0e7c5d64cc9a87e2a125b4d46d158d1a1634281f50f1e509258ccb19242e2c2258dd0b3215a3c3c23c8f9095d31c84710806689af1a5426b473f8e7e2ba458d8b9c96a702ec938435186a2430a555c475218929de7f58e0691f729cc5558a7691cf2da45a943c59e323af2033c71f00cd0e5ea358cae847f3eac7648f9b1ece186c01a823e80cf2c9415d88fb072e019c1e28c69239250f4289850322711cfea558cb2872f019c59283c505fa062c15d88fb05f247249ca840d27760e5c18b828918d250f439187170a06437c91288e7105a0d7c39f48fb80ce0f1496748e78c7636cc1b09224872f012c0c580bf11f646049d585f9072e239a033c71f164a0aec58b8b2505761dc40334c3d950a116c5474a35a17e28d47884067964a012c15d806689f3084c68f406785fa1bf478a904f217a434c8ff80350c8e030427c8066964b1c8416043c58e3e0f1238ec2410e391e265428a93075629923b0d217257d0f1617c87170a322c946f983c507b21c8417e818b058247249ca938525460a241ac921710a248945bc8a851792124c894473b8ec21e2439d8b0e8f130ea41d28cc888cb12fc7c085190d850f1623287210a3214943918df3187a2c9416083c50f111f565e48b791e0a2f321e2d1c9272a39c423886fd20ee0f14561818520ce4e0ca218c4e8f131c841608b25187a1c8c292851908ca47249ca8e710f120f1624880eb0faa0d841e247d599ea1f54a994789a72a0cb49c282fd0dfa36f49049313048a1e2494d4dbda42e36f495fcb3701ae2a1283bd07721c243dc79085f31f1d37ce292851908ca1b0c0758c3d8a4a47ea592c72108ca2c5e37e864a88cb11942928df288cb1c8417c8b170e461c5c23293948ec32e7463283ab15e11cee1d38b2488cb033c160804b05fa14940748f7f01ce030428c846501760a2402580cf0316084c10c876121be0e441458761081a168c39d85629863345c9b691f28ec329bc647825d1862174e8a185d288cb0bf49dd846515ca29bc6478761186244fc4c0923328b612246684c3184ba4afc9b68c311a8a30f2a62c8310cc11e2659b8bd5150a28845da8a250f112c5e39082c1009611c417e86fd0a4a039c06091fe8ec30bf40c5828912ba2c5c3b08cf4a3ff434c78a904f217a435486580350c8e13040334f91a1663c3c856904b006a19226decf8b1f223d946de8ebe86570cac1bb4771a1a63c5423c90bc8ce347fc338475f8ebe1dc430944d78c46135c1424ded86de37b41bb417582ea4382a5cc085036d52ce85e8f1521aa3e0c2f99070a96342f49259016a95f20342e354a58aba072a962c54b0ade4b12a51c5ab01d1525e40686d6a92704c4a48c21924751ae628b86b89be70bf46f947e38d4e1f8aa46d327287951ee2d486d6a8ef0544193546789da467a9e1c9bb2159226644c93c2a2d345a424845738ae614321fec2d307f9518619683fe9c2f09dc70b5239846648e2a2cc653200536861ad8da0a8a7121403d42d185a20bd2a24c6f918420444a9f544781ea482aa22c3150721510e0da84c71e5150f69dd84671d16196c1ca543b9ae2520417a5067a2663cfc8878dbd20cd50e614980ea878b0e441e2838ea86f1be4a1451d188da006c8e854358f2211b2a18c3910ae60e3a325cf1521a642f423c9479209e434c7c1864b217950b617e8db701d2144c2354c83a266320c79f542b9dde11dc818542982220bd28e8c2fd08ce11b428991d0a84f4b1c309542589221464237542389aa039a652c2cf1949506e31b8d70a82747bc1c85411843a503e2758d4aa8131a8c3538842a80713b46a553fd842e352a9f7c23b05e94f6e27680e8a7b3139436b4757826237ca3a8c7570bc61d4249bc93702c548f60c3923ca7af152c94953d5a43a12429e9c64707f14f3617794b0a7930fa491153c5a27e105a0aac15507a9226644c9021068e410a9e1d01721620d4486b53ad82a20ca22c9c3270d96164a5b4cb69196a0fb45af513981d647ea819d0fd1c0e41726b6c609206533168868e2f207d2da61f483e716d1330e30e86471ad93296086893498f7330c6198cc51dfe32925aac6272271295652a8c5d16aa0fac63d4fe3981e4ce45e74b6182a2197252aca5519820fb45b04a5587ce29522c3c1d70b0d0d3e11c834e84130854104824a8b2316442b14fe19072437a0a8c15127593d2e43095c2905f20f441787b68ff32d3c1a48f4b1fc213142638fe28d9f18cc34d87f90d9d4b1635084b49aa7533c39c86a582aa054496283248b2316442a646a18d421a924eac9d50c3a354a9dcc14d29e54ede2a78576a67f010499f52b7903e4ada9d8d30917894ebe2819429230d4e661ac838e9a0f4b2c88647438e86341a929c37724a60dca3ccc03b0f314cfe01c803d1e91) (q (ReplayFast.packedGroup 6 0x44a689486371ae21b5c2d4853705fe0abca1b514785823ee614f82fe94d335c4a408e6514be062c19484e114d208ec7dc5139a91e2e3a894c6d70b52448e0f88fdf973a2afc5cc8245171d3f0614f93ba9f7350ec17f4c2d9fbe3f046168fb89f830d1c1a28fc0907b20a441e50ab814e4aaa84dc5371c8b12142864d75812e0a940d38d7488c347bc3098e450cfa0a9c2308660a1330974a2b5091a786403a7efc34906860d2c7ef4fb7856a487c1564fa1833e36768f78d9c9f330ad49dd4c7da2d20732631c48d29492bbe33e82a7058107c657781f128c63ef2624d3ef258d307679d802d1d912bbe7ee909b2041018663e8c6318922bbc0308c1c9e5f09940a847958a7a1e5263bc18b090231dc29b4f0baa123d023a1d3b90e853b4625f8188988b00e46224ebd802a448a74dc03925813a5e87e83bf20b91eb63c1818f0f590c8e20583228e571cac19f93eb04fd394607a86e29c3b062c74d8fa0926f3c2c849847521310d0649b808a8677207c55c4339867643e47fc833921510cee19d83530682423a19dcfd106763f726f9cf6d138a3e626e1d2ed21c1347601a803f1da1346e202919b282d33ee11d8233043d33d628584909983317c2484c898a2e4f5263bc10f0a19263e370898e80cb0194ad3410f8216043a62fc69b2a1e20b262dce450a6927860a88db089f338cc27c420f8dc22782101c20f0406092a625c0cd1cf931163238d1c978731946258c1f15e2018463f4b178f5e1f32554c40926652a6606b811c94e71f149704a4589d214ea41ec831107220f454c46a58d4a0c9a3aac17924051ac69198465a4b6386a1e8c315251a20c41e843cd97f62f241ef8bba83e71a9c1e68bc31b61019e0f9806708ca1d5435881ca8eab0b04232c68703e508fea728cd083e707cc033817918b507ce38f875503e61c8417e823f176e019c232819f07b247540e682650ec24372232c1f308ca1c8403381cb05820d945c541f38e420b040f9806714e649ec4188a4519e929ce39082c10eaa119411f81f310ba2edc03382fd03964754a63804f102a1f5c89392092b62035c67d8b3694632de494b8bc888cb1c843b8823f8e420bf43aa8a3106ea11945db823e8ba7174c6374a45809e072a518c71f03e628c440187210582217428c80670eaa11945db81cb283e124447f83651c4a17e45c593bb284a006c25c80eb146928c639082c103e621740338a31039629140278d2b24f529165c58464946352a403347618ec229d23aac5b303e5174e66e83a7195d11965db872100ce06bc17e86fd0ba61d541ba871f14621194a594a318e420bf45db85d30dfa019c0d7875506ea14b464047559f0a3df475e8f630c3600d4338c05b0c8e19c22e9c5290a4a544a0f9c71f176e1c8403382fd162e07cc3aa85d304ca147451891d50582072c6228a72946311c45f88b3b146a56c45e383eb241e45d4a46835b1e39174e3aa81f3162e2edc390806705fa28c48ea8a75257e485c91992fd148a174c4c380d7241e24745a48b3114c20c5459a4a75951e035c5a14a73a57e072ca6392fd148a174c06b920f06be2cc23aacb170e42019c3aa852d04ca0b049d3939f0512483c9a291748eab07cc58b82fd05f21d541ba93b116f62a1c5e293351e5d1d56033875500ce47040e58721058216eca54816f1716483c9dd927b0f2e1e6c8d08e3d284a3edc1ea4a3197e22cec5f58a27a57a2f1a3aad4a907fd174e9b583a127e107ce2948b17176e1c8403382fd0a4a144c62f82c105f21d5499e85d3148a07cc9b583a1144e4fc20f9c25d0b7e4bf41ec8b8f16f22f5459b8bc9081203d4425932503e60f94373897b10fe2ed474b8e4b1ce2111c518837d174529161ec9127150a2a5453a8e7114e5174e761948d224e09742e98c308eab1d541ff8359241e2c9489392a30b7e485c12e94d709122de45ea8bc9174625fc4bd840901ea1b9c72587831392457474b89d908ee0dec55490aa8eab3c74522948d25462c948938489242e25ec5bc87551791317e5ee93b12a292c5e3908bb7162d316e0e58066988b0d941ff4bb785fa48ea3d4cc6518d62d4462f8dc318311106428844110a21ea2592cbcf181a0e845d64b1b92ba2052584c063049607bc085802a96032c149014aab98ee2aaa063c0c3018d2aae5558b9c95f72f849cb951295d33d0c17a4aab988a0e8462d4a6994d2509a51acb9317de0e9c5e3482f81c2037c58247e18fc20a4c949437586ea2f5a325c1a72731019e3908067105e192c238939d0a3a37ca138c27114cd192e033864b105e14b44648b6894532dbc4ba482f8c961c84033882f0a3a28a2182c46708d218041824a2988e24724513d48d18d120be033864b0a5a4b3a325c71f0c951c4e5e28bb707be2f8a375ca35144e28a2325c7210dfa192c03386eb05fa528a375c52900cd1a1678a8aab2179039e90b8b0080cf019c46480670e421eec5928ae90c76451c00880670e42039c34281ad03ea31a43c79434835b4e6c57d8b0907363222073c72100ce039c3c981f481cf1c7c5928ae90e42019c42f82fd0dfa039c0d644f98a0e092a0d6c1ad15d213e41ec90dc89f316cc69e41ad8e3e2c943758ae90e42019c42f82fd0dfa039e32584bf01d24dfc0258db301ce5564417801b035a13e2375c72100ce1e8417e818b0dd61c4c38f8ae91a36) (ReplayFast.packedGroup 6 0x184404785fd05fa243c17b83270a36149c61d862b24050c9e0e681cb02fa0c9c30886332176480c2698f1308c638ea193c611039605f40bf83270f761a042749202864f243c253853083d30bf42d4852b0dad02360e5855f05ee05bc308808f03963a8c0bf8263039a066c8e08f37283e17f417e808d08e2146c2978527084e0f4c61d86830cfa07a44328327065e2e4c075849305261ea493a948f171642420f4cc3b0cfa1a0c0e5817f0c2216844ae81e9172603ac2be8b8c83d307a480443d383960aec96685f718f907a60e591c1240249cc2fd93451131023617b81cb02fe05bc13191c11e6e265c04785fd05fa023498d83d30f760aec19781e90a3e14ac2cc8b8c83d3072c0bf808d05fa098c2fe816f011e265c8e08f370c220bdc1e98ca723160f8c98d87bb05760cbca0f94590cc6493c75182f705fa07a428a84150a190f4e98d83d307c612c4298c32f1716481a258c2bb1852531c5f043d3a6361f942d4855307a60cbc89c8f21216243c487c8ccb20410f4e15d92cd0bee11b41e98c6919190f4e61492a2811b0bdc0b78611011e072c751817f04c607340cd91c11e6e507c4cb82fd011a1eec653924f0cc60aeca2c918b07a615f4191850d10c222644af81e996ae485c630408d839605fc17b826323823cdc0b781e9011e07344cb85fd035e0bf408a84a707a648041e787db052612c428f852b1d1602345ce80eb18ea31b463c908d18e5023697e81e1011912c60e5817f02de098c0e689970bfa06bc08a85bb097e145474588b9011b29a497e82bb259a438478e8615011a2aac78744a7a4e617ec9a2868c882b12c42dd43f588b62cda193d477082a0c8a0b7c13302de16a4a4a83fe82df52541ff881307ea102c1ff82f7172e0f642fe8263094e09cc15d81cb02fa05bc966804f1d5217dc2fd8f3712120c9c69c82930a62146c63e45318b661eec80180eb16da1bac65644a7839605f41fa83ff05ee2e5c1ec85fd04c60bf40938f37094e14c428d88c504ee36843618f2305a630ec33186830cfa1d7c37d902301d62dac5b692232a9a317261dcc7d1d5a0b02462cf3707ea102c12583ff1a7209e4a3b8f130c12168425a453187ea102c125819d12123cdc1ff83d9244a14c446289b9249e216c2d082430a1a358469c48c58fae4d0c3468f23118a0a4c7c64b97826647022cac59526f92dae5b58ce919762e5c61d43e1976a0f8459b456f8ade317a16bc2d505ae45c600d92b09b7720a44188dbaa1df101417a943729813e3607590dc83c33e34877407b80f60782367c831104e1b3a631d455179517f60998c6309c6014c0e58801011e45c42fb862f033e0bdc2fe468d8c0617ec34685fca44b51648f5c405058131be1e191eb288122e617e82f711722e2c97a48b998c2485c45c8c6e98ff189c2f74c1f98ce116c63f4b57983e319463f8b9716ad1ebe33687aea41718d436894811cca55bc34e8011266d22e65ce88b918fd481e5cd8b3117222e3c5b98b9d0dc219b41288a4ca4071b446b8923496ab0a14a4f8b549e733ce482048b98cda22e28ffcbe717de2f5c5f6908d17c92e5e37089e894db29b45cb51f394da47cc12a8aa6a3e729b45cb8b0ea3430954554518d902a531458d51819e5a3c9c2628ec0834b3acc0d2517781d2084c8bb517ba7720c8a845c71f0b8d2e5e12e920686470c8c8454b8d972a2e4c5b98b971dfe2e328b4c52d285d2ace07a8101151516f640985bc8def1e6c37b4a6394c62aca586d4f71619451e8e09239019933c62df85c30b8a33c2803c65905593e8e0c783869d5b197c24848058466090475681c886a3312c2bb40d186860d4203fc0d100fe401a33fc67f100932765178fa291b3236464e449f847a127a804d34103e13876a068e1c9f63121c9d748098c22202272ac8611ca90b4608482d08ecb04443b24f5984f23ec21edc3db0315290e0c582fd148515a639c85689d0717048044a53883e3a0a3ecc8391eb1165e3ec8596900b217c52947fd900a1ff27d1c7931f45138613c84e0893f08bc24f512987e24dca72ec39f1cb91b6e36d86dd119530ce1a590ac94d329a40f84b6f863247bc1ca8e9d16dd23661d588d895c32b846194c4b84720904625509ba38e09049a34e4f853e3a426e8d3cd105905561938155064933d65a183e7179d16f627480cb8b7a52a4065486f9c9e00aa134c6df17f105ce59b8b43168a21bc53840cb8dae032c43a81730b5214da0b9c48518420bfa065c6d70b5244a42de853702e6032c31b94811ae2426a0b9c051187253fc0b9869d18ed032e29b91290b7a09a404b84870195118e34f93f52571032e0c580cb247909a68a391690a6e44a42de849119ea117c2318a5f04d20bfc2078dd1031637b40f3923ca28f14dc89485bd031635d48a3836f008a121c0a680cb005545a689481850b79032e17f82b318421be4065942883e707cc41651298dae16a42de83770c6e35c4a40853721370bfc15794288b7b1b5c2d485bd2302029c5ce912922f6297c36b818b22d249cc8e09239240244e46148e8910ea426a8b4d181014e44a4487923922d1460636b85a90b7a3f7a534d273065d16f6894917b121e297c36b832f1c7a053493985bd228e18ac6b88a6923f220a411c91c705fd45a617f829f058218aca1d512985c244a2113c1fb044e34520a1c07d0285)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a45a486b728ea2ccc833818f24c6106492680f101e6245c48d88210dba22c4480889f070606e41c2811d027a00dc0a0458f968a04542388b3d0a6a03dc36f85ad1692212472a8663248107f63778b470f22218417e8a7104aa14b459c80850a3a2cf40fe82fd14e214cc416886324862cbc59b8447140d07f628e852d0f2207f4a37867923d107f63e082fd14e2147459e8529167614f42c78b41092a16140fe89728ddf1bbc59c89ef14f714b45a249ef966e1bbc59c888d8a2e2cf44468b3b0dbe19cc701488d8dde148c59c47f18dbe27ba3dacf0516811bbe3da86ef14e11ed617e8b450cda2cdc37ac3ab162d1bbe2c18b36882f105c59746e9851a4eea2c1c255010a214c1d5955d24c514ce2c18b390a662d1c3748b4505fa1bb43778a71167a2cbc37a8ab1010a095489d889b112e22c44b3894b1afa501494b8b33167e111c75946f58dd22d143778b2f0dda2cf417e8a710b062ce436c88390dea2d0c3da8b3f08364abc4aa8b3311e62764146927a8f6b1ba48ee8b448deb1ba45a286ef165e1bb459e82fd14e214cc5a3858316721b6441c885125be392c4bf897b139245744a589d9252e0a3423b8c228dd314cc5a3858316721b6441c92d1136a254c3748a710dea2ac4697908d14f6390238ad23116851bd63748a710a662d1c36c858316724b444da889f010a09547ff913b01ea336a374c533168e160c59c866d0db202345588b3704ae0eac526430f81ee44ec18788968a67493c374864f0e2e2d142998b43141a1d143ad87670de22d2438a8b3c8dd31c5c5a28533168620ac41c86e90de22cf43da87452a5e1fc2374c6e90dea2cf42fb8717168a14cc5a1882b107228343da874527021fc65a487158b32169c5a087f116751ba64158839141a4b6a299c5cf0a662ac40468a710db21ba45a28d0d0cc6203a374c88d16921c543744a7b967e111c98b488d8b9e14cc558808d14e21bb459e80f70dde2cbc12e858316721b644258a7b0b72111c6ab8b3e8b0728342c18b45111a48845a3488d8b062d142968ce91685160e6e88b3d0db23894427888d1686148c59d85a90b322d245a086b70b064c72446cce91c4919ce07b8255075652ec926891b113e254c8c9811e8a672d0c6658533168a22343398a708a672d0c6658b47141a0bf437692210a65332e6658b429ba313d428b8b431c4a3744538808d111a2ac2712d469168d380e2978a709ba3332c697cb3d0df22cbc07a8ab11ba22d0c6978cdf99be345a6e8c6f9165e1bb45a286d91072145c59c92d10cda23b44d7828d1392308e93d8b3318462cda697cab1167a1be459780f50dda2d1436c883904ba39dc59c9195167e1224504897f12f62604332896722ba44fc4ec8121051a016c017808b24f6220c599915b08b24a3a674cce919962ac2674cb3708b60e9ca548b3099bf44fc4c084888a6729c459e85cf16720214725884b0a662d22446c2fd168a09640d788550b9e20cc36c88390bae2ae44c086ad13621c2c3318ccb168e2cdc484845b07b20e948338b3123762a948448b488ce7096442a86d9141e282c9188ab912f626044c3915d129644fc4d8870b0c2e19cc59786f9167a392c9908e4126da020426280b118ae223406e46738c2e09642df840901ea27648dc8d170242016c3238695005e02bc0428673132a452c43380b72656064c4614cdb965e1be459e4ccb848a2cda65dc85110963052555d2ed21ce189c5554cb5890a3622453c6e1114e04049724391a90a0e4439c861287970f2c6e84799a67e1e62051c0a31dc52c76a80837e96172c2c65d825716392c2e12f8b0a9963097c9734cad97a2328604682fd2b662eba642c039218d31f65d492d516e931ce85e8189202d31c61cf83a5188d318e5e48bc516f2318c5d14c65a74247aa11ac653090a08d202cc03300b13186157806695032dd45d181b71501317e03481128c9b1934a5e911c989b4f6c27693670b6214ea61dc08524fd307e38f947a983316b429a4bbb8e3e2ece2d485c680a30144ab74b978fea2eca5b5c08923fa315a578c85116d5257e4af8af104ae31925c6c08d23f52db6a8583d3190a51925b5c85518212d7e4108e0296af18bc2224ae78dc23b2a555d01f20aa53d478d48c585fa231460f495f84b2097c57348b9811a495417e92a323f6270445c495d85fa51ea484cb43242e2cda41ec83d0a9e15d2462c08d05fa2f0c22d8ae72332306245cc8b9242e176498f87d491732e0c5fa8c051dfe2ef22b7d35f17a515369158bd08293158c0a485a3230a39f42a643e1a91e0f8489c446f8ac612442b7846e8e831d04788882c903b4f8c5ea4815978e488c5f5464d8c8a1934832446fa20e11ba3edc64705391ea675d80f91e191d7e17e85270a361244732846e8d1b46344158833102917f652f8e65239905b60cd816c8afb20743d541b1a1f243a47908e35211e42c487081b120ad14c6712846c897331c48c041cf9a5e073a258c27500f200aa253ccb1242e336a231ccdf242e32d220ac0c909710f4e5e48b3d07ba2eea193c35d24e9098e1d08bc882fb2d9c90b8b5e82df302c3368c0c811b04cc955808c824b4bf44af410596720f9c5e2410387320e9c650408fa2ae3132046c13102de1844046824102060414751812524290236099826323823cdc04681cb02fa05fc13181cd02de) (ReplayFast.packedGroup 6 0x25e408e8e210f761d9c4dc81251e1e42cc05382b305722ce4825900f0cd631121fec1bb01e22ac40468a71166e096c0b985a90a5a14a428e8b4916722cec59e859901ee44ec5a088970f8a12544a5896f0b0a13f429e8447089230ac59f417381e22ac403e81cb01e22ac40bf8b3100fa48e48e08173168609942d483fd1e6e2d24291852d16662cec5a286d70d6e11345a3874b073a157c86d444d8abe109a1fec0f1156201f48e0923902fe2cc40468533141a09942d48e931e6e11345a388610b4e157c65387b90f761e3434382bb1f4a29a49b886d709660ff4355444d81e22ac403e92392382099479b8b330b522d240bf8b310e960e742af90d687731a24248437f969216a438a41bb968605ce0788ab1011a29c412e85cf03762d2442590cf130e24740b98b33166e390c48483a107b204947538b4682e703c4558808d14e209740dd8b49219e261c48e85cf02e62d1c3c9847f121105ce59b80f115620234538825d03762d248678987123a25ec8ae8173168a173c3058b310cf20be459780f514c22cd41e88e7105860a3417241bb82e62d142e78b371212116c1ec81bb168e202444a8b3107322cca0ddc0f1156205cc5a28b3708b6173c48483d9074e0e845988b3303761dcc14491e68377217450680f11562067c0dd8d9d0c021dd458d41bb8d8a1b246ce4173889a166c5a380f115620234538825d0bae26044d8897b0dfa173c5068b3702e624241d383a107b22cc459985df033e06ec1bf95530e0e2cbc3a286ad238e30d4414879b163506ee59a8b3707422ccc1d38b3107b2100c3f2915d10aa1bf42df80f1156202345388533141a198c33686650cd21e8c59c80a7037612fc2c78b2f0dc246e41dc898c8b1f067c14f91c715d20b0490788290f360a241b0941b163506ee59a8b37080621542df8a0f14162cec2c78a590375163e37f87ca889b166c5a380f115620234538825d0bae261c48e8b49089a2cc43058b36889b113459980f115620234538825d0bae261c48e88550dde2cfc3ce858e8ddf2d242cd8b4701e22ac40468a7104ba175c4bf89c90b9e1bbc59c88770cda24243f78b128ddf03c4a548ab08bbf03c4558808d14e2283c50587851ce20a7c597444d9692166c5a380f115620234538825d0bae25fc4e4844d1662177c59f86ef07422cda377c0f1156202cc353d4a91671177e0788ab10b362d1c0468a7104ba175c2e785df0cf30f6448445df8f06101c5a4897b10aa03c4558808d14e209742df85df167a1b7c99093911d06124c59a93d71681177e0788ab103421e0c5a4897b12de25fc4e488550b7e19e459a93910dc2177a33cc0f1156206844bd896f12fe27240468a71141e282c3c285df965e19e42ef85768cf32d2429e854b16821f142c284931842177e22f8b371b9e2ce22cdc0f115620234538825d0bae261c48e88550dfa173c2cd8b33166e05cca9d839907b23a9c598459b90aa1e4c44a858f81e22ac40468a71166e54ec23fcb3701e22ac40468a7116920494530928d16690c0e09292168377143c59e41558dc237e2078c0f102aa2cc2078c0f1168606ec5a4884b2026261c48e934d166d05560788b4303762d244258303168a404c4c3891d166e1f340788b4303762d244259013130e24740d78a0d166e24240aa906707b20f7c5a38793166a39c455287df054e209c1fad24719390c0e0788b4307ea0c0c59883a5166d0c0e0788b4303762d2442582590bb2261c48e847f168e217c17e8a7103762d240788b4304b206bc59b830320cd11fe59b83ab01e20e0e22d8b4283fb2604114925683772cdc0788b4308b606bc2998a0d0756419c1d28b47210e2cc40dcc7d10fa63e945084155966e03c4aa78b4281e3055459780f1167e064459b81fd14e206e40dd8b39010a4ca4459913f12f106ee59b81b903fa29c40dd8a5d14f506ee59b8155165e07f453880f51236246444f89531362145c291852d1de62cf459d8b450dbe13fc42b84c5272506e60788b3f03721d140dd8b47074a1dbc5984303909a14cc67f8a0d013229841ec8b351ce2491c3ef82a7193906ee12b8781075622120dcc155165e03c459f819103722ce40fe8a7104aa03d40428303168e048444d88b11272259c0dd815d0f764ddc331877b08fe177c2b5430381e22cfc3c38b3683fb055459782fd168a16a42958b370a3e2d2459d8599167a1adc4c18b40837307f4344868b03722d1a0fec52d03721eec5a341b9968a213c0788b3f0f02055459786e10812170c2d485230b322d2459d8b410d6e29ca0aacb370372055417c888d168905560dc8b470d1621840788b3f139e109c7a591e90f1a1e3c3b78b33166e095c2078a0d166226e43ad8767169205549c782cf166905565988b330a6605549718303166906e617b8b37081e06bc2998a0d03720eac1d29067168e2cc414f879310c251cc050882d21360c5435382db1f4a40d43db8361058106e60788b3f16720bdc5388b3703224ca4458891714ba0be45a240f18dde2d1c0788b390f22273a078c0f114e214ac59d81fd168a147c59e8471035e2cdc12b82f7165e06e4833948d1d6506e642b84190fe2246c5a489530b361ed2078c08503fa2d140d78b3710ae03c459786e101ea2814931828d2776419a078c1fd168a2cdc42b81af0dde2d1c12a80850b1e144459d8a0f05be)) (q (ReplayFast.packedGroup 6 0x78c04682b7194e493c15e83d705ea27cc12142bd813605e40b38ca7057a493c21e824104c202340c58b0507920b4c33f82fe857b02340c5845106a24d2a0bbc167087a05e41f78177057a0dda0b3c43d02f20984046818b0392072c0b3934f008620bc8cf92472a91059e0bc826103924be41208d53087a078c046818b0cf618b4205816724e910f60bc81cb013609840bc81c925f21eec8f4824103ca10f40fa878f011a062c58282d30eb510f60bc81cb013605e413081c903964be43dd91e90482079421e8451011a0f2417f443d811a062c1a8c043105e467a0f2c1e32a92079219cd0bb204d08f617582c083cb354c1eb41b1847208f46e3406d80da0ad40d8406d80da201c0d887ff03c901b624081b1051a01b440385b305fa18d4a408d71026613642a7855d087a296c40987ff0cb218442db811506a217f415284e10cd60dc419c956522724a021a8c13106a10cde90b8c3e83cb0bdc146806d0cb204cc17e8cc1243e1d7c3ce8fb6836316cc09982fd03621a7ca0d9277058106c623788130c2204cc0d891f9047207940f394cd005610f419b8490881b02349ca433788de04cc40981b123f208e4a6681e70c220aec3458337247a0dda19bc5a9011a22647ef41b18d121a9c23782fd0d0e204c3088e890b6621d421486630b6e16a4356808d05ee1a2c92a83370d8a1b2420681b08d9302345729009118906c60998135024e122c9d681b08d8b204c099811508e20cb41bb855d15564082353c6890d4b04cc160468988de16cc17e863729021b4434e84290b6e16842d486ad011a495417b82bb14b62db417e94810da21a7421488b8866f5194a85833707a511be2d485a10b6616dc409846f0d120bdc213808d24aa1ab409982fd090a0b041af941b0a36484c5b688b88d1304cc4878485058111be2d985b71026201c3ff85a1090a109c099808d05fa0b043438e6505ee1a24ab2846f081a102ca0a8ae524123812344c2fd1cca0dc4240856327c211be09982fd0a3611ba343cd6d0b66297a26cc69d09b1100e126825115890f56203840317450e1612583d5070a20b233cc03913a919ce0f88b9c8cd740ec8fc46338bbe0b3418a883910665222305c6131d3a0b422ffc839106220a40088015023908ce11982410391177e0118013059a3a422e6d4a909b9172638e8fe1072916f626394b48b370ebc202458f869249722b5c1f901e113c619693c08887315ca268d312752110c69a448380de120c05444d98c6a136436844db89ca1c7ca019367009a13c426d937f29fe16c463b422d8086519a056c96b045a02b42b545858c3a369c23b85c88ae7187423b805d00b115263c98e2a8a670ae42738c6089e7383427988131139127e40993d887cb138c02942b1856201a4008849f0416279206ec0af2292223c8e993b501ba0f94ad540e385fa32b205dc04301c6349405d887b206913fe7a0911108f244d20b5c61110b619ec3408b1a823f047c68b91f282b705ac0ad44fd8eb23e9225ec8291a55129e15082fe85e30bfc17882c0893b358428884bc88ff1c647328dde882f0ae463043fd8dbe19ca07dc13f006219148ad89570db6232c6988549093a03ec27f41df848215ca0bec71f0a2251ea0a8c71f17661c7c0be8151148905f638f85c70c5618cc38f81510f7616f20a8c71f0c6a18dc31585f702660bdc160828d00da0544293851b09223edc36b94b7082e48720a8d08b0b52054484587090c6e18ac09982c1051a01b417b83fd0e3e05f40ef9417082e10120bec62b05ee18cc3dd808d02fa3264001417d8c6618ac3dd808d0bf21ab48948c8d02f9105e3ce8af482fb495400184a702fa2b749428d05195d077e315863518d1054638f84e90dae1ffc2e6808d07fa18d431b86330c5617fc2fd85f90bee1eec0998131024e04d417b82c102a20ac4156855323361d7c68d841682a30b04146806d0f7607c402a8b9d185244e40ef86a502a20e24152886e889b0f9c0784417800631a439f43fd89d245f21c2c38d13c10e0e8fa86d68303060402a437fa8920bfa14dc125185106ee157813105fe4dfc74841738e3249da08eccff195503c614d8b4707fa2d1459b817301e22ac40468a7106fe0e0c598817f03960e1408e83a116664be413281ba823b215c12d92bb24c6245c48d80f501e6272444f811d149a3f6415982b910421b7401b90512032431c3d5438585362d1c1fe8b4501e22ac433686a687070dfc14d8b47166e0ff45a2885701e22ac40468a7102e60e9c6908b3d070a19b459c851707050e1612d83a72576246c44f811d122e272442b926301e603d478b8d2305660ae441086dd20a2406464287aa86ff0a6c5a38b3707fa2d140788ab1011a29c412d8663070a2cc41d38d232576208448b891b139221b4762837e870b03c420b8ab085370ff45a28b3702e603c4558808d14e20a6c1c2866311422cbcaab8b3307322cc420bc2bf29290e1614d83fd168a2cdc42b80f115620234538825b02e638843dd8b310ece0e640928b332a76555c48d889f082d0a6e0788ab1011a29c40b98b3707fa2d1442b926301e608a412d92bb1236227c4bc811d082e24644d889171202555c599844d0cc61c1c52688210dba0e1414d914b057e0aec46695251dcd11360788ab1011a29c40b98b3707fa2d1442b926301e6096c95d891b113e) (q (ReplayFast.packedGroup 6 0xe261c4820895634a2c5cd4aaba022131c80d4aa59dea40ba551c131189929ee52e94991c8129ce12d953886630cc48418fd0916b02340c5809b012622d2538c08d0316142c03788b494db2474a9d4a6b810a09544bf8981116244fc0df8229121d29a629e94f08cd3018c6c440fb84b206443c0884f0bae4bdc953897f12f601744e4894b03221e0412c92f71bba213c5d58deb16524a9c3948669006203ec98148359a62017441a49f98c46497c806433f85e60bfa124cf831e9a3eac7d78f6704923dda141c28316a90cf67cb833f067a3fe219fc33f13f1298e84d82fe8feb2f4c5628bd10fea2e8a320c0f104a2093c542415f82be3f72290c6270a41002e00586408293002c0a4438580160e12270c00b09c12966005909c8177002c05d40c78016031a1e5c00b079514c600585308e83002c3a04a3d801645da0f9c00b03e5080e005820293c3002c4f044f9801613e250dc00b2309285e0058b08942b002c9624a118016385a507c00b2811082600582088d9f002c36746a180161a82506c00b1f91282e00592e8940f002c94e480b8016202a3fec00b0ff927ce0058ed880e3002c03849ef801645ca0f7c00b03dd018e00580628d37002c34d49e5801636c24eac00b1b051cd600587349363002c68948bb80163022421c00b13c920b600588ba8497002c421420b801620b2100c00b049505c6005820102e2082c031498f802204c46db85af233d260e56a866d15a525ae19883491fa63f342398fce92af0d2c7fc490f84aa4ab23b5c0b524361dac4878e1313060adc0e5476b921e486c1908957016a02340c5876b130619544b586130d464b1c15b91c0930702d43c9808d03ea3ee24b5c00b0caa3fcc42149578f26255c0b3937925b1255e4ab889507ed25960b383f692af3a9c90d835d121f1e4c05a808d14363ee202fc25700bd2076078874d8e9a2072484ce770cda2d7a474caeb07322bf246ccc712b7523163de8681213d22e600580c7253922d6005826122d922ce1328e92915f09948ba48a18f224cb21c9c85b0ece0e0218fc015063e0e4a182c503060919fe13281c88c57139c33f4019801618ac3d987b10cf61a6c00c9228913b505c8cd921c911b1c6c2e3488589d22212193c32707f5221640693f290f7054424d476d8ede39d23aec6110f2639c46138aa5054e1db43ae8ff290ef0e945e248758a2a28f2437c0930389218e431886f18860fac628486f87da0f9c64a486396b62d341f48b5c8fe7114c3f9483b84aa22d49944829a1c243dc6c69020881310244c7482780163cbc75e47e78fce405a404c093013640ea258c48f28a505660ac84b08fe31e947fc463d8c7a13723e9c8d9161a2c823e5c61d1e111bbe3778cc714c51d3e049809b00551aee3148041201a235449489e68c8330243de4423884604fc68542138b3a12da0a4c2130182163445782470c1205222f5c74f0bda1aea278c4f11f1d15f67908f410fde3cfa2a3c8551a2913c67d787ef1f59126e34e871f09a61b4222cc47700ba2daa07ec41f01f906e60dc908688a7205c2be430d90020dda16cc2fd00da1b5a025d1250982443402580578aba3fd2025c55b226a012c2a7912c8097012c89287cb09361ca409f8355007a09ac21089b305b22334320895710ce151c02b856508a64474240846c8097449426284c108b240ac7ce804b29263f9a025d125098213147ce941121c612fc2788f7f20fe42fc1a285eb0096425409e83b7238623a447b830d06f64562025c04b051517ae89284c1098a3e74a0890e3097e13c488a87ef0bd60ae479545eb81d242fc0ae807d036a16dc0e58ad689e3130426281311f39116625f8459207e19fc79e44598aba44947fa84590c7a40fa22cc4c51f5640fc26e8481223a156c2a784dd08e244b402e8031084204fc27891350fa6456c4ab91970936125443385eb08b11f4e09f8031114605940da90d28fa31c5c29d47cba32e258446b89b28c17023417e9354804b009430541b1847606c2036c80d00d90ac600582b08f6f188450b47b5942a3e823ccc68b2365039600580e489b7002c41d41bb8376120e09884da8337011c241415b8336056a116c12b0459077e41c81de8f0b10b43cc410b821655523c1d1f30b9e29b2168c6f305a11dce17e86dc8ebf097c2e79255011a4262207c40f16c109e613c8b6e8ad318b42b444f989a213e2205c40b25c51cae313872a8eb33d549258f7c8b1316244b293688e9705e4581471d83fa4d4238ac6831f951bbe126824f04a229aa36ec4e90db705446b845778d321bea235c5790aee196c23546c9987630f2362c6c510a2214c65746c599ba2164659411f84ba4a7c08f46a7978e2df40db8bea8acf159c629469fa3d2203c355468986e62e849ef4687809617be098843c8acf159c4a2405988ee0162270c0c10316010c70e84e1160a461202cc05d0066016480685ef2592161412a88cd109e3764ab9467f8c7a373217dc0432b0506ee02584ed0c6e0bec20b9481037519ae19890a887070e0c1ba4659a2363cec23b912c8bfb485c63544e19546472c034806b2309136606b912688df1014a1b953d21dd10f6060942287af069c1c742c7876e0b1a1a8c47113750af62d8936484872e7462883a118d505de12b8b1c82cf09840bc81c902f2072c0bb843d02f209040b3826125f2) (ReplayFast.packedGroup 6 0x3a20c6c20d000a0632106c2bf01ca394c310822b000a00b41068553086a24848ad8ae50aa234a2115c0e51ca611d4696418d804e04c40678e9909da500c38f82230dad051e115802681cb00b400285551d1d0016013802d0a7a001431c856109ce13746c08dcd08e2063469640059ca60014490915b056d00162e085c3077655d40a385450a8600142f1843523c211c423a84bf004e00b46c08d2d1bfa04ac02484db06c603941588f588777256449782b795ca117458682759a5a371415b8e9e804f00b46ae81ef041a009c1dd8e6908e63604aba814912b2458c74f892f124e2b9422e89e71a5a3714752848f04e911ce01685511d1d0eee01685511d1e00b41dd80270a0613440ed85db0bba165403189f30a5a525c238820d03de35746c08ea5098e55da013cd5d03de00ec0168e7f0946009c752861b110a3a7a1ddc5c10b7e30142cf83bb0b7e2faa1ddc3bb1aba16fc23982fd14e911ce2e285bf17ea35740f784c7005a11cc25785e11d4911ce6ae81ef098639fa22bca7517d50eee2d18b028033351c30680192a8109d632a82750e325584269869d09fa1b3215ec4d10a0601bc58441ef83de394a109c517042506360c689332af23a3a106c55f0059051e39981471bdd07be2ad802c829311cc1068dd6805b0af46ae802d0a9e00b48a781ef1d3e05240168eab0b82170c6c08e8f0e5255fc1dd89611cd2235c24094210c7a36ba0f7ce8f029200b42738eab1a5a1234315812b1b9a4ffc30a81af1b0235e46d7418d8b8a170cab841498aba00b60168e52825f04c426f402d88ae063475581491a5a00d40168d8109c204bc91f8e6d1d1e24842c6915b22fe2b942818e68825f11c423a84791cd212a474f402d9a5a00d40168ea50bca11c423a84791cd23a7c32984a31cfe137c281812f03dd1796755923f2b01154e01a803f1a2107be2ca81ee8953140c11a859506121774031414988ae0634095814908e24ffc07284a909c300b47528d811cfe00fc25144a98256387427085ab0a0e0c220a4c02d1d4a115c095818b0086063475585e51b0200fc91f84a31d1e39fc0a48e1c894712848d893c688af0af46ae418d857a00b475584bf09d613446b28d4f1aaa12844a0916f22c624840c68d412afe3562094c1291c390af67558457057a00ec263957b1d1e3aac22b82bd0c3e131c0138e7f0b8213442c68be8857b0af42a78e52857b394c25182bd1d5612a473c957f12c2235c271855d00a635ec4d98da48953394c22b82bd1d56133c74780532afe258446b855d095254946b544a9aafe258446b89b31b5d128e75584570b8a314c4a082bd0946458cabf8e4d095213142e085530b322fa22a9c5c10b8616fc6738ce4895317042df859f0b4e3012251c5c518a625048b1957f128a235ca9284e300a6128a22ec5c50b86117222bc02d1d4911562718dcc857b00b475282bd08e23aac2e285c308aa12a4729848b091a39bc699805d08ae24cc8b1848b2afe153c74a44a98902121472c44559d560af422a44a38a9e36aa22ac61f0b86394c240848d1cd234b43bc8e18857b11c4016803b08aa0af47528e69041a2baa15ec455057a00ec238802d1d562904490915b0952128c2638eb11ce6123c5728d36895317142e085bf0a46143c2cf8cf28947170c2df84a30a2e2c0c2a58ce4894717142e085c32b22338222ac2bd08e23aac3128e37005a17142e08ea51cfe131c281858d09a2338a15ec4711d5600ec91f8e8e805b08ac0168d5c80a317142e085bf08a900b601684e900a22c1415e44558a5e146c679854b19e10af634e81510da1014638f8eab00a2394c312802d08e238dc01d84e90dae204c7168a41124224ac8b388d7130a369431b86d11ae21a3c6ed91ed057a0edc0788df703f2562a028c635005a014424d8e7e80a3122c24084711cd218d42728dcd0b8a170c028845508ae0174699405189ca24c449f95891bc61c7c36d402d82a213a436a84a3005a08ac755887b0aa60144726957f12b624fcac484a91ba90146755822b0daa01446ae487b9aee01446a047118e22520236ac87b1cfd128e43d8e7f1d5608ac43d802d1aba128c30c80271ca512a638f8d708947357473f80510162396427487190b8a17049f981730fca1a3caa084a90f4225047048993069a1d42028c625004d00b6755822b005a21ec028815d0c6a170c2728dcd2ade206c00a84a31b6a1c640b993f32a82297c42d88950702072c71f8d9706560d3457644a386aa26cc38f88d3132623348b784e50c6a30e436b8d710fca1d443d095411d0a56246f44051894601446a044a389ca18d42e285c100a620046c38d7b1ad605cc05886270d1e12a474d8944805b01446c0822b10f6139440d956f0c6a37342a78d5d0c6a3aac2e0802d1d1e465c25189612b1e3692251c5c1232e25844ad88ab11ae24fc6b994212b12366c36a8d90805b00b469440278986009c25148238c4a290443e919c841b083422a481b89ca014a2d2c861070108ae098822a857b17042df82bc84571c7c06786ad28064d9c111c8230b82088c115881b0b7e16c42d28cf7234a2aba586c47308a92a8e38f8aa296130c240ed85db13e52c162e285bf0a5a14645fa4b038b8216fc6024afd89aa3ec257acc5322a61eda575c62118812b962e285c300ba11d422b44a18982128256ec2fd17a1)))) (q (q (ReplayFast.packedGroup 6 0x4372030c95f156201845e192370bf912ee245862f0cf6006423f914f0a9e1dbc18683d9194e014c4008373065a1e842228017002a4f744b8919b02c231bc35586130e4a014c25d90dc89c318f471f92c31a3d12ee2708f311ee23ce20d4c48b0c5e1114009870d2a820774a4186510ca61b4c0d4853b085604d409384bb26a602342d1855b088a0044029880106e60c34506880b24a506a62a786d10a3e122c317870d024e04d4369865103ba06a42228017002622cc2ad830d00a620041b98011141a16ac2d492528db74f3c5c346d590a6213467e46d38ab6122c317870d0ca6520caa084450026200436985a9091618bc222801310025504a41870d0ca6156c36986d50da1083e1078aa08dab0bdc7238053100216ac0f8812516e62ac45cd8b8f250a03c2369c0530a7610ac04684bb0b4616841ff91228da34f44317848b088a004c29d85350e1a194caa08c210b3212ea367cb5116962d6412d8b1c841f2a7c54e8a9b152e1adc107450b98f2317458e8c1a88ff1b3c245862f088a005c2858e890e324fcc23f93791e6a1a742d4842a8d9f122c3178445002e142c74480110ca64e843868791105a4fca366c3550942435a285c71914bd08de11b9524817f142c05f43c784160f1c4ea46a386b649ca2e1c5c302463414647466b869619aa065c0cb05b313a416c40cb89d2525c21380ca853707c41bb829b17391a3e2d491688cab029c8e042c585fe0ad449a40cb8dae525c40980ca827b0dec0da813d02ca228c8a588f5058a4caa0d4c5790aea06a465a464f81ea048492292d48c7b406c80a84c51ea918de2ad8ff889e713cc2748131154652bc3dd80ca857b121c15e4635927a34c2315c0c109ce013602686d28c4b25941ff42d387fe0dd49d880e91f1d00d601d803500823ada0f3c81d024a079c55b861305a64b1a306cbf915960eac5e445e584b6095456245e387322b02186c05306190f5eab28416854b0a941eb45c395c235149f4430f83220954042830e8b1f0b0c172456da48e47a20dfc19104ae0e7c3c587cd122e22c44b3856d037d1416424850513921fcc3d589dd10421c0a282c849135e276c382444faa36485a0a5c22f089d038638f86dc80330064295851f01c1006600c80e10b6a052a00cc0190c2204c417e86d90cc61bc4282851524ee170c075858e8b87193c4158839118a530a2c7c08d05fa2c2c5f58df917d900662e1924f0b1e00622f0cdf905f70bec5e740198b86493c00c83d90262193c18486f10a0a43740758b57002e1d6a2e1c2f700320f6409882fd107e530c28285151f19163e2da89b8803320ac41c82fd00321ee438745779816485c5e842fb963a2e0a070c2f701c1052e36c88390cc6023417e852b056a052c5e88ad31816116c90b83a501c637c4a228b9a829703c492a8df9179e2b444f49465149a0e7c1d2933d175a389c5cc40e1861216ac17e883f029604c4070864f05fa15dc07680ea8297156c92740e185fa193c37d86a30db2198c04680e1159203c45f68bc704ae29344f48bb9074a0e7c0a58b93062a2e9a070c2fd107e26e492740df81c2037c2c740bb85f21c8427582fd0f76293c4f780bb058238846d940bb89d60bf438f8721119207d43c780bb0f76062c17d85c28b8b450c86745c38d3e1d6a2e0cb910b7f21dc563458f863e00aa2b8c85314e5158e34a82c68aa7440c4e2907c822714642928481090e0bf4033921d0226004c17c889d0ae228f2089c52505fa03a428c8481090e019c90e8485243e0bf417c889d022615c450d45458e2e082a2a1c8310f2214c2284c189221d13f6271856289db08ac48940a98026006c52c80a8846b0c1411a8503002200740d483090b2a177450b44e19f5e3d6c7d48c4f13a23d3226dc8d30bda46f2269c033294d12be893927b0f11128e092934b07c512861a48956891f099479b4473a88e1222235c76523ee3082234d43710e90cfe41c8717067e49ea176c6f700490b5617682d488cf22d46a8411f81ea047a22ec50908cd102616f89f11d390bbe17794a0800b001420440ad800a02b21ddc00523410ade0028aa8856300148da4275800a374a116c005110108ae002887e84470014461420d800a20920f7c005131906362c18bce828f01ac991412ba2ea067c0218a3c81cb2f1c1cc8ba6817f11ac23440bb85fa43ac05f8a4f23b638c4033402d8c5a1cd4309402797c62a540428ad6800b07bc0138721028e3a940028027005a01442af85511b0202ec01f8503094639fa05dc005004e121432990a32b3500160028e68804f009c111802d03de039470c8daf1d1e163c2af8d80804f386469681ef1d3e186c1118005004e39a46d78487025606344a288d71ad237241a18d81017638e20c6c027000a39a41068e7f2b1212840c64223845600b431d82228457009c157822b1d3e38646e28687037611e44918e7f1bf63a92115c2b91a59088e00280271cd20524729420d81822bf20a4c48109b903962a8802c80a318b43298d26800b0144002802d1d1e15646c0405181ca01440a48e9e831b3a941168de281cb0394729405181ca394c013805109aa06341068931127e3a942508e7e841b198c572845d04e90636276802680a300b4028818d0e3618b43888e650d9e092cab0418d841a3a92028c20d1d4a06341068027019e1c6c9f980510446) (ReplayFast.packedGroup 6 0x434c0d4947918e6001e00282bb21a50016002800300fe137485e80b7000e413c1579017011243546d394b1137e13048628295219501fe05b807d000e413c15790170066001404490d50c2e000c7c18da71b1a28ac46688d511a242f48b7889323a6138c4008bd71a923f5c0e590cb158e153c2ad829521a21b34862813f00fe053a05bc007209e0abc80b8033000a022486a800308ee11e407f90c5217a432c99384dd09ea159c7c1400581fa432c331800508e2022486a8617000e413c70a82af1d0e405c838826b00661a546d388cd11aa233c8ad888722be04dc862841f00ba19149df92c90ae6161469893a9088602dc46582550e021bfc07b878103221cbc158413788e2058428194b1097e51e408980e90182084c29b40fd8112435434984210cc6001403e8617000e413c157901704d600cc07e90c5092219140a08f831b4e131405888cd026e232a0a0c05d202e00cc135808921aa1a4c21080cf21d641c46d380b9277e15cc466825522ce456c43380b7138a4ea40ca82b681fb11c486a8481217a1304a5840898112001c8d440ad8e3e032a044c08909ca405c30e800301c2126c38f848320e2432c36b8f830f96233446991671326153c2ad849f0b6e470c86890d7216203c439484f68113198c00190bd08f2126c86594b10e3e130c2798f82800f198c03e828d0582022400390d50e3e02b485e80cb103502b60568089000e43540dd8f830e3e016c30d84c3234e045406584e9070502b6044800721aa11c423c881b2179022686580030112126c86a4089a1960a34331807d01123e0c34382c08113022408b81190159022601790cb01fe016c07e80890292220a003c693000d02b6017861700b6385486580ff028205244418921132a022c57590bd02c243144b180ad289a41c437f841f005e185c323805b04da02bc34a930b1316294c8a48e5b03b24ed20a4d0cb0c8e456c8a58d3f05be052485e8161218a107c69889e32a55052620e89e30291050601780cf0d5a38542f68141217a51e432486ff03dd052614990708283153c2ad90d10e52435a07fc47708f243140b090bc81fb00bc865805b011216f444190bd22b6452c0b08d3f218a34c4a9592d5015e253c4b38148800f198c14681410842185c323805b04da01f470a82c101fe262c4638989111e24fc8e9892911b61af429f87db0dfe42f40038f83005e02c407e8c5327f221cc6a1956b01ee140412781d70326088c4aa40ff8cc60a340a0861704de1bfc35e89a7134624a48af853f2b5e42f423b80ff2189050626281411f0509be146866300fa38540f790bd058203fc00390c501fa3e0a07fc28d0cc601f407f82c083df191c23c83f903de27aa0a0c07d098242f400382c081fb185c13684771c2a00bc05884c5028218d408086e701fa04dc4ca89a118ae07bc36041378e4a017420f915b22de219c1de93a92ad604dc86885651cf507be3be87c30e8e211c0f789c681fb1314058802f0c2e09b4322805d08ee107c07e898b2616262498382811106222c49f88db108e5144ab493f92ad61f6c12a81d30f8a09d20a4c05d22b6452c1de93a914961f6a0a0c0b1098a00bc136864500ba107c30b8d3f2832050447088dd2296236c44388931286474c4ca898928a24fe4ab586c118ae15040e987c50b1102b626786c3052613d418340078006139c26e8149000a4314a488f7f00ba3f5c838803104de37040749565015607b419684230a9e4342002c1311f06434c0998f1508e20bf408a80cb21aa185c00290bd28f2363498c91a9202d001686982fd0196435430b852f02663c5401784711c2a023408a8481218a107c02e8645106a460c22c8da301121b7c38087811106001c8a588cf1b4e405cab282af209e09b414e8d3f033204041a09255015a23c44e6800505ce453439389e286830cb417e80cb21aa149c29781331e2a11c408a81ed0b6e06149ae8fd701f60d0219ec62321810cae0208d1c861b00fc01e92b2841f24b49be84b72a3a224410041d18ec61c520e3c6010bf21c320d8c26102f2071a0d4c4e3002f1c8400b406191761c3200bc1a900c22184245862f088a005c33d909f0c12074415a81b083a3122c3178445002e006462d41b18916014c31793dd088a005c0d4806110c219ec84f86091002072c2d5847f0026156c65387b919fe17fc0e885350b52166413382f7024e12dc10086ab036208840f88125156243da0e8c1a900c22184245862f088a00443dc854327ba20040e585ff194e33fc00b909f0c1216ac00a801300a610b4331851f0dde16a42ee8599061a14341008493240a07440f58221286e102c19183d907260cf4107832b0a150e4e377890d0a16299c195c6cf2712035c45e894909910c36030851f02224f42030c48b0a760bdc24583090a7600640d4867b0c5e1114008806108da10a400982e30a9e156c149808d0f4211fc00b801500a620048a78663061a05ac44a85b710b620b41ec92550f1a0cac19185770bc224343708b72861b11149ee880107260f6418684a28727014c1c984bba6ba485c2d18bd08727410460e913721aa3fdc290912e80c306a4245853b0cf6023423f862f088a005c02993dd1002453c3c883930976156c2a789710af2466c0b082390b2e16ec1a783d900c217f486e84e10d9a12847ed45fda6ba485c56e85a3a50e)) (q (ReplayFast.packedGroup 6 0x41a21bec28906fa0ecc2ae86368767057424a437d88164d141b08ff920b208ae0da856b13ae475c5618ac51bfe0c543e740c180060f5c15c8417018206d40ae87a507ca37fc0b2c1cb15a9030600187a5010e0f5c15780c106ca3f12060c4170aba10741eb82af0e423f1c7ee87ef1c423052043c00307ae0cb414486fd0c8e05943d286190cde26544cd89990012264c8e98087018208ac9a28fdd1fee1fbc2f5422ba14e1864337899923a603e48e7908e81830d941ac8fd0810f191c30c87a50cde26548a58c5906fa101c4cd8993133e21e44ce8887115206d404383b30232045c3a8813b0182058a0b2c00307ae0cb40b2836706b21084854837b0455059620b83d7050e0a24001802f0906107415c87210dfa059424d91d703963fb498990f68937016c2388fed0116220c444914b133e316433a837b0f8e0a2c8534165882e0f5c14480030906156c7fc86fd082e0f5c196861704560de43238165114a457c33787a105720f5c1d6d495239105960da802f02ca058c09f81f90a9e43ca115c1b5005e316447088df1152221c483808706260ec41d68119022e1e9c0b2813b02c604e411581f9122654ea241c32d06d64d14854837b18b2237c47b95c10aae44c220ec3d7082e0abc2d982890e42014c3ba85b70a5a217402982e908160bf42ae8481083a0f641ac87610491102e24185b705fa14cc1eb80bb019e105ca51840b05f2000c3c493850db632ec08f44958ab60dc2241c2fd0a6603a223fc5b7176d117624a81d708ba51fc2c5881912e6254427d445d902e207ca38926a88ab044c8e84443822650b2218c66b0861002619a8008887b188c8ef442b833a21ba005c78f001500de3c280368557181c15544298a5e006216ac65708b9030e06182d4884720446e540418082134a18fc023063d10861b283671ff11076308868c823b0474105440b85121732201c315071d0fe6191838b078d0a064fd866b05023d821edc96b23b10ef60578a92873702bc53f4393a56e3b2a1a0c085084a08a441d42e986820ba41c1c33323f50e06353816086830ba417c83330dfa2fbc0b08bc716fa2faca968a35146e06da174c7210dfa0f6c17e83330a3a0d04a5182e90a5a16ac2d485991166004c2ae855b088a052c119829b223217e4a9043418a5a014a174c7210a3a0be437e833315922fbc5f28161178e2df42f280f7075620dc373891b1226227c8ae82e9051a0b0403e913a8667005c8f240638a060c242ca81db0bba176c03189f286530d341a58fbe860f03d412d88572a762c74489866322ba270c1604103a41e1e5c71e408f811e3244633839d1999023e081808e8593026493386d4856f56ec46c88e8856312ac29d42ab8bee18041559412853b19ac96b4281866a3d4a13ac7930d0220b2137c51b113a1242136c3a517a909ae54a8ad717c6304c5cb8c14806b00d41488ee9005e3d5a12ac03d057e10da0a3c1c1028d00f6a6c803d1b3108d609283ff020d00de99f8f57006e3eea112c20b23d228443dc42138f26326a0acd3bb02b2517a0ecc4b522e212da0ddc38b0581064e425832d0fca06bc0dd808525524b7c8a281931c9608944c080cf272a0e945e480f1227e2e8c4878793045203d48d18b7902ba1be48e3829f21360d3c6d480a08377212c12c81bb07360e945d18a85032a175c4bd915d04262f1c17b8b7903b214545e441d99c3616e4146935a837709642e781bb10e230f40ec8bc704271adc0f7cd0505ee2de20eccdad037f16d407841bba79206565e882fd1509064e53592de82c32fb417e8a8882a31da40b591ba8293214c4278bd082830774916413798022b545498be1061e2fe2083c48d09c64f7431c80530aba0afc1bb8c290f7619ca004c8f522960dec6f280090fb503fe7ee8fd506920ccc80240fd8126281a071c5390a7612b4286400d9fca00347cd40c189da3b8a04ec55f1fb9025604a809d207502de002871f0b522912057c0d701e1022601185df065101b671e85df1eb100763458548800b000c036880d003a201c1c087ff249e33fc17b800480ff1b845bc401d8b52022434e82fd00da5504403869b0d8e1a643048601011a000c2db87ff101a01fc3ce83090856041c0ef846d27f61014905801d05820e3c09a88410b22282a044c15105fa543203fc2f7011a495417e86ad0b85001e3af8a5116c5001604685b701e2100c07186ad0b52347ca568d1f16d21c1c6828b7916ea2af40df8b808007001478a82b3000e000c00284551e29001e0039017000a3c54099807f21aa42f469d88d5125202244f38f828113001c80b80051e2a04cc85e8d3b11aa24a4020807f21aa010c21e80ae80ff13a4070871f019614d4a1b82fe800f001415c8f14800b001c001807f09ba001486980070576405c85e862900fe00cc551813121aa062ca27808911aa11d449490c50ca613ac11a80afa78e432a044c00521a6001c15d807f00061c8455190d5026242f480b94b1097e1304044853b21961c34a4185db01820b8c328820a8113001c00290d3097e130486580c11276137c1718fd70496398486b407f800a434c0d4800521a60aec2388c9e800f00148698007202e3e0c0178003056a413c02d807f01c2126c83890cb015e0b2416f80b7217a130c04440b789ca005a044c0e120e2405c85e86291b1604549e8407f800a) (q (ReplayFast.packedGroup 6 0x2c7436f8ad90eca2bfa241c611105a16b462d446788162b121c8c6110cf61ec43d988c484e3215c1cc870b160e26dc1f48a6c805b104c308867b056a1a2c3d887b3081618b43b78467072200b400c827088cf1dbc20982b505761a2c44287b10f66102c350845d04e214ac09882b7002e157c3fc8abe88bb283c31690b7014208e4963856888a3104c33d82b50d16102c3b787b10c5a1cb485b80a1072208e42b48a0f258d104e2058ad30d16184433d87b1081618b43a28ac508a2092c41687c10ada2b5c561841288a3198c36c8a4d04b60064532442188162b4220ec7b126f1105e0888e44881b3bbc79f95111d91102e15f855f0395101e01293d08803096c12f8a8e841f152c107430d861a3eea19ec62906790fd61f8936087cb1f5c1f880b7231d07f612e901303fa468a1ebc3e10fae04920afc3ed02bd0ee6a248538876705e4228416b90b605ac6ad43a38f46190c965439b8fb23f843cf439589aa14321bec2510ba9002638f8008860f246c183889f261d0aa6008801b0552326a1b8cbcf1dc6303a131cba904c62fe21b5d5bf1ad24e2c7f34325a2320dda173ca23143a0e7c500428b9e6642c2126cded064906ee179941683430eac677412d85fa02540d081bb011a04b417b86da8377001425e412d811a4b3c206808d0b6e16a40d09255025a16cc06d83d90dc20b7c0dd86630bc106ee099879b049a31a42ae805303760dca126c40508da192c16041a1811a1dd49ca412d8f3a036e04691c8812b04b45698003012a30441d58bd0812b000c06d81ed025a2b4c5e883a5073e2e6c5d7876f0f264ddc04a40db97a204b407881a10b6e304c4268ad304ae290c06d8c11074a2e6c1cf8baf045e2efc1ef8099123621b42d590cf181508be1f78e71062a521c15391410fbe0fd20d0c0f108b6068206dc0f101b606862d58c0a81b709340968ad306d6181204acc0b17a2036c5ff9217012a116a096c08d15220684605822f17a2498448d886d011a2a440968489182104b60968c0b17a21dac5d7839908b504b6605822f17362f44930891b10da04b40468a910912304450981ca845f2f44145822f17350a2e22683e9049b16dc609422f97a20f640968c0b011a036c5ff8ea71822116c04a83a104c22ebc2da819f025633ec233412d82fe05e45cd8bd1089a15da06dc0db15a60234548812d181606862d580f10b5216646098c0717a212942d3828a825b036c569812d01b62b4c117808d152203c42d085b3180e2fb414581d703421e4457881fb24d605744c0913f153201f40e541a181e2036c569808d152208bc2d985cf17da1684603825d034215ec223845d17ee465429d422f845e2f442a69216845f036c569812d84c21d2a06dcbd101b604b41738c10825b036c5e8822f025a116c605422f81b6302c1178bdf17a221641268a91010a4bfc0db8baf1f822e12126c0db18162f4422d8f99194108be34580db18162f4422d812d874a38845cd412187461eb206dc5ab01e209340908c1317a215341178baf073e116c60583711dc624544d5891b122222fc25280db256a4584a78812d0e8a131429e815d09fa2fb2117c121182603c45e88ee3123624440d5837d18222284117437d8242304c0788bd11dc6246c4368d850756302c2cc919b0f2a301a1b8c599180d08be8cd8a69180d04860908b9b24a208bc608929b06d7261c48e954f17a10b9e1228c0a845f16a460541218b52302c5e883a508b503be33d8274812b2f442268b9b2a1615341ec80ef012a501c5d783a118221da42134095948608e40908ad3012a4702090c3ab05cd03be5e880f117be0484117823901de2b4c3c382e7873e30444358bae82432f44a038baf073e0e845698ea7182103be5e88859011a2a4412e8a43047249ac4c0913f02fe071403e8809024203bc100428b815e2fb2124c39b1725090eadb8bee847f12fc634806301d508ae7a2834d1ec105968e09239091d054e4ec930505cd04f62d58bce8207044c1dc40f982060e52060c243047e0e641d38ca2810f20a47c740318f8e000a004c40b055e105c1eb82b9083a000c004803106ca0d9c1ac8721049100c62058087006203048eb9495189e4c4c7c740c188160dac5198fad06d63ebc07c8f8e80630cb4143840b0dfa11c46ff80311d9a3ae475f86172b5e265447a80c101f23b3a060c28b0aaa3aec8368ec6806311c41448287018204f430b855b0456054c01881b507460e7c7fc8fdd0fde3342018c6170ce200c47fc8fdd0f4a1fbc0b2422b9ed63d947a387a50fde06d40b2cb6513ae2cb209ecf511ed206d4018805b011619c4441861922963ed43ed828b13d903061b593451ef2185c06080f91eca10047b940f98f4a340a060cf6b21520dec0a940878e42102c7d54009800610741eb82b9082e0abc00480870e4244ca043c55b0e423cf4017832d0aba021c1ac80c11fea0d641f2813d01f21494174413d836a00bc30f94a911f22b12060d06b215204f47fc408788160dc404390fb04563fe2043c0871fba06d47108c2902c9021e17e87ef17aa2a5404380af09c60ba2043c40b13ae475c56b8dff07563052004c2af082e0f5c15c8003010e156c7a0832d1df2191c20586fd0f4a18643378995133600244c983e50a4a0ba43d4875106b215f2043c003083a0f5c15c8417055e021c060837d06ce) (ReplayFast.packedGroup 6 0x872011c1330a5614bc17b802303d201c40b9805305823acca458075055a17dc300883c80eb01d49db40718a562574011810100e204c42978133047d07a6080802300e204c4297852b026608dc0f48c69060a03aa11dc6db2a52183211bc02323ca14ac2978053000602342ad855d239206862d485ab24a60ffc14d41738a5614bc02980230a3e4c9c3524101804601c4297851f0a5604cc0808861066609c2080c08d0a562b2417e81730202068465e4101811a14ac0b98edf159201c417b851f05fa04041d58bee820330bc65b8cbf020208ec37488ec82e714ac038808d15920bf45f78095178e02c63d787cc804714ac04682fd0cc6008c0588ac917de025437a8bc6816314bc01181c70a56147c13380b10cd210540b98017040b04c407540b185fa14bc011852b038e05cc00b866305ee04c428f808d0162000c0758493012a1b6c30688a70293215c0a48bd2816314ac2978023038e05cc00b82bb01da01c417b81310a3e04cc08a828b040a3c0c86482371b162df45f280b12a550a2e17e852f004614ac28f808d1dbe3e648ff402390c214ac00b80710a5e147c04680231592076c0158ca70b4a26c47c881ea804714ac0988861002e099c28f808d048e008c07542719caa09a663491e9136101c6295852f17ae07a4038424785fa001436b407180e2091a076c1cf00561faa038c0710a5e03b40edcf4b0f2600ac9bb40ed811a2da2038c86104d20bdc09882670a3e14ac09982fd022a09c47c083c5005a076c2ca833d001603b43988cff00e20742138c52b066509a612382690a5e023415d8f4b1c4206b2134c2470bb614ac29780530262099c28f808d1f02008e2cc8022848f000c297808d259d0476a6380868047076c2ca84b729da091c100801b00460472125c04b274908ee1d58cbd1972423465b41fd810a07f211cc02101e108963918864843b445c35b921717a908662b7951312122f3c95d87af0add082e046860b1591081e733866d048507aea6a82bf0d0907467b19053098e41320c8c1350bba14ea0c0c61d132213ba0bbc0930382070c022808d05660bfc0938539011a3062093c08d0316044445c94368197070c022808d031629642838a06813b032c522407b8d5224d2028c21d04320db2016caab1ea900ae015848b110a11c403d82bf005a1c8402882b500060aec04e812720524104310855f1c7e3ef41a292270aa240f2093c02d0e420ad402882bf005611c4442848b00060aec03d809d0302532c019812711aa221c04581b51cae00ac23882bf110a122c00182bb0e4200b415a805100f605dc04e41819e523bbc0bbc34325d9049e1a180331ad2527c887409d9e42532c87b90e10c42408462a809c82471b8453b402b8c5a00b439080510e1a19442a88575005501ee01687210c5a0ad4205842300f64ecc0e3941301d34724001407b80f600b439082b50816198c01593bb0006048c25f852701d1048e0168721056a00ac9dd840b0006048c03d8c8f0cc63b7c1ec921710222c4c35b8b1481d3323c0918a6f1dbe143c70887d280f7157c2ad807b1022391a03dc17700f600b4316872127660ad421181c72826102c15f805101d2472434240e9881600b464c800280f70fc41f782bb005a0afc3908051056a14bc291818b27a203a402a807b024e0b3c0e8407b847208ec03d417790220fec016872100a205dc9e8846b23e105de390802d0a5e1ff42d583fa8057221415d802b0005049e316867d064d01862cc8d6080571c8404a802d08161d143318127058600ac9ca91c9270a0ad406186db05ee1e243c195531a1a2b545e98c0110421b7c90b819125ee01845fc40c390aa1b8438588b71bf101861ec84471ce25122015c02d08164e542af812704ee1c84016840b0c5a472415a802b28260db49fb81c70a5e16ac93682fe8057176c093802d0816472418a82ef0b3200ac10587fb0e8100ae093802d0816472418a80c30c5a166439c82b5062e0afc13b88310ca20e34030852f080e1774100855b096207ac01582070301049e390802d081618b40bb812705be0bdc3b289f1272a4724a398409268e298c084839b0b32134425b41278e420bfc0bb802d0816472452482b504ce1c84016862d0a5e049c09884290a3e14ac0e391ff216e005ca0980eb0472108c0ed85db070905de3908095005a102c33181770db64e143708cb11bf105de3908095005a102c3a2866305ee1d943c193850f1237e4aa9826882ab1b6c3708d93270900b63908095005a092c34593d10eca46aa016c24b044a0afc016841d05ee198c3b7815507b20ffc2d58b8302ee2f3a112c225049719ec3d887b304ee283c46242258ede173c205868b083a0ad43d887b304960fdc11280a1063e00641e342258cf61a2c3d887b304e2089446242718fbe09c2125c2bf005a10740aac24b0abe0552125c6110ede092c1f1856d2695092e2af828a844b0b9c4fe407fa42e01fa0aac6110d160a2c00c881d248e092a016c40b005a089433182f7012a055456242718032092a0aac25f02a908962058ad308162994016825d0d16173c29c82250816198c0aac1551579089633d87b10f661d9437c8224805b102c0168ad10b5626e2016c4210ede102c55f83910c5a1ec4345867b005a045430484830b560ad422e8a0f08a2104c205866308ce096c1cc827110c6))))) (q (q (q (ReplayFast.packedGroup 6 0xe669d827d2b7e00e47ce40a386b236a2046c2871dc901d672f80fe80cb04fc032405d88c62d9c0518ca8805b1b347eb40238352479200ec00518a610bc8f1401986764c02002c003022a01d402e802d000a008c04685b701f604c490b9049003a28bc2a4801901dd04c61ec83d72315045602e876701f6000a080c44d173103ee03a805d000a008c04685b70e76485c2268fde80eb008c5e7808d158a01d40028b8e80eb017417e809510aa01d45d19289010716dc078407585fa025412c805d00ea1e4c17b8b790dc237e4331952e80eb0de417e809504b200140468115272a2f4c4848bc50a360bdc12c8bc9253625ec4a5915d121228845128b791462386c07d85f080bb01d4002808d0202017455f8ad707d2053a02ec00500ea0404041805d074a16d45c9410180ba0014011808d0201020e03a805d000a008c046808302032f1c5c78bcf158a2f5429381930b81020e002808d004601d404180ed97320e945684083800a0c0a03ac1010a4e0014076812500ea008c04682fd012a03c4a8980832446215c0de8ad081072f3c0418bd482030014076812500ba008c40a40ed80ba008c2da8c8081b704940f183e280eb001401192ea80bb0014011808d00ba257c17e809517322e7c5e086e105ee2dca02ec023011a0bf404a800300ea01743a280c301b62b141658ad081b70e945e782592602207c5e040c397aa0e9456b407585fa025430586b704d90176002808d00064e5425f802d00ba008c0998427061217049bd850300e9020e0c992c280ff0b341e5402d89d2091a002c07f000a0b0c0168101011a008c92a82fd012a036c0418bd3178a19b417b80c316f1036e17e8095004602349c28218810748cc4bd915d02020bf404a807f005a02340119255043201fc00287730586008c04682f705261b6c6ca80750c1a14548fd407f800a1dcc1618277005a0404046802324aa020c38482fd01b605cc643868124a20f940a8877b1e6a0f6400180951a3e2da40a78157242e175c4bd890b12fe259c5da8ba317964a0c97b929114962f342238bc90a7a1f7203ac05d0409001603a8005010501d617b8083020201d40a8817307b2198c046802324aa0bf404a80f105f601fc6c9407580ea00b4080808d0046495417e80952392086203ac0830e12036c70082f7005a0404046802324aa0bf404a80f104324b3c9c281550cda01d206dca2f037100b6080832d00ba11c416c852701b6198c345813105ee0ad415d80ed026a01740118133022a2e341e281d129ea00b209ac023011a0bf404a815501e1036e06d82f7026a04040b9828d0a36008c04682fd012a03c49c286db0c1a119451c413581b605cc17b81350262017404182d924d2149c28d8023026609bc2488b8d243a505c32f8f81139606ac10740db82660b040b9828704e60bdc098805d01060b6493485270a3604cc248800301b6389c9dd82d70b9216840ec4173ab8a020e011810102e64cf4041808d24aa2f3c17b821c82e704040418173031e0234011925503de2ae437082f7171107be07883eb0725063e046802324aa07ba041c17301060404046802304162f5456b824519da485c0c78c1484170404078820b01060bdc046802324aa017409986b7264a25ec4c3894b123a3b8c5bc8bc70dc214546fc8a310cc6111c634420b81060404078820b27624a545e2420b820203c4041852704161adc513420b8a4e082c0808083011a2f545f8824526ae485c22d818f87b2207486f875d055e39c2041c02305fa4d742938bdd02e60bf4011935d0a2a149c08082f7011a495402e81330106523499e80f117060dc45fa82fb1236198c4a98f1d08360feca198bfc810705cc17e802326ba1454080933d05ee023492a8115046e03c45c18371179e2b445d68c0f17ea0bec48b891b031e1acc33688b112a639740418459252d05ce17e809482030bf42db85c702e616dc08085b5041504062da81730202000c2db823f0eda0aec710423f80460bf412183ab012a4a1c5c64237811a347a080c17307b216dc080417382e6000c09981851fd9087601182fd012a2b9c5c141e9a672303a0b9c023011a0bf404a8ac515a20bdc12f8d051579053e011808d1b7904062da8100825b3abc066410180460bf425d401980325072038c37317424a64637405d89c6005c2ad8101025a1f9c038855b002e04cc2408471022a053c79e9135223a017463f414f8ab604cc096814f03d23d020a7c0710902156c096811502e6053c89081e98f4a000a0b9c0710902156c09680030f4a0ea42b99120825b01c42ad80170a36040401181330f760b0417b828d17a62e1c60686b117f104062ad807109020b6400b8133022a04c4080812d22663cfc89b911f1f5a00bc30c8458825b156c00b87bb004602348fd810100e2156c17b8003002e1eec28d802305fa0abcadb956501b616dc71385a118f6482419b4101826201c42ad82f70006005c3dd851b05b200c4080901d098a008c17e89c1011a04b44a5897b0ba24e12096c08d0c1a4b549e74101811a2b241d58bc680e301c4011808d070501c600b82f70046023417e807114b602540019395259e4e1436d91c90b6e04b41e086e124aa39dc03acbd32412485a038c0170266014c17b82c10ab615742a78d1b0f760bf436b81330046023404a8003272a4b3c1bb8c8307b2) (ReplayFast.packedGroup 6 0x1454341f5800a2ab20f7c005151907a60028a7883c7001455341d9800a14d20dec0050a6d06e60028a88831700140c541ab84a20b220d0d01106aa430a0cac1690a5a147401e88610e421eec2ad8269001505a60b485a48327180423682b10a19063e0058094831b1584a63411d9e42198c21694c7035e131c30b88eb00b6415c15786ad019e198c216811c82671e0c2b78c3d24fe1b240c6871d253503be0cf80c50ea9002e07787e500162f1409982fd150e2f8412d88371236064c984818f01e2238c5eb41938b56544a077c00b178a04cc17e81930a3a0be40ca852906ea2a1c5f080ef0ae106562d88be283272f745e2800b0266116a0c7c5292a25002e39087bb0ece1dbc0c7855f0015063e17e85290b560b4a005c7210ede063c00588c9039606b4001418f8e421eec5e285b30ede28b4a4d4169805639520b0c0050a75056e01582c082a30574a91410f855e0c5c55a40fd800a47c2066c07d007a031439080cd021e03f417e82f90c8203c409f81512b622f1ca968bee82a30bf40a88a9317a62e1c42c80f50235054617e86fd10a217644c0913f15320654893952c827f2a3c5928bcf17063944606410f81fa1c840668447018a00f417e807d0a26043c32082fd05f204fc0a88bcf0297214c606413f85fa1bf409f8e07032a54b4549413f912e44fc4a5891910d228c2087c513230e196c9938721019a00f417e807d095e04fc59240fd85662bca062c0c5014e00f407e851300060314053826102f2043c03292f917150316001810f272a0be405485190b6e00f417e807d11920312087ce6b056600f417e818b0296055c0538003164a067c18b809b116a043c07e4157807a30345e7885305fa01f405493850a3205420a5ce6b05fa052c0ab87890005055e17e8e6b02961bf40ca817904c2116c97c9126829739ac0a5800302ae00f417e807d027f0be412e813f150212241d08981278a2de20abc0a904c205e497c414b8a32029c735807d000616dc3068cbb1c9503fe12e92f3227503f62da8308819b26f40fa40a981520bf417c803d00fa000c3c193850db61e24239813e818b1e0c66490df1a3e171470340a985fa1c8400582f9007a01f472488c90b6621d4601916b18c6055c42680a928960542054cd1f073e2a02032c7210017002c6e686390f75002e032803d10be0bf43e88309031607d43dd91e900161e4c4de843704661434054816704c227842a8815b0eb612cc3a740a9815216348f4885f00161eec17e818b01521f743ad40a994b616ea032c0bb0f420ae4159825503ea23243dd89bd01520314001855f16d2154403240c58e3e02ec17c88c9287202a656480031c422362038c2f9007a1bf403e8380807b00f42ae8529007a373417e852d00e24cc400b86390bf6014c3dd85ab0bba16a442181a1044208d2038c52905fa14b401e94a305f216ac6e686390bf2014c28e818b0b3216a4459855d096a08d40a5823324a601c40664065a3b2409438f87eb0dfa403446688cf22be0194263864d0cde44ca038c07106ed00f639082f9056600f403e851d0a5214b400182fd29461c7c37e80eb17ae2f945e3816116fa25e444b894b08362f9c72493bb2b6100f629482fd0a5a528c38f872105721fac15982f90006147437e84930d86018c06287a10f7603f40549035007a06bc2d585510c82063c81291d91e122334467915f00ca1934a05866f069205a4896406581fe43fc82f910920fe3f9c20f8064831f2a1c5ec814316f503f646482fd0a5214b4031851d2946000c0c58c5f096e03242ce8b69199240940578fea818b0bf4294852d00c6147424994a305f20ae43908003031604cc81280c518be12dc2ce864101921b6c30681430f11032604d826501f9031606280c9206a09942d58f3701e21364ad841438c9e050ca944151979e2a3c6908bf4829f0d746d4413f97a62a4c60681b7170d04d606b92ee8213096c07a830701310176002805d02660bfa02ec05d057e0b7c084939f00ba071c09a818f053e067c8e28f43080620e416d9346826b4e7c14f805d05ee3f0416f8133003618cc09f93a1077101769cf829f05be04244f8805d026a0b0414487b502a20e5a09ad39f053e0c5c16f810913e2064c17b82df13e240d409f813480bb4e7c14f831705be27c4168805d011a0b043a792ce811b2ad41af82a480bb4e7c14f82d10de60c5c16f810913e206ac1608287011a2ad40aa8e91194a0a94687830106c212f40a78397195e07a4580805c83574e7c14f82d1062e0b7c08489f103271d3c0c7c14f072d05ce144835f2825053e9cf82df13e2053a0aacab506b20a9209fc9f1021204fc0a8d39f029f4b3c14f8317033e47141328839029e004c0638e4e829f471441c829f033e100c90783170e9e22bc574835f05b6071c160413fa73e0a7c39f91c5241e20e43cb80891166174a084c9f116f64e9c967939f053e0c5c0cf840302123234a8a4135a73e0a7c18b8133238a20e417b8fc10136295c3a7810d01c504263aa88b502121d3a099c13305f22dea099cbc5026604549cf92cf274e4bc412d86c5026a01f44bc913f130217645ee4135833e1d5460b93b1280e3232099c2fd150d04569cf92cf033e04549d34131a77606ac0bc82612a6104560bf867e81ff19bc322864720b503ee30182a724e503be07a80f7186d)) (q (ReplayFast.packedGroup 6 0x54a41da8bf50b6e2f241e6921682272b2ca948abc82071c8438f913281b300d408981648197146403280d3006a032c6a5816503624872069c72100120b02065c067006a1c8438f8fab0a320a3406580af05c215843dd83910062131417c820f2a52082a065c0652555019e03380650205019e01a871f0e42092c03280670e4212440a081e880cb00d4390871f018a0194246812880cb03146a5803d006a1c8438f80a9061203343768065049614342ae823280cb00f406280f10152024c04d8309057201946a580350e42032c09892491b9a3eac30a8391066e02bc06982cd0fce485c06c8ff4826303146a580350e421c7c9d14129a74604a40c5403580e20ba40e9803500120be45e38b7d026206e4238828d0e421c7c37e932717ca3bf477595290dce1a4c6fa8a04826314745e382f9006a04c40a1cac916fa2faca5c81b8826313d45e382f9001200d423881d305d21c8438f86fd033a07a414a80790cbe11b40a18131219a110c85f90d915ea3e120cec6ed0e421474174871f0dfa3bf43758eeb033a05e40208ed724fa0d2428684d7052627d20cec0f11a963b0ca9288d117d6474c95e86be8287074c0f4876b292a28d201ac009033a0ba43908143006a3d749258f9c82871c8438f91132496411201acbc705f2002c296819d0a320ba439086fd006a40acada8b7d17ca06e41c68693028500d601a871f0e421fac37e8d8d08663bc449285f323a6400414987b7207106ae85f901921b236347c2419d9a96002c29680bb23f6320407795b0832b1244634818e82cb352c06287210e3e1bf40b2818f031618ac63441658e42352c062871f092218ac0c541418a063a048cd84d1142a176c39181bc825f076401e8308822b0d547eb40c1833e005c0e240b398a63c9a047ce3309f256641004017811e065400b408f802e07547708265039a14742ae8e8b082e04543908c68802f07640bf81d51dc209942d59239039a05940ce808f01e216a40598017274203044308339028206ac015924f0a1a04bc15d82d3050106ae3428937005619ac19a82bb154905069d083a9028103069d083a903ba4644060814198f231b4945937a8183050433180c1012a325c66c8cd719f20fb41ce8e670a0903069d0868505760a72059c5a90b56023c07881d502ca05fc770815d018209eca498053086e2f1c52a81ab122e23f44e480b305aa07d41c891d485ab33e49cf8356818316a42d5808f01e207540b2817f1dc210dc06041f59916000a059cc7918da31d45ce8c47074202ca060c15d0aba176c2cc855f018231e46368b9d0cda3312060c0c118d2440421882d522f5030666c81f519ae25dc669408f84ca075404781cd033a07642af825f26ee1eec3c681df096609ba047c55d0b5209940ea81cd02fe0ea40b28ee1083a023c185949301d5023e1d4868526f6023c35b80c0883b07540bf83a902ca16ac9cf88e7083a0ffc66a441d825e1d5c85744178d0a002a0eac093007a07640e0804504ca0acc093825483a70ba4033415381ea07540e9815284531e0497b82290a8d10561708b1e881716cc20a8471081510563908a5a882709440b084cf1841102e2d4816082d71d9c1d4816a880f01749d341e3a41a078a200c2f913dd093e7809070819b029c0664135849e04d20a4c6fd02910dfe022837e80e7090403943f9890a12a2048c17901210fd637c841687df1c7c1fa43e589a2018a1ebc71f26c10f2e38f91b6823f173c08f43c78fea08d219cc14d06710b1639082c483cf0f640f3412b85fa04aa13cc27905b502fe313873680e701cc05f43c5836a45e20acc79d02b109d633d82748783188c91784db24dd0ef62db83f687731c8c2a240e39d5e038a0c9c9511c81001e138875f0326001a179c2f307f102de34780b711190eae8e081791a710b6616c85a702890ea65dd809c873743b42508fbc872f13a405b814485b31c7c16c4393a03a3e0a04ec71f01390e461ba8bee869b128457b834d1f750cae34486ca861b1fc47eb41e985f2505a0c9c25b03d1010619580410619062e0259132800b00140c94133800a04ca09fc005027d05ce0c581728193062c064438d800a100204ec00501390e160c5874e870700149984381800a528a1bfc005262908be0c5822e82b3062c0ac4275831609d209bc005026d0dd600283bc81c70014071426b800a09aa1b8c18b0ad9001e002800686bf062c2e54249800a0922162c00505890cfe00293d081bf062c06f41e78316079a013c005004d0cf6002833e823f001408f4147800a051a095c00502550cee0028640866f001422b4333800a209a0b8c18b02e10c9e0028fb8863f00149914307800a1b22178c00505e10c160c592fa833700140cd4303800a129a17fc00506fd0bf60028d8e85f700143c142f7800a2aca177c18b18950b9e0c5846085b7062ca0942d9800a291216bc18b24790b4e0028374859b001495f42c9800a1e22158c18b105d0ab600288fa854f0014893429b800a3322145c0051efd09de0c591ee8123062c048427383161dfa138c00514a109be0c58fa484db062c791426983163c4a133c18b1dc9097e0c58ea284b3062c6494255800a0bfa128c0050a71091e0028a948487001453f423f800a2a3a11bc00514c908d60028a8484430014549421d800a2a0a107c00514f9082e0028a8a840b) (q (ReplayFast.packedGroup 6 0x2f3c5e380f72676046c5ea885114b62f4a003c00b05f2004c238802100fa00f406282b30152033400380f1009a2f245bc8083179d0136238804d1c0e225c89f894b1302246477180650816355c3b58c0280cb0df45fa8b83027e106c9dd8bfc809b083c105823f10b216e40f793bb1aae0884153952c8043002c17c8721009a0084107820b01a60a3470d88f110da254c20d81ef000648cc11f8ee11caa0b22010c00300160be40108b7f01ee0134390806500ce2af4187890f170244fc72a898124662e0a033c06505f20084026876b16ea0e64a4a8b7280cb0be4010804d08e22e1c36d83a1074e2dd45b980ef018203c45c19217257a0f745c4806516ed0086026825b08e2002c17c82f700ce01c4703889b112e44fc480915d123202fc069828d140a0b9440c88210586026401082630c1a03040db8bf480430f64005840b01762fec1e68ee307d203c45ca83b3004208bc56583011f462ea205fc4250dc62fec2058bf880e3002c033807117f60214565801308ee013412d847101a60a3499380bf1752032c5f98ee11aae2fd4131845a81972fec42682f7251e1e2c0cc896912da23bc481891d05ca0e1c04c8ee305860c041ec8239079902fe07780c101e24af45fa407180ce002c0428acb05ee0134238840b00e22fe405f8263074e034c5ca828d01822fd49b7921712f60f641e9915d0b1e0f42060c52904ca030205fc00b08b615c45fa80af0a522f92033c01300ce11dc94b895511e600ea033c6e7009a00d601a8a04809b002c17c801317922de411a804d178e14a45e7825d017e381c89f898100cd02fe11a825d08ee4a5c4a5897b00cf433c0334083846a0974041913b08ee1d4c94b4083846a44fc4c08e0b00cf2f54244840b17a501360058471097e0c242e7804d027a0b32026c471001612fc18485ab001608d417c8b7917920cec977889722ba00ee70d8035851a034a005c2f90a3214740058035007601345ea8b79046a2f3c20580f517a6337c2db82cc809b00d428e8067181e0134041407188fe0be4391817904c203bc96e80d30856200c803406780ce013401a80f10b6e091a033cd4d009a03c40628859006a146417c85b7171203d40db80271a2a033c96e404d807600d428e82f9001207b4138804d10b2485c2ec83d9089a0f744c0913f00ce035c7798227171205445b94067848e090c10e80658eea0fba026c51d047e00d428e8c0f0a3a1464005840b029614740f6804d07b25194080877507ad0136289851d03da0cdc13887be8077144c28e8beb0a2600d45f8806505f2146428e85130016013401d8bc700121c5c069819d080a07a43ce8197089d019617c85190a3a144c005804d00762f1c00480ef01a6505c0ce404d82862f1a01ac5190016144c28e82f9006a2f1c0a180350076144c5e385190016147417c800901a606740f480ef01e24af45f5403b8a2601c201ac5190016144c390851d006a00ec03280c5019a352c026902480cb00ec01a85130e421c7c37e81950396140c0bc8d4b01d500ee01a851900161c840548c690a0600d417c851901520194005851d00261c7c0758de1019e02ec23c8307221e1b6c16493850fda047a01ac035018a00ec1ec92ab00cb1464005851d05f20bec0328b79046a2f3c83b8ac480cb213490b8099047e2e0c568891b01ea227c4874035807600d43f285130a3a0ffc1fd804d00ca146400585130e42147417c87170b7648442a7810b0fc202a418d838480cb144c28e850325a500ee01a85130a3a00ec026871f0ab613c2026c0f1066e4af4166403b8aba03140f6851900161c8417c800900261c7c2ad803b0a9e346c069403b8a9e50ac7858c830cb21fbc05f8fdc806b146400585130a3a002438b80bb1a964e1c26e804d282203142fb8b5308aa06c40998e752729004e00985250026144c37e818f006a004c390803b01a60ae405480cd09c6476201dd32705661bf40c7803500261c8400484e31dd500d60818035002612fc37e86930076455202bcda107860d6c1de403b8e421bf400984bf006a00ec87a90a10c46000c1a4834b23c626a446b8d3b00ae3ecc7a785611f39015e1a480130e42015c2738fe680af0cb410b847f07fd00ee34991550686000a01ac0130e421c7c01a912b099e1c8401a871f00ae444a01ac013097e1c8437e803500761354032843d0d2a26a4ada88d71a763e72032cf19002612fc390818920fd00d6390827b002613ac2718fa7006a441201dc4cf002500d600984bf0e421c7c37e803500761aec372903880af3b44009404b82d6049201ac1892089004e37e805700ca034c01a87210206012c06580130e4218ac7d540138e421c7c8998721006a019402b86fd01a6012c14a8067002611140ca401380ca00d439080130dfa015c069804b01970a540ca40138026004403380350e42012c03280570006034c0298801039610042ad82e3272a47241dc838b06e5019e01a84c50e42012c03280570006034c146806700a618e417c87bb0aba072c11d82c9272a472428380af06e60e241bb40678e4200d4025805700ca034c14a87210dfa065202bc067006a1c8406c8fab025202bc0658065046e3cf400181b500ad04a6033872101b23eac06585190a5a040c0048721006a012c361806501a60a3417c855d098a044c71f824f2a4a23348b38ed3276a) (ReplayFast.packedGroup 6 0x1b20bbc3f100d905be1b7832f00d9059e0c2806c82cb16ac040804b0df204441ca82b114e1058604085af00c9055e1a48fdc805f00bc80d811521b5054e2d9804a82a305f404e414b85ae01b20a1c20907fd05068a3830480eb0db403a806c827f0dcc486806c827b08446a94135983e0272099c019159104c637c8111072904aea67902681ff121c33040df83e203361bb806c8033006404a40af91c626d44ef92648033006405785a915a102be56280af046e03c43fb8ad6815f00642d58ad0807f03348e44019846e097401f8ad70d6e00644d686630e8a2b1422d87a50f762b5201fc5b7007e02bc35b8ad70b422b3a057c4bf0b9e08dc6a580af013a03c451c897d128e1334265842d092603aa01fc0f1046e48c44be8947134a02bc78f84bf0b9e012c238885503ae07ec0ff83d901be1adc5018ad713fe2af40b58ad501fe124c01f84c881ff12fc2e78237015e012c026825d1842111c22f8229159900fe35786b503ae48c44bd896f12fe272442a84c1007e10d4129858712421f2491388cb0c1e0d4c332845281bf08dc057923112fa26940ff83d9128e15fc25f85cf0996124c2dd816b01be0f9c56240df846e02bc78f84bf0b9e352c025804d013a01b43ba8ad5157a0fd4ade800281b716ac07f40cd818a39c2036c06d01be0ea406d85230199037e06f85a700d9037e03685a905b2036c066c06d0b5204941ff80cd0492352c7c940db8b5601b2067d1e90056329a036cb8f012a090c0958fdf157e2e6442a8eed08b6040400985b71f0e2dcc1f1879305520a7c0508321019e05740c181fd00da51a45c840cf973204ac55f809504863f7c0808b7308b63e1c3c991c704620aa477680130b6e0f8c06d83d9013a087c06780df148e03348d6412b84862e6404e8eed08b604041ec8b730256004c092948f1716471414f88391b76177c0d18385227904ae1308131076616d40958b8a826305ac0b383e3242d04b625f804a82530f6c0f541238ae642e208fcac903722f5c5f78583178d046e15c8113207e123415c8113015a1eec001811b069a30b4017811f098e5044115411f8572000c243832d121a06943a184148237121c24682b902261f9c3dd8b9d06e6000c08d87431d660b848e4411b8572044c82182b9091a044c3f387bb173a0ddca08803708e2046c4118f5682370ae424681130fce1eec05690412052131c5f741138006044c238848d0942046c3d292ed2221046e2508d188227000c25080ad08e2123468c94d309424b2ca8282830bd20acc469849920d1042e3b280828207072c0bd826c8043169c010401b8022006c049826c82030b7c04140ff8b6a012a07ec6df024503d68169097051e442a003c00708250016003800481df001c09640ed800e0642071c00702ed03660038206812b001c04a40d7800e038a06ac00704d5034e00383c6819b001c55840cb800e260a062c007064d030600382f0817f001c18140bb800e0bfa05cc00702dd02a60038cce8133001c07e4083800e0952040c00704a101c60038b2280cf001c5884065800e0762026c0070379012e0038160807b001c595403b84b20e3a01ac3c907f500be2508329208d008600b81ca80270f64025400b8002022a004c247043a0f7c11a400780160be437e8007031e1494296801317922de411a8bcf178e09740108c31059a00244c090cf0b6e2f52010c23504ba225c89f894b13021f5486785a117a9004e01086fd000e063c296852500160be4009802f01a60a34855838d006a083c1058e1b11de00f201ac38d007a44fc4778c31015e2f9470d8b7c805f004c37e8007031e14b42928beb05f22e0c11f800b17ea0084069828d1c3623c444f8135215603c2009c6fd000e063c296838d0a4a002c17c804d01e200bc5fa823f17062fac0048919002616dc9c28d1f01da303c1178a611779004e1c68419106e10444268c0d07b205ac60740098dfa0024009871f227e2544977913b25aa4a5c2628585208100be010800b05f200d4477802f041e00ec105402f806a44fc00582f9005e30c201ac8590dfa001c0c7852d071a4cba017c8590dfa001c0c7852d071a008400582f9005e035422d80d3051a00d426285d912f6457403286db1c361832032c6fd000e0024009871f0f4219d44cf88d71ade410201ac02101a60a3400582f90476044c1cf9063119231f2017c04d00421bf4003818f0a4a002c17c801317ca2df456486e7048a19d44ce8893006a00bc83193f925a9013637e8007031e14b41c6852500160be4390804d00ca019c038803d227e30c406b8a5b23f501c60f68bf514762e0c51f8beb066e2b4437381350102225c8ae894b1c36365496a929712c61a5c05c81530775019e0f680671706303c19b933d1431019e0f68859257a2fc45c480af05ee3452032c1ed0dfa001c0c7852d071a002c17c8e07227e260448c8ee30baa0be40058e07112e457437e8007031e14946a580210a5a002400987210e3e2fd45c18beb066e193c70d8f5f1d9a125c95295ae807b26042ea40218dfa001c0c7852d0a4a002c390807d014e03140788021007a013611f8237242e4af412283d9048e05ac110403d8e42002c37e8007031e1494296807d014e0314078802105f60be4703913f13022464771803d14b623245fd8c0f21be03fa01ec2fb0baa055a010cbc9046a)))) (q (q (ReplayFast.packedGroup 6 0x5324225808b011e0ad401b408f80023f0a01bc00d299209ec0e78041008e0a1446a888708e2022c4698993115244340008036808f09ec250811515ed00be13d804709420e5c7eb802f06aa023c0d040478752011a034cec11e5a3b4c77d4047801a072c13d8041039e0a1446a88a9008e01a471792ed08ea4e0c00180eb036a0f9411b945d02c501a613d800d0082073c14288d5125238bc97684b907ca4dec4f38ec8808f00340e58047008a53240994047897e011400681cb299209ec02081cf050a23348b78047158e0ad433184d100063f9400681cb299208dc13d8041039e443c7cd811702320a1446989070626235445488cd22960f1409d8139045a088c49c89b720ba4444881847b077e0f0485086e122a1011ea64800d039609ec1608ac718d248648ea84d1264e13d46299102808b003479440379ff20c340c0401d9d820074793402985f600a2006c00d00da000c023803729260114001800d00da011c01b83430696157c08380ad08e23e5489b8d8d21cd011e022848d008a029c001800d272a011434587bb0abe01143458a5b001a0acc9a480450d161e84006806d00060d240568471008e4e0c92540479e923f9c33c8fc2808b011c02282b3028e003403481c30126020c093819d010101a6022814727ce0dfc0348202808f003403680470006156c2504047812e011c15f82b30006003403683491716101c579940a812f011c006803c811f1aec7c44047801a01b4023806f806e000a023c047057e003452d8624808f0afc15987bb0ece0034036808307fe01bc6d480a1008e000c2da80e480df50dc0b0406b8bb60892023c0031a020034036827b025a21847a587bd025604a40d640378686055a006c00d02fe00dc02385170106284c0358133000602b404b85a905660afc006827b05ae061421d82d101e6556c01fc09501e20b2401f81b10e9a02ba01bc06b001a0c7c0a3806f0566020c0978037184203b4047404780d6011c246804a808f09ec03582bf008e11c404e87eb05660cb49768487009a13d413f8dbf206501ae035852300d6003413d8083000602b404b82b3057e0b5c21f82d11c42167c07985b3044a472416894731ce209e43f182ec81e70d6c16d91c880d7169c023c00d01020c7c037814705660afc7108111000500a610c8094801b0034246800d014e00340238133057e02b40898745000611c419682b3090e4bb4014403781760b3ca1b4029a21a09ec3f5807d29a63f9487e910f20ba00dc1428cc303661c040908028808f003424382b308e20cb425f92a1057e02b413d87eb01060b7ca6981f71d2d00dea69864d1a0d003615f807d04f600342d48037008e000c07992491c4201ac2d58ea124a60c9404182b3286e03da035c2bf006e03cc710800303360e0c159806b00ca04468e48403017503de2038263012a0a9c19d86df01ee4c3433b84491801031e203860d012a0b2409b86df01ee179433b4037801a00dc13285ab01e616a413d808301360acc0328111286e0c9401a80750e720ccc063403784f60afc00680f31c420acc2d481450fd60cb41c08037050a23348a58083012a047c16f8165239203540e88f810d6e0af41df911e82cb020c710811f05660e042d4814500ca50dc0b2859d093a03aa0b2c065286e051492981651ce220748fb81e082cb0194a1b83fb07860b3c3bb82da818f01d415980930136020c1c280c70346197441985de818f020c0cf833d018e3a42079c5a7001901fe1678c4880870994268826903910036025800d0ab60034021827b027e020c159808108d213f40038af30655010e041800d0336001a006c00d01e6020c1598043010211a40b288ac801b284c15f809d04f61fac1968037050a235407984bf0566075c040846900fe0cb4006407f86ba483c1ec8745012a020c3ba8225000616d402e82a7164a0fec19d8eed00fe2f4c3bd866d0881075e15980f304f604fc0408469174202ec579832b09f904c615f87ba81e703cc707806f010604c404040f384f60afc0eb809d0fd60cb401b8285119a12fc8a582b300fa020c17d809505be08648e482c9270a0de461280f3052e38bc82e41d78ede0afc52d82b304f60ddc04085b5223211a2006c27b1c5e00349ba4199a22606647ce41d59f1646bc83a41d3989e072c09941cd8eea01b20d3d4a900d905e60bc8261033e22d48ba41099c4201b2038c89900d9019e1cd8002807b4e5400140058d1600ac9278ca705760ad415f86631f3209d44ba80a103b633fc12081a7108a00f40368319000a09ba01ec32d00ce00f49a38da91131019e033800321da0e940fe823480cf000c1d281e31dde0d2c7a0403d821201c403382cb0079042611b81cd164e2c3c56f83e90211073611b8a0915c60b2c56d41ab8d16170203bc68b05760ad415f8f9912ea01dc63240598fd606ac92580592171048e9258122838b005c02541bda742462429841b98fde0b720dbc17f00d9068e0d180de805b128401641b1812a091c5ea8c1507fa2fea0d2c0c5239102be42486b7015d068ea9a8074833b169c00b4199a35e41fa0cbd49d158906562d9804c82e709dc330408d862e05cc168808c83230aac01d94730049053e408814e82ab0c5c0aa82d105b5062e76d84791fe1060e1bd83b1120a0a620bec4e3026504a64de8128800b0014040417b8ede) (q (ReplayFast.packedGroup 6 0x20c16f802d006600bc196949f119a452c950805a801300bc196806f2542011c019949f119a45bc8b38001005a003413d82c1012a020c16f823d053e0f5402c8447012e0da4058804900ba17bc05580bd22ca3ad41e789f920ea41fc837907b0fca01fc37f808b1a12064c00440b1805e0cb403792a1008e00cca4f88cd22ce2344311802d03aa023c06e907c812f09ec00682c101060b7c11e829f0002524c3dd802f065a01bc95080470066527c4669167012e02be769907c812f00bc19692a1293e23348b3827b1be61d6426895b080bb05c4472405984f60034160829f047a0b7c037804709222f5c2758001005e011c037827b001a12445d2805d06d21d1419692a10066527c46a8887119a459c468862302ba00b40cc805903aa025c04780dd20f1017613d800d058212445e2828d005e0cb4950802d02de1eec1ec805d17c242fc6af812280df011c03782b501060b7c017832d1c5e00cc017832d293e23348a5802d00b7000c82e805b212501be0578471008e00cc017832d293e23348b38001005a003413d82c100de0a5417582df01620da40c6855308f242948928e1f210902c623880af04f60034160804700de0b7c17582a1053e0a54019802f065a527c466916700021eec00c949323aa050476981a5019641ca057c047006600bc196949f119a452c016800d18d224dc342808305be0ad474b8475299602bc830405b80b602be1bd8296812f00cc017832d1a6a38a49f6408f9eea158c7b6408b8e020e8c106407f8d221fa44fc40739cc6063a038c3f901d501be238802d001a09ec160859b18d1011e2ae8000803302540d780852796034c0588220801708f40414001801a072c00591bf003200bc196827b005a04fc005804700d60004950802b222501ae006802b2431000600681cb001646fc00c8033005e0cb4006827d11aa221c00591bf008e198c90c808b125222a429f80011fd1011e00681cb001646fc00c800b237e00340e58046801700340e5806b00e20064017832d00d601c4019827d11aa22a4443800b005a09ec09f800d02b60ad4238800d039601ac0388ac9005a09ec09f815b02fa00bc634800300f2197c14a891f0b361d240374071836a000a037c23d23921a7c139406b80d609ec006802d027e056c15a8ff480d73f5c00681cb04f600b409f815b00ea00bc03784bf00d6352c04a83f30d6e031486f406b80d64e0c037c033005e0cb413e88d5125214fc7f2806b84f600b42ad813e80c7012c2d48026808f138c56440419716000a017c06d005e157c020404594b647a476a402f805e01b2020c02d086100be0168331000500b6017855b005e0104036855d00590106017855b04f600bc020855d01bd0106017835d06b6000c00681cb03521eec13d81a5058100de27e804a805f01040178037005601aa020c02f006e00ac13d91e7008203a40208037056a020c015802f02d6493c3458047008a2da438990b0808f0c7403f826e808b00dc015924f005e05ac3d0804104f60ddc0a6815d065a09344f287251ac621140228ac3001207f47f14045801a3c840198d6721f1010601b802f005609ec8f380371f320c5418c82b5010600bc015827b06ee0574331800d0082011402380ad15de1a0c0128063030a061c40e84bd04cd018e1968dc2808f2f845e28ac706222f6a022c00d08e2071c00182c9008a11ac0ba80c7010202142d48ac2808b003413d8c6524b211ba020c31500ee1a2c0ed846b010100de041802f001a09ec160829f006e01b402290bb008d00de041827b005e00dc1b1804123ce09ec00682c1053e000c5b484272391010601b8363010609ec00682c1053e00bc8f3800d0f7647243b84037810609ec00682c1053e00bc06f80370396003404a8063158e2b1411b81331c4212448e4850f088e29ec565403784f60034160829f039611c401b827b01be00341608c69264e0544238832d06d62354454800d04f61fac90c804100c62b140b1876f0eea0fac06a406380061dbc9e54041801a31a413d8041201a23544948fe508e200340c493c7097e018c0c5406b84f601c2023c0471376034461990e6808b01bc036403784f600347908fdd21ea531c6cf9090805f00bc01b8057008a00bc3b2821b06b60ffc2d48194808b0cfc01bc02f06b6003401b849104f60b0407d8045029a01cc3518fb703761cf4179880b00d500de017808f04f6003401b82c0811f00bc1ad8047008a01cc9cf800280e709ec00680c50581011e036800d09fe0d2c0014045805e05341ad80450056493c023832310b6379a023c2b5016a00140d58002808b00bc006827b05821eec01bc0c5217500be017802b008a00bc1ae800d1022011c23889bb006e00340e58d3d026501560b48c88808f09ec01783a906ba053c006804100561fac80688d51252056c02a81cb0e724c4440883d9008e1544039818f17c6023c39f89bb0b56169c2cc90c10d6e2302039cc69080a0a5403982ef0285011e13d800d008200ac3f5900d11aa24a4466916702b601540e58739008e023c7a593bd035a0ed44dd906f21824ed47be408f801a072c58c9363006d011e6348405052a39542c980ef02b1011613d800d02b620441ae83ff0182031409e4037a9923ca2017d411006e0d4401740378752011c017847104f6003402081cf050a23544548887008a) (ReplayFast.packedGroup 6 0x17c5d240b9857e0ae400680950cda02d411080cb17a602e42d48c150682472415980b5017216a404a866d0572039409b80d501c2144406c801c81730254336822117a6032c0a480b903fa451490b81f901b603c205ac17b026102a6a6384ff068e000a041c0c7016a020c1a280a903f901760018009068a017201bc13f039600dc06bc0a324f62bcc1c2883901ad00de9ef8036810752fc1f483e7157500ce196803280db28a4041403f807e01b2089c9d300d90236041808d00d9040e081806c80270cb40094035806a020a088d49500d9043e1968624800f001c041410d821e01b207cc32d01f1042e192806c820f049c041407b80f6020a07dc2ab010503de19683e081130cb4044808281eb1024041400180021f9a012c025010503ce237808281df177c04140ed82da01b2073c32d1aa503967e0808281bb020c402806c81ab50dc04140d39d22020a068c0012201031e19682ac81830b4404140bd881e020a05ac32d16e102ce7f780828163043404140af80022d3a055c32d0c61028e18b806c8133020ca39806c812f10ec036408f865a3e1a045c00125ad021e18a806c80ff0d840364079851201b2039c2cf010501c61ad806c80df00047fd406b80024062034c2a30105018e143806c80c30004807405d80023ef202dc001205101660008ee680af000480d405580023ff2028c0011ddd0136000900a8093000481b40478002410a022c0012061010637c8082807b000480a402f9f1e438408e90f6805b3dec87a90b5023a42b200ac3d9002a000c04180a70566027c016806d005e296c40783ff07ee177c10985ab01ce065a017c02d002a029c01e402d93a6005404f82b3014e020c00182b9005a00bc1ad83690c7e06448e4402f813e000c08d835d239251cc155803b0eee0092016c48d002b00b400a8a5b005e000c9ca803380da0abc0e588ff0bf600cc02b920f176100ce91c81cb01060eac17a833d24e500be00a8a5b005a0abc041828906ca0d640aa81cb01d100b61608083053e005452d804114b60eb40014015805e0abc016832d07fe020cab2849100661eec7118db3002a011405180a100060cb49558047280203ac15b40478a1e0262022c80f0f76011451494ce80731ae44e74033805a0cb41ff92ab00630cb401e402f805a020c160823d053e0cb41fb80c107fe4aac01783710f7608540f2402f95f2000a016c06d005a0d941708367084e020c157835905120554074402d80da274c000806d005a0da41ec82e11c7e04cc2918dbc805b00043f3802d25562b5410d8e3e805b00043f38bd301e2025460a82210fee4af45f78523181900760009040802f0cb40928008801b000481f4009a0420006004827b000200bc01680511a950026275800180620024006803103520004794835104f600b4018802b027e0ad40d4800d0002000c0199431003a012c03280170a0612e47f5401d8b4e12fc019800d006206a4148802f065a09ec01581cf050a23448e988cd22de00041f28189003a3cb2019c00d006206a40008039006612e4032804b00c2042a019c27b006200ac0d482b5001a0a44017832d006500e6017832d097e00c40d482b5001a0a4413d802b0067073c14288cd229638bc0068001000600b477b8f071afe3c92018c031026a13a4018c27b001a0b040008003005e0cb402380330072233446a916f125200c4024847100b2013490e805500b5016600684f50a0612e476e8f2d01663b02024c04704f60034160802d0b360bac024403184f60034160802f065a00cc01c88cd22ce011c32f8079000200b425f805908e24a8401883af123d016e77081a480b3011c13d800d058200bc19684bf000200cc01c88cd22ce00b42cd8e2f00610126023827b001a0b04000802f065a00b42cd82df0819011e006802f065a00cc01c8c690922011c46a89290092017476e4049801a000479440338aba0034001802f065a072c27181330066074c7f6824f020246ba023c00d00023cfa019c27b001a002a018c2df05d601a2004c0b7013900061d480310056011c018802f001201ac19692ed008e00cc0178001006200241b4805b0ab20162018c001292600c4023805b009212fc0384031801209ec016816f009212fc00080310f764ff47d6821b06e9016e004800d008e4dec017832d0b010166017832d04f61fac14288cd11ea0034160802d212e439407a910b076e57048408379047a505a024c04929260002024c04900121422024c0010ac206a400480310f76012421c8bee809306a43dd8009006200b413d800d058200040178be10442320c04280790b364c9c56a82eb0a060502004c009097e000417e800d00b6011c004805900923634019802f065a527c000836904f6056c04a86af119a459c04182df05d600b413d8f77010e0b1c7b74049801212fc00082fd04f6003402d815b0056011c0008009097e025435b8049092200b403183af1d0203aa031c00d00b6011c000827b02b600bc1b48033065a527c4669167005a0b7c17581d5015e023a02dc059005e0cb4976805a80bb12fc03985a90095016e0418001001212fc04a86b7005a09ec0b793fd008e287c019802f065a527c466914b22ce0b7c02e82b500b5017616f800d04f608f40578f9f07261caa02cc471001212fc00080950d6e01260e28062801301bc0238009056a))) (q (ReplayFast.packedGroup 5 0x38c06f8177006d001e084800502020acc06b809b0572025404e80dd035e089400880f1116a0244001800d003a2bec333866d01b202042348007095a01040ef81f2802302540078003164a0044336800c80232f4c95e8c14801f2f145ee92bd17c5001e037818300990016003800f000a1a2c0184005800e00c40078003000e16fc0028018801f001c0188007003e568c15782b907521eec007804f0c7636e40088025002a124401c800314b6001c00c80c312ea0d3c07892fd02be36f2012c003101e296c3dd85bf0032076c050897500da053c1a78083298d007e00f8031000d007e00387bb101e007c01280190005009606280a112ea056c39c8089013e096200fc003101e1eec0038019018a02844ba806d02b6053c0a3805c8033065c04785e2800f000c003801f0cfa0ad401586830352009c2d480192392039404c80a3004a148c746814b005204ccaad81671aea00fa014ce8d029601c4152401f8006001c013805f003206948e482c101ca0264051808d003e01e4031802900fe120474640278006006400380270576198c0d282fb08e202549c2806f1bf2121407e8044804f00640d2805f004e0b02014c0fb004a00ea013c0790032069417d800700be025416491c9270a026400f84470bae25ec4a58e410c1a35d417380c102190066089800780ee03a400c806300f20abc00385a900ee017c04c80a301ea034c1e5801f291a50c404391f70a22014c08f828b01d5007e03182af014602c403c809901ea0aec00f810d018205cc0124019800e16a403b809500be00a402c80270032071c2f380570d6e169c08f401980b20254160806b051a031400c8bc5158e2e945f0825725764e349ac40198032032a014c07700be4b3c0d291c9058206a40e3808b01ca50c463280f3010e4962003c077012a017c01482fb270a4b3c0d291c90592175c072897f1272011c15d808d009210b40288447000d014623e847b010a032a024cc692862012c03f8742808f00a48e480e505920694967938505f6027404a82c100a200740ad81a9010a4f94023808100b6022c56a8ac5159a13d42818475242e08a40dc804880ef01dc15d810880ef000c03b816910c2017c08481a900560ad434080b7019e076c1af8b69011602cc4d881bd01e601ec288898f015e3faa03bc003012a042401582b500ee2da414d8d1f0816215486f8081009611a403e815d03fa2b1495e81be80fb16d40854077856a01dc05080870176020202fc0b50006472402f80ad057e0ae4159809901460294060809701ea009413b80fe80bf0acc03e809501722f141028ac704ae02d42038a5d122e22c493c8bdb2776) (q (ReplayFast.packedGroup 4 0xafc955802b000202ac0a994611131001e04e8001000a001c05380150caa42ac170800b055e568c02794930f32003425e927b129a480407b8bb100590036a4980012b46001497e802f21e9002e00290ab0caa005405380010582002c062800d1762018497e91f901ed003600290ab002a00040098008800f0004002800703960034ad1804f0f76003c05484070005003e00280070396003402787bb000200cc001400d800e00140e5810100020b0400580c5017e00345d880550096020412f84bf095a13d42fa803c801b4aac0788a5b004603440074007800a00340718007000200141198011000e0ae404a8001002e002406f8105089a33d43a2823513ee2f4a00bc00d057200044088066801b0014049809b056600340e081c3020e0202006c007057200040028233001a00460bc8bb100050036a308016800f0ae400080050f76296c3b5810f0abe002403a82330026098407340018002001415f81108003001400082b9022100060848005000e16ac13285a9001a029c0568015132e040c1608069191200245b281e70c720002006c00502220014003826500360374159809b019206dc13280ed01ba4be400680cd00ea068c39c80bd106603ba006c5ab04ca16a401a80d5281e010c0324007800a069c0028111000e0acc15c8005039a) (ReplayFast.packedGroup 2 0x400185ab0b524bf4a30800505760022002c001000a000c2d585a928c20ea400381cb001a001400183a9000e002c01040078002000c2d585a925fa518415c8008800700040028007057e0ad40e59239001e1a0c34580031762067c67580f900e60b12007c005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36497 : (runProg 6 (evenMask 217) (s36497,get4 s36497 0) p36497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h92 h96 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s36497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3212,Z7199,(R u1 Z3 1)⟩,⟨Z702,(R (R Z4058 u22 22) u86 86),Z702,Z702⟩,⟨Z1553,(R (R Z5406 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2530 113),Z6442,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z152,Z3345,Z7451,Z152⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4786 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z1845 104),Z5583,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2688 84),(R (R Z6612 u44 44) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3575,Z7739,(R u15 Z320 15)⟩,⟨Z1235,Z4987,Z1235,Z1235⟩,⟨(R Z2002 u40 40),Z5887,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,(R (R Z6788 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨Z502,Z3761,Z502,Z502⟩,⟨Z1361,(R (R Z5321 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2312,(R (R Z6151 u44 44) u108 108),Z2312,Z2312⟩,⟨(R u63 Z3024 63),(R Z6974 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3241 63),(R (R Z7243 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z728 15),(R (R (R Z4269 u22 22) u86 86) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5431,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6488 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3399,(R (R Z7618 u44 44) u108 108),(R u84 Z184 84)⟩,⟨(R u84 Z949 84),Z4825,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1892,Z5650,Z1892,Z1892⟩,⟨(R u113 Z2738 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3632,(R (R Z7790 u44 44) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1274,Z5034,Z1274,Z1274⟩,⟨(R u104 Z2066 104),Z5994,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6834 u44 44) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z545 79),Z3810,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1401,(R (R Z5340 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6198,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3071,(R (R Z7004 u44 44) u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3261 127),(R (R Z7285 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u79 Z751 79),(R (R Z4300 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1756 106),Z5509,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2594,Z6532,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z227 65),Z3458,(R Z7650 u92 92),(R u65 Z227 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z4939 u22 22) u86 86),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1930,(R Z5724 u96 96),Z1930,Z1930⟩,⟨(R Z2778 u22 22),Z6721,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z420 1),Z3666,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1298,(R (R Z5083 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2099,Z6031,Z2099,Z2099⟩,⟨(R u113 Z2956 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z593,Z3848,Z593,Z593⟩,⟨Z1471,(R (R Z5361 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6264,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3124,Z7052,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3296 127),(R (R Z7365 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u79 Z785 79),Z4620,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1797,(R Z5536 u96 96),Z1797,Z1797⟩,⟨Z2645,Z6568,Z2645,Z2645⟩⟩,⟨⟨Z291,Z3505,(R (R Z7692 u44 44) u108 108),Z291⟩,⟨Z1141,Z4964,Z1141,Z1141⟩,⟨Z1960,Z5790,Z1960,Z1960⟩,⟨(R u63 Z2815 63),Z6746,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z480,Z3706,Z480,Z480⟩,⟨Z1323,(R Z5139 u96 96),Z1323,Z1323⟩,⟨(R u106 Z2182 106),Z6090,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2998,Z6916,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z646 79),Z3879,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,(R (R Z5380 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2510 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3166 127),Z7128,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3218,Z7219,(R u1 Z9 1)⟩,⟨(R u110 Z707 110),Z4088,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5410 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6455 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3359,(R Z7567 u92 92),(R Z164 u20 20)⟩,⟨(R u84 Z905 84),(R (R Z4790 u22 22) u86 86),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1854,(R Z5598 u96 96),Z1854,Z1854⟩,⟨(R u84 Z2692 84),Z6626,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3587,Z7756,(R u79 Z340 79)⟩,⟨Z1242,(R Z5002 u96 96),Z1242,Z1242⟩,⟨(R u104 Z2009 104),Z5951,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6810,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z506,Z3765,Z506,Z506⟩,⟨Z1381,(R (R Z5326 u22 22) u86 86),Z1381,Z1381⟩,⟨(R Z2318 u46 46),Z6162,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3036 63),(R Z6981 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3249 127),(R (R Z7252 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z735 15),(R (R Z4274 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6498,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z189,Z3418,(R (R Z7626 u44 44) u108 108),Z189⟩,⟨Z960,(R Z4857 u96 96),Z960,Z960⟩,⟨Z1897,Z5668,Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3639,(R (R Z7811 u44 44) u108 108),(R u88 Z391 88)⟩,⟨Z1286,Z5054,Z1286,Z1286⟩,⟨(R u104 Z2070 104),Z6007,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u49 Z2920 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3817,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1410,(R (R Z5344 u22 22) u86 86),Z1410,Z1410⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6210,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R Z3092 u44 44),(R (R Z7022 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3266 63),(R (R Z7327 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z755 79),(R (R Z4306 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1770,Z5516,Z1770,Z1770⟩,⟨(R u49 Z2607 49),Z6540,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3465,(R Z7658 u92 92),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),(R (R Z4943 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5748 u96 96),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2790,(R (R Z6726 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z434 65),Z3675,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1302,(R (R Z5087 u22 22) u86 86),Z1302,Z1302⟩,⟨(R Z2108 u42 42),(R Z6054 u92 92),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2972,Z6891,Z2972,Z2972⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3860,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1481,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6288,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3136 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R (R Z7391 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R Z810 u96 96),Z4738,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1813,(R Z5540 u96 96),Z1813,Z1813⟩,⟨Z2658,(R (R Z6583 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R Z297 u86 86),Z3522,(R (R Z7700 u44 44) u108 108),(R Z297 u86 86)⟩,⟨(R Z1154 u24 24),Z4969,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 (R u104 Z1964 104) 110),Z5811,(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R u127 Z2834 127),Z6754,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3721,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1333,Z5156,Z1333,Z1333⟩,⟨Z2204,Z6102,Z2204,Z2204⟩,⟨Z3004,Z6930,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z660 79),Z3884,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1513,(R (R Z5385 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2515 49),Z6339,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3186,Z7135,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u110 Z3222 110),(R Z7228 u92 92),(R u65 Z19 65)⟩,⟨Z711,(R (R Z4128 u22 22) u86 86),Z711,Z711⟩,⟨(R Z1627 u24 24),(R (R Z5415 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),(R Z6464 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3376,Z7587,(R u84 Z173 84)⟩,⟨Z935,(R (R Z4796 u22 22) u86 86),Z935,Z935⟩,⟨(R Z1868 u108 108),(R Z5605 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2705 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3613,(R (R Z7762 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1259,(R Z5009 u96 96),Z1259,Z1259⟩,⟨(R u104 Z2058 104),Z5959,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u104 Z2888 104),(R Z6819 u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3773,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1389 u92 92),(R (R Z5330 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u110 Z2328 110),Z6175,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3050 127),Z6989,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3253 127),(R (R Z7260 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),(R (R Z4280 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1734 u42 42),(R Z5456 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2571 113),Z6510,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3434,(R (R (R Z7638 u44 44) u92 92) u108 108),(R u1 Z201 1)⟩,⟨(R u84 Z999 84),(R (R Z4905 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1912,(R Z5714 u96 96),Z1912,Z1912⟩,⟨Z2761,Z6703,Z2761,Z2761⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3645,(R (R Z7836 u44 44) u108 108),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1290,(R (R Z5074 u22 22) u86 86),Z1290,Z1290⟩,⟨(R u104 Z2077 104),Z6018,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u49 Z2930 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z573,Z3829,Z573,Z573⟩,⟨(R Z1418 u20 20),(R (R Z5350 u22 22) u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u110 Z2390 110),(R (R Z6216 u44 44) u108 108),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3099,Z7034,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3270 63),(R Z7340 u92 92),(R u65 Z70 65)⟩,⟨(R u15 Z761 15),Z4388,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1783,Z5520,Z1783,Z1783⟩,⟨(R u113 Z2622 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z251,Z3491,(R (R (R Z7673 u44 44) u92 92) u108 108),Z251⟩,⟨Z1065,(R (R Z4948 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u110 (R u104 Z1952 104) 110),(R Z5752 u96 96),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R Z2802 u86 86),Z6731,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z446 65),Z3684,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,(R Z5104 u96 96),Z1306,Z1306⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6066,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R Z2988 u42 42),Z6899,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,⟨Z1495,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1495,Z1495⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6308,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3151 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R (R (R Z7429 u44 44) u92 92) u108 108),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4752 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,Z5550,Z1818,Z1818⟩,⟨(R Z2670 u20 20),Z6594,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u15 Z302 15),Z3542,(R (R Z7718 u44 44) u108 108),(R u15 Z302 15)⟩,⟨(R u88 Z1161 88),Z4975,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1969,Z5824,Z1969,Z1969⟩,⟨(R u127 Z2846 127),Z6761,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z491,Z3735,Z491,Z491⟩,⟨(R Z1337 u92 92),Z5189,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2230,(R Z6122 u92 92),Z2230,Z2230⟩,⟨(R u106 Z3008 106),(R Z6959 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z677,(R (R Z3986 u22 22) u86 86),Z677,Z677⟩,⟨Z1533,(R (R Z5389 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u49 Z2521 49),Z6412,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R Z3198 u46 46),Z7149,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3234 63),(R Z7235 u92 92),(R u65 Z23 65)⟩,⟨(R u110 Z715 110),(R (R Z4258 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1631 u24 24),(R Z5420 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),(R (R (R Z6475 u44 44) u92 92) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3393,(R (R Z7600 u44 44) u108 108),(R u84 Z179 84)⟩,⟨(R Z939 u20 20),Z4813,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1879,Z5615,Z1879,Z1879⟩,⟨(R u113 Z2727 113),Z6667,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z364,Z3617,(R (R Z7771 u44 44) u108 108),Z364⟩,⟨Z1265,Z5017,Z1265,Z1265⟩,⟨(R u104 Z2062 104),Z5978,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2897 104),(R Z6827 u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3795,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,(R (R Z5336 u22 22) u86 86),Z1395,Z1395⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6190,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3061 127),Z6993,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3257 127),Z7269,(R u1 Z41 1)⟩,⟨(R u79 Z747 79),(R (R Z4296 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1749 106),Z5471,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2575 113),(R (R Z6515 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3451,(R Z7643 u92 92),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4918,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1920,(R Z5719 u96 96),Z1920,Z1920⟩,⟨Z2774,Z6715,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),Z3654,Z7852,(R u1 Z408 1)⟩,⟨Z1294,(R (R Z5078 u22 22) u86 86),Z1294,Z1294⟩,⟨(R u104 Z2081 104),Z6024,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2947 113),Z6861,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z586,Z3842,Z586,Z586⟩,⟨Z1456,(R (R Z5354 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u110 Z2394 110),Z6228,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R (R Z3120 u92 92) u108 108),Z7042,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3274 63),Z7352,(R u1 Z89 1)⟩,⟨(R u15 Z765 15),Z4420,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1788,Z5531,Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z6559,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3498,(R Z7685 u92 92),(R Z268 u22 22)⟩,⟨(R Z1072 u86 86),Z4953,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1956,Z5760,Z1956,Z1956⟩,⟨Z2806,Z6739,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z452 65),Z3699,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1319,Z5112,Z1319,Z1319⟩,⟨(R u106 Z2172 106),Z6079,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2992,Z6909,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z630 15),Z3875,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1500,(R (R Z5374 u22 22) u86 86),Z1500,Z1500⟩,⟨(R (R Z2479 u40 40) u44 44),Z6314,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3162 127),(R Z7115 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,Z7444,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4764,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,Z5556,Z1834,Z1834⟩,⟨Z2678,Z6607,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z314 15),Z3560,(R (R Z7726 u44 44) u108 108),(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4980 u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1990,Z5864,Z1990,Z1990⟩,⟨(R u127 Z2852 127),(R (R Z6774 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3756,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1341,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6132,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3013,Z6969,Z3013,Z3013⟩⟩,⟨⟨Z688,Z4018,Z688,Z688⟩,⟨(R Z1549 u96 96),(R (R Z5395 u22 22) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2526 113),Z6420,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3208,(R (R Z7166 u44 44) u108 108),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u110 Z3213 110),(R Z7215 u92 92),(R u1 Z4 1)⟩,⟨(R u110 Z704 110),(R (R Z4059 u22 22) u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5407 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),Z6446,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z156,Z3351,Z7458,Z156⟩,⟨(R Z888 u20 20),(R (R Z4787 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1848,(R Z5587 u96 96),Z1848,Z1848⟩,⟨(R u84 Z2689 84),Z6618,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3579,(R (R Z7743 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1236,Z4988,Z1236,Z1236⟩,⟨(R u104 Z2004 104),Z5915,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2880 u40 40),Z6790,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u106 Z503 106),Z3762,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1364,(R (R Z5323 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2313,(R (R Z6152 u44 44) u108 108),Z2313,Z2313⟩,⟨(R u63 Z3025 63),(R (R (R Z6977 u44 44) u92 92) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3244 63),Z7247,(R u65 Z28 65)⟩,⟨(R u15 Z730 15),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5432 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6490 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z185,Z3412,Z7620,Z185⟩,⟨(R u84 Z950 84),(R Z4827 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,Z5652,Z1893,Z1893⟩,⟨(R u113 Z2739 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3633,Z7794,(R (R Z379 u24 24) u40 40)⟩,⟨Z1282,Z5051,Z1282,Z1282⟩,⟨(R u104 Z2067 104),Z5998,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6836,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z550 79),Z3811,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1404,Z1404⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6202,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3080,Z7006,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3263 127),(R (R Z7286 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u79 Z752 79),(R (R Z4302 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1758 106),(R Z5510 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2596 49),Z6534,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3460,(R Z7651 u92 92),(R u65 Z232 65)⟩,⟨Z1023,(R (R Z4940 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1931,(R Z5730 u96 96),Z1931,Z1931⟩,⟨(R Z2779 u22 22),Z6722,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z423 1),Z3668,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1299,(R (R Z5084 u22 22) u86 86),Z1299,Z1299⟩,⟨(R Z2104 u42 42),Z6034,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),Z6881,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z602,Z3849,Z602,Z602⟩,⟨Z1478,(R (R Z5362 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6274 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3125 63),Z7058,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3298 127),Z7367,(R u1 Z103 1)⟩,⟨(R u79 Z789 79),Z4733,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1798,(R Z5537 u96 96),Z1798,Z1798⟩,⟨Z2647,Z6572,Z2647,Z2647⟩⟩,⟨⟨(R Z294 u86 86),Z3517,Z7694,(R Z294 u86 86)⟩,⟨Z1142,Z4965,Z1142,Z1142⟩,⟨(R u110 (R u104 Z1961 104) 110),Z5791,(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R u63 Z2820 63),Z6749,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3716,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1324,(R Z5144 u96 96),Z1324,Z1324⟩,⟨(R (R u106 Z2186 106) u108 108),Z6094,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u106 Z3001 106),(R Z6920 u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z647 79),Z3880,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,(R (R Z5381 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2511 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3175,Z7129,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u110 Z3219 110),(R (R Z7222 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z708,(R (R Z4125 u22 22) u86 86),Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5412 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6456 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3372,(R (R (R Z7573 u44 44) u92 92) u108 108),(R Z165 u20 20)⟩,⟨(R Z915 u86 86),(R (R Z4791 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 Z1856 104),(R Z5599 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u84 Z2693 84),Z6628,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3589,Z7757,(R u79 Z341 79)⟩,⟨Z1248,(R Z5003 u96 96),Z1248,Z1248⟩,⟨(R u104 Z2010 104),Z5954,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6813 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,⟨Z1382,(R (R Z5327 u22 22) u86 86),Z1382,Z1382⟩,⟨(R Z2319 u46 46),Z6166,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3037 63),Z6982,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3250 127),Z7254,(R u65 Z34 65)⟩,⟨(R u15 Z739 15),(R (R Z4275 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),Z6500,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z194,Z3420,Z7630,Z194⟩,⟨Z961,(R Z4858 u96 96),Z961,Z961⟩,⟨Z1900,Z5703,Z1900,Z1900⟩,⟨Z2750,(R (R Z6687 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u104 Z392 104),Z3641,Z7815,(R u104 Z392 104)⟩,⟨Z1287,Z5055,Z1287,Z1287⟩,⟨(R u104 Z2071 104),(R (R Z6010 u44 44) u108 108),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u49 Z2921 49),Z6845,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3823,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R (R Z5346 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6211,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3093,(R (R Z7028 u44 44) u108 108),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3267 63),(R Z7332 u92 92),(R u65 Z67 65)⟩,⟨(R u79 Z757 79),(R (R Z4310 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1771,Z5517,Z1771,Z1771⟩,⟨(R u49 Z2609 49),Z6546,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3467,(R (R (R Z7662 u44 44) u92 92) u108 108),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R (R Z4944 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5749 u96 96),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2796,Z6728,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z437 65),Z3680,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1303,Z5088,Z1303,Z1303⟩,⟨(R u106 Z2110 106),Z6058,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2978,Z6893,Z2978,Z2978⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3861,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1482,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6292,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3137 63),(R Z7095 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,Z7396,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4740 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R Z5541 u96 96),Z1814,Z1814⟩,⟨Z2659,(R (R Z6584 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R Z298 u86 86),Z3524,Z7702,(R Z298 u86 86)⟩,⟨(R u88 Z1156 88),Z4970,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u110 (R u104 Z1965 104) 110),Z5812,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u127 Z2837 127),Z6755,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z486,Z3722,Z486,Z486⟩,⟨Z1334,Z5161,Z1334,Z1334⟩,⟨(R Z2212 u44 44),Z6103,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3005 106),Z6931,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z669,Z3885,Z669,Z669⟩,⟨Z1516,(R (R Z5386 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2517 49),Z6346,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3188,Z7136,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u110 Z3223 110),(R Z7229 u92 92),(R u65 Z20 65)⟩,⟨(R u110 Z712 110),Z4136,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1628 u24 24),(R (R Z5416 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),(R Z6470 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3378,(R (R Z7592 u44 44) u108 108),(R u84 Z175 84)⟩,⟨Z936,(R (R Z4797 u22 22) u86 86),Z936,Z936⟩,⟨Z1871,(R Z5606 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6662,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z349,Z3614,Z7766,Z349⟩,⟨Z1260,(R Z5010 u96 96),Z1260,Z1260⟩,⟨(R u104 Z2059 104),Z5960,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u88 Z2889 88),(R Z6820 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z524 15),Z3774,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1390 u92 92),(R (R Z5331 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u110 Z2329 110),Z6182,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3051 127),Z6990,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3254 127),Z7262,(R u1 Z38 1)⟩,⟨(R u79 Z744 79),(R (R Z4282 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1735,(R Z5462 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2572 113),Z6512,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3436,(R Z7640 u92 92),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4910 u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1913,(R Z5715 u96 96),Z1913,Z1913⟩,⟨Z2764,Z6706,Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3647,(R (R Z7846 u44 44) u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1291,(R (R Z5075 u22 22) u86 86),Z1291,Z1291⟩,⟨(R u104 Z2078 104),Z6019,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u49 Z2932 49),Z6854,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z577,Z3830,Z577,Z577⟩,⟨(R Z1420 u20 20),(R (R Z5351 u22 22) u86 86),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6222,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3108,Z7035,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3271 63),(R Z7341 u92 92),(R u65 Z71 65)⟩,⟨(R u15 Z762 15),Z4404,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1785,(R Z5521 u96 96),Z1785,Z1785⟩,⟨(R u113 Z2623 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z256,Z3493,(R (R (R Z7679 u44 44) u92 92) u108 108),Z256⟩,⟨Z1069,(R (R Z4949 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u104 Z1953 104),Z5756,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2803 u86 86),Z6733,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z447 65),Z3686,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z5105,Z1307,Z1307⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6070,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R Z2989 u42 42),Z6904,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z619 15),Z3868,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1496,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1496,Z1496⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6310,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3152 127),Z7104,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R Z7431 u92 92),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4754,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1821,Z5551,Z1821,Z1821⟩,⟨(R Z2671 u20 20),Z6595,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z305 15),Z3543,Z7722,(R u15 Z305 15)⟩,⟨(R u88 Z1162 88),Z4976,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u110 Z1970 110),Z5828,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u127 Z2847 127),Z6762,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3738,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1338 u92 92),(R (R Z5313 u22 22) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2235,Z6126,Z2235,Z2235⟩,⟨Z3009,Z6960,Z3009,Z3009⟩⟩,⟨⟨Z679,(R (R Z3988 u22 22) u86 86),Z679,Z679⟩,⟨Z1545,(R (R Z5391 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2522 49),Z6414,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3199,Z7150,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3235 63),(R Z7236 u92 92),(R u65 Z24 65)⟩,⟨(R u110 Z716 110),(R (R Z4260 u22 22) u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1659,Z5422,Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R (R (R Z6476 u44 44) u92 92) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3394,Z7604,(R u84 Z181 84)⟩,⟨(R Z940 u20 20),(R Z4815 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1880,Z5623,Z1880,Z1880⟩,⟨(R u113 Z2731 113),Z6670,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3618,(R (R Z7782 u44 44) u108 108),(R Z375 u40 40)⟩,⟨Z1267,Z5019,Z1267,Z1267⟩,⟨(R u104 Z2063 104),(R Z5982 u92 92),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2898 88),Z6829,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z539 79),Z3797,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1397,(R (R Z5337 u22 22) u86 86),Z1397,Z1397⟩,⟨(R u110 Z2377 110),Z6191,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3062 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3258 127),Z7270,(R u1 Z42 1)⟩,⟨(R u79 Z748 79),(R (R Z4297 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1752 106),Z5477,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2576 113),Z6522,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3452,(R Z7644 u92 92),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4920,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1922,(R Z5721 u96 96),Z1922,Z1922⟩,⟨(R Z2775 u22 22),Z6718,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z411 1),Z3661,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1295,(R (R Z5079 u22 22) u86 86),Z1295,Z1295⟩,⟨(R u104 Z2082 104),Z6026,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u113 Z2952 113),(R (R Z6869 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z587 u44 44),Z3843,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1464,(R (R Z5355 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u110 Z2398 110),Z6230,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R (R Z3121 u92 92) u108 108),Z7043,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3291 127),Z7353,(R u1 Z91 1)⟩,⟨(R u15 Z766 15),Z4600,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1789,(R Z5532 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z6562,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3500,(R Z7687 u92 92),(R Z270 u22 22)⟩,⟨(R Z1074 u86 86),(R Z4955 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1957,Z5783,Z1957,Z1957⟩,⟨(R u63 Z2808 63),Z6740,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z455,Z3701,Z455,Z455⟩,⟨Z1320,(R Z5116 u96 96),Z1320,Z1320⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z6082 u44 44) u108 108),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u106 Z2994 106),(R (R Z6912 u44 44) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z631 15),Z3876,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1501,(R (R Z5376 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6319,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u127 Z3163 127),(R Z7116 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z139,Z3331,Z7445,Z139⟩,⟨Z864,Z4767,Z864,Z864⟩,⟨(R (R Z1839 u40 40) u44 44),Z5558,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u84 Z2682 84),Z6608,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3561,Z7731,(R u15 Z315 15)⟩,⟨(R u88 Z1218 88),Z4981,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1998 u40 40),Z5869,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2855,Z6783,Z2855,Z2855⟩⟩,⟨⟨Z499,Z3758,Z499,Z499⟩,⟨Z1343,(R (R Z5317 u22 22) u86 86),Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z6139,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,(R Z6971 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z693 u46 46),Z4030,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5396 u22 22) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2527 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u110 Z3209 110),(R (R Z7183 u44 44) u108 108),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3216,Z7216,(R u1 Z5 1)⟩,⟨Z705,(R (R Z4060 u22 22) u86 86),Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5408 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6450 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z159,Z3352,(R (R Z7480 u44 44) u108 108),Z159⟩,⟨(R Z889 u22 22),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z1850 104),Z5589,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2690,Z6619,Z2690,Z2690⟩⟩,⟨⟨(R u79 Z331 79),Z3581,Z7745,(R u79 Z331 79)⟩,⟨Z1239,Z4989,Z1239,Z1239⟩,⟨(R u104 Z2006 104),(R (R Z5935 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2881 u24 24),Z6791,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z504 106),Z3763,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1366,(R (R Z5324 u22 22) u86 86),Z1366,Z1366⟩,⟨(R Z2316 u46 46),Z6158,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3031 63),(R Z6979 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3247 63),Z7248,(R u65 Z29 65)⟩,⟨(R u15 Z731 15),(R (R (R Z4271 u22 22) u86 86) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6492 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3413,(R (R Z7624 u44 44) u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z951 84),Z4836,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1894,(R Z5661 u96 96),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3635,(R (R Z7809 u44 44) u108 108),(R u88 Z385 88)⟩,⟨Z1283,Z5052,Z1283,Z1283⟩,⟨(R u104 Z2068 104),Z6000,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2912,Z6839,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z551 79),Z3813,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,(R (R Z5342 u22 22) u86 86),Z1406,Z1406⟩,⟨(R u110 Z2384 110),Z6203,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3086,(R (R Z7011 u44 44) u108 108),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3264,Z7290,(R u65 Z63 65)⟩,⟨(R u79 Z753 79),(R (R Z4304 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1761,Z5511,Z1761,Z1761⟩,⟨(R u49 Z2597 49),Z6536,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3463,(R (R (R Z7655 u44 44) u92 92) u108 108),(R u65 Z233 65)⟩,⟨Z1038,(R (R (R Z4941 u22 22) u86 86) u96 96),Z1038,Z1038⟩,⟨Z1934,(R Z5745 u96 96),Z1934,Z1934⟩,⟨Z2781,Z6723,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z424 1),Z3670,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1300,(R (R Z5085 u22 22) u86 86),Z1300,Z1300⟩,⟨(R Z2105 u42 42),Z6042,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2965,Z6884,Z2965,Z2965⟩⟩,⟨⟨(R Z612 u92 92),Z3854,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1479,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6275 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3127 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3316 u96 96),(R (R Z7389 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u79 Z791 79),(R (R Z4735 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1799,(R Z5538 u96 96),Z1799,Z1799⟩,⟨Z2652,Z6578,Z2652,Z2652⟩⟩,⟨⟨Z295,Z3519,Z7695,Z295⟩,⟨(R Z1150 u24 24),Z4966,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z1962 104),Z5803,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2824 63),Z6751,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3718,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1331,Z5148,Z1331,Z1331⟩,⟨Z2189,Z6095,Z2189,Z2189⟩,⟨Z3002,Z6921,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z656 79),Z3881,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R (R Z5382 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2513 49),(R (R Z6332 u44 44) u108 108),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3177,(R (R Z7132 u44 44) u108 108),Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u110 Z3220 110),Z7226,(R u1 Z12 1)⟩,⟨Z709,(R (R Z4126 u22 22) u86 86),Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5413 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6458 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3373,(R Z7577 u92 92),(R Z167 u20 20)⟩,⟨Z917,(R (R Z4793 u22 22) u86 86),Z917,Z917⟩,⟨(R u104 Z1857 104),(R Z5600 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2694,(R (R Z6654 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u79 Z343 79),Z3591,(R (R Z7760 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1256,(R Z5004 u96 96),Z1256,Z1256⟩,⟨Z2029,Z5957,Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),Z6816,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z517 15),Z3769,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1383,(R (R Z5328 u22 22) u86 86),Z1383,Z1383⟩,⟨(R u110 Z2326 110),Z6168,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3045 127),Z6984,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3251 127),Z7255,Z35⟩,⟨(R u15 Z741 15),(R (R Z4276 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R Z5454 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2569 113),Z6503,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3432,(R Z7633 u92 92),(R u1 Z199 1)⟩,⟨Z969,Z4859,Z969,Z969⟩,⟨Z1901,(R Z5708 u96 96),Z1901,Z1901⟩,⟨Z2753,(R (R Z6688 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u88 Z393 88),Z3642,(R (R Z7834 u44 44) u108 108),(R u88 Z393 88)⟩,⟨Z1288,Z5056,Z1288,Z1288⟩,⟨(R u104 Z2073 104),(R (R Z6011 u44 44) u108 108),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2927 49),Z6846,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z562,Z3826,Z562,Z562⟩,⟨(R Z1415 u20 20),(R (R Z5348 u22 22) u86 86),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u110 Z2388 110),(R (R Z6214 u44 44) u108 108),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R Z3094 u44 44),(R (R Z7029 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3268 63),(R Z7333 u92 92),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),(R (R Z4312 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1773,Z5518,Z1773,Z1773⟩,⟨(R u49 Z2610 49),Z6547,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,Z3488,(R Z7664 u92 92),Z244⟩,⟨Z1063,(R (R Z4946 u22 22) u86 86),Z1063,Z1063⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5750 u96 96),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2800,Z6729,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z440 65),Z3682,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,Z5102,Z1304,Z1304⟩,⟨Z2135,Z6062,Z2135,Z2135⟩,⟨(R Z2986 u42 42),(R (R Z6896 u44 44) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3863,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1491,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6298,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3139 63),Z7097,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R (R Z7418 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4747,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,Z5542,Z1815,Z1815⟩,⟨Z2664,Z6590,Z2664,Z2664⟩⟩,⟨⟨(R Z299 u86 86),Z3536,(R (R Z7707 u44 44) u108 108),(R Z299 u86 86)⟩,⟨(R u88 Z1158 88),Z4973,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z1966 104),Z5813,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z2840 127),Z6756,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z488,Z3724,Z488,Z488⟩,⟨(R Z1335 u92 92),Z5163,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R Z2214 u44 44),Z6110,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3006,Z6936,Z3006,Z3006⟩⟩,⟨⟨Z671,(R (R Z3910 u22 22) u86 86),Z671,Z671⟩,⟨Z1519,(R (R Z5387 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u49 Z2518 49),(R Z6402 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3192,(R (R Z7140 u44 44) u108 108),Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3225,(R Z7230 u92 92),(R u65 Z21 65)⟩,⟨(R u110 Z713 110),(R (R Z4254 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1629,(R (R Z5417 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2541,(R (R (R Z6473 u44 44) u92 92) u108 108),Z2541,Z2541⟩⟩,⟨⟨Z176,Z3380,Z7594,Z176⟩,⟨Z937,(R (R Z4798 u22 22) u86 86),Z937,Z937⟩,⟨Z1873,(R Z5607 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z6663,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3615,Z7767,Z353⟩,⟨Z1262,(R Z5011 u96 96),Z1262,Z1262⟩,⟨(R u104 Z2060 104),Z5962,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u88 Z2892 88),(R (R (R Z6824 u44 44) u92 92) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z525 15),Z3793,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1392 u92 92),(R (R Z5332 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u110 Z2330 110),(R Z6186 u92 92),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3056 127),Z6991,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3255 127),Z7264,(R u1 Z39 1)⟩,⟨(R u79 Z745 79),(R (R Z4284 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u42 42),(R Z5463 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2573 113),(R (R Z6513 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3437,(R Z7641 u92 92),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4911,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1918,(R Z5716 u96 96),Z1918,Z1918⟩,⟨Z2765,Z6710,Z2765,Z2765⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3649,(R (R Z7847 u44 44) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1292,(R (R Z5076 u22 22) u86 86),Z1292,Z1292⟩,⟨(R u104 Z2079 104),Z6022,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u113 Z2940 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z579,Z3831,Z579,Z579⟩,⟨Z1447,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1447,Z1447⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6223,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R Z3118 u108 108),Z7036,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨Z87,(R u63 Z3272 63),Z7343,Z87⟩,⟨(R u15 Z763 15),Z4408,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1786,Z5522,Z1786,Z1786⟩,⟨(R u113 Z2624 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z260,Z3495,(R (R (R Z7680 u44 44) u92 92) u108 108),Z260⟩,⟨(R Z1070 u86 86),(R (R Z4950 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z1954 104),Z5757,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2804 u86 86),Z6735,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3688,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1308,Z5106,Z1308,Z1308⟩,⟨(R u106 Z2170 106),Z6071,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2990 u42 42),(R Z6905 u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),Z3873,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1497,Z1497⟩,⟨(R (R Z2477 u44 44) u46 46),Z6311,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3153 127),(R Z7107 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,Z7434,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4756,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,Z5553,Z1822,Z1822⟩,⟨(R Z2672 u20 20),Z6598,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3553,(R (R Z7724 u44 44) u108 108),(R u15 Z308 15)⟩,⟨Z1181,Z4977,Z1181,Z1181⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6763,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z496,Z3739,Z496,Z496⟩,⟨Z1339,(R (R Z5314 u22 22) u86 86),Z1339,Z1339⟩,⟨(R Z2236 u108 108),Z6130,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3010 106),Z6961,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z682,Z3996,Z682,Z682⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5393 u22 22) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3200 u46 46),(R (R Z7164 u44 44) u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3237 63),(R Z7237 u92 92),(R u65 Z25 65)⟩,⟨(R u110 Z717 110),(R (R Z4262 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6482 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z182,Z3395,(R (R Z7607 u44 44) u108 108),Z182⟩,⟨(R Z941 u20 20),Z4817,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1885,Z5630,Z1885,Z1885⟩,⟨(R u113 Z2732 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3619,(R (R Z7788 u44 44) u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1268,Z5025,Z1268,Z1268⟩,⟨(R u104 Z2064 104),Z5990,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2900 88),Z6830,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z543 79),Z3799,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1398,(R (R Z5338 u22 22) u86 86),Z1398,Z1398⟩,⟨(R u110 Z2378 110),Z6194,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3063 127),Z6998,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3259 127),(R (R Z7278 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u79 Z749 79),(R (R Z4298 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1753 106),Z5486,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2577 113),Z6526,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3455,(R (R (R Z7647 u44 44) u92 92) u108 108),(R u65 Z225 65)⟩,⟨(R u84 Z1012 84),(R (R Z4937 u22 22) u86 86),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1923,(R Z5722 u96 96),Z1923,Z1923⟩,⟨(R Z2776 u22 22),(R Z6719 u92 92),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3663,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,(R (R Z5080 u22 22) u86 86),Z1296,Z1296⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3845,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1465,(R (R Z5359 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z7048 u44 44) u108 108),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3292 127),(R (R Z7357 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u15 Z767 15),Z4608,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,(R Z5533 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6564,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3501,Z7688,(R Z272 u22 22)⟩,⟨Z1075,Z4956,Z1075,Z1075⟩,⟨(R u110 Z1958 110),Z5784,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u63 Z2811 63),(R (R Z6743 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z459,Z3703,Z459,Z459⟩,⟨Z1321,Z5126,Z1321,Z1321⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z6083 u44 44) u108 108),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z2995,Z6914,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z634 15),Z3877,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5378 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6320,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u127 Z3164 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z141,Z3341,(R (R Z7448 u44 44) u108 108),Z141⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4784 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5578,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u84 Z2683 84),(R (R Z6610 u44 44) u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3566,(R (R Z7736 u44 44) u108 108),(R u15 Z317 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4982,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z1999 u40 40),Z5872,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2859,Z6784,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z500 106),Z3759,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1349,(R (R Z5318 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2241,Z6146,Z2241,Z2241⟩,⟨(R u63 Z3019 63),(R Z6972 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4046,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1551 u86 86),(R (R Z5404 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2528 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3210,(R Z7190 u92 92),Z3210,Z3210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u110 Z3217 110),Z7218,(R u1 Z6 1)⟩,⟨(R u110 Z706 110),Z4086,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5409 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6454 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3357,(R (R Z7482 u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),(R (R Z4789 u22 22) u86 86),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1851 104),Z5596,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u84 Z2691 84),Z6622,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3585,(R (R Z7754 u44 44) u108 108),(R u79 Z335 79)⟩,⟨Z1241,Z4990,Z1241,Z1241⟩,⟨(R u104 Z2007 104),Z5950,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6808,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z505 106),Z3764,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1367,(R (R Z5325 u22 22) u86 86),Z1367,Z1367⟩,⟨(R Z2317 u46 46),Z6159,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3035 63),(R Z6980 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3248 127),Z7249,(R u65 Z30 65)⟩,⟨(R u15 Z732 15),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5439,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6494,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3417,(R (R Z7625 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z952 84),(R Z4855 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1896,Z5663,Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3637,(R (R Z7810 u44 44) u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1285,Z5053,Z1285,Z1285⟩,⟨(R u104 Z2069 104),Z6006,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u49 Z2917 49),Z6840,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3816,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,(R (R Z5343 u22 22) u86 86),Z1407,Z1407⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6204,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3089,Z7013,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3265 63),Z7292,(R u65 Z65 65)⟩,⟨(R u79 Z754 79),(R (R Z4305 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,Z5512,Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6538,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3464,(R Z7657 u92 92),(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),(R (R Z4942 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1943,(R Z5747 u96 96),Z1943,Z1943⟩,⟨Z2787,Z6725,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z426 1),Z3672,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1301,(R (R Z5086 u22 22) u86 86),Z1301,Z1301⟩,⟨(R Z2107 u42 42),Z6050,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2966,Z6885,Z2966,Z2966⟩⟩,⟨⟨(R Z613 u108 108),Z3858,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1480,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6276 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3128 63),Z7066,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z113,Z3317,(R (R Z7390 u44 44) u108 108),Z113⟩,⟨(R u79 Z793 79),Z4737,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1812,(R Z5539 u96 96),Z1812,Z1812⟩,⟨Z2653,(R (R Z6582 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨(R Z296 u86 86),Z3521,Z7696,(R Z296 u86 86)⟩,⟨(R Z1153 u24 24),(R Z4968 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z1963 104),Z5807,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2826 63),(R Z6752 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3719,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1332,Z5153,Z1332,Z1332⟩,⟨Z2203,Z6098,Z2203,Z2203⟩,⟨(R u106 Z3003 106),(R (R Z6927 u44 44) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z658 79),Z3882,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,(R (R Z5384 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u49 Z2514 49),Z6338,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3182,Z7134,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3221,(R Z7227 u92 92),(R u1 Z18 1)⟩,⟨(R u110 Z710 110),(R (R Z4127 u22 22) u86 86),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5414 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6462 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z172,Z3375,(R (R Z7583 u44 44) u108 108),Z172⟩,⟨Z934,(R (R Z4795 u22 22) u86 86),Z934,Z934⟩,⟨(R u104 Z1863 104),(R Z5604 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2700,(R (R Z6655 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3595,(R (R Z7761 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1257,(R Z5008 u96 96),Z1257,Z1257⟩,⟨(R u104 Z2057 104),Z5958,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2886,(R Z6818 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z518 15),Z3771,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1388 u92 92),(R (R (R Z5329 u22 22) u86 86) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u110 Z2327 110),Z6174,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3049 127),(R (R Z6987 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3252 127),Z7256,(R u1 Z36 1)⟩,⟨(R u79 Z742 79),(R (R Z4278 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u42 42),(R Z5455 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2570 113),Z6504,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3433,(R Z7635 u92 92),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4894,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1911,(R Z5713 u96 96),Z1911,Z1911⟩,⟨Z2756,Z6702,Z2756,Z2756⟩⟩,⟨⟨(R u104 Z394 104),Z3644,(R (R Z7835 u44 44) u108 108),(R u104 Z394 104)⟩,⟨Z1289,(R (R Z5073 u22 22) u86 86),Z1289,Z1289⟩,⟨(R u104 Z2074 104),(R (R Z6012 u44 44) u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2929 49),Z6848,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z565,Z3828,Z565,Z565⟩,⟨(R Z1416 u20 20),(R (R Z5349 u22 22) u86 86),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u110 Z2389 110),(R (R Z6215 u44 44) u108 108),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R Z3096 u44 44),(R (R Z7030 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3269 63),(R (R (R Z7338 u44 44) u92 92) u108 108),(R u65 Z69 65)⟩,⟨(R u15 Z760 15),Z4384,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1774,Z5519,Z1774,Z1774⟩,⟨(R u113 Z2621 113),Z6548,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z247,Z3489,(R Z7665 u92 92),Z247⟩,⟨Z1064,(R (R Z4947 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u104 Z1951 104),(R Z5751 u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2801 u86 86),Z6730,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z441 65),Z3683,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1305,Z5103,Z1305,Z1305⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6063,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z2987,Z6898,Z2987,Z2987⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3864,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1494,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1494,Z1494⟩,⟨Z2454,(R Z6302 u92 92),Z2454,Z2454⟩,⟨(R u63 Z3140 63),Z7098,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,(R Z7424 u92 92),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4749,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z5547,Z1817,Z1817⟩,⟨(R Z2669 u20 20),Z6591,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z300,Z3540,Z7710,Z300⟩,⟨(R u88 Z1159 88),Z4974,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u110 Z1968 110),Z5814,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z2841 127),(R (R Z6759 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3733,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1336 u92 92),Z5164,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2229,Z6118,Z2229,Z2229⟩,⟨(R u106 Z3007 106),(R (R Z6941 u44 44) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z676,Z3978,Z676,Z676⟩,⟨Z1532,(R (R Z5388 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2520 49),Z6410,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3195,Z7142,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3232 63),(R (R (R Z7233 u44 44) u92 92) u108 108),(R u65 Z22 65)⟩,⟨Z714,(R (R Z4256 u22 22) u86 86),Z714,Z714⟩,⟨(R Z1630 u24 24),Z5419,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),(R (R (R Z6474 u44 44) u92 92) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3392,Z7595,(R u84 Z177 84)⟩,⟨(R Z938 u20 20),Z4799,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1874,Z5608,Z1874,Z1874⟩,⟨(R u49 Z2719 49),Z6666,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z354,Z3616,Z7768,Z354⟩,⟨Z1264,Z5012,Z1264,Z1264⟩,⟨(R u104 Z2061 104),Z5970,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6826 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z530 15),Z3794,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1393,(R (R Z5335 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2347,(R Z6187 u92 92),Z2347,Z2347⟩,⟨(R u127 Z3057 127),Z6992,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3256 127),(R (R Z7267 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z746 79),(R (R Z4294 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1737 u42 42),Z5465,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2574 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3439,(R Z7642 u92 92),(R u1 Z211 1)⟩,⟨(R u84 Z1006 84),Z4917,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1919,(R Z5717 u96 96),Z1919,Z1919⟩,⟨Z2767,Z6714,Z2767,Z2767⟩⟩,⟨⟨Z406,Z3651,(R (R Z7848 u44 44) u108 108),Z406⟩,⟨Z1293,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1293,Z1293⟩,⟨(R u104 Z2080 104),Z6023,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u113 Z2943 113),Z6860,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z582,Z3832,Z582,Z582⟩,⟨Z1452,(R (R Z5353 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6226,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R Z3119 u92 92),(R Z7041 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3273 63),(R (R Z7348 u44 44) u108 108),Z88⟩,⟨(R u15 Z764 15),Z4412,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1787,Z5528,Z1787,Z1787⟩,⟨(R u113 Z2632 113),Z6558,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z262,Z3496,(R (R (R Z7681 u44 44) u92 92) u108 108),Z262⟩,⟨(R Z1071 u86 86),(R (R Z4951 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u110 Z1955 110),Z5759,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2805 u86 86),Z6738,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z450 65),Z3697,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1314,Z5111,Z1314,Z1314⟩,⟨(R u106 Z2171 106),Z6078,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2991 u42 42),Z6907,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z622 15),Z3874,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R (R Z5373 u22 22) u86 86),Z1499,Z1499⟩,⟨(R (R Z2478 u40 40) u46 46),Z6312,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3154 127),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,(R (R Z7439 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4757 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,Z5555,Z1828,Z1828⟩,⟨(R Z2673 u20 20),Z6600,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z309 15),Z3559,(R (R Z7725 u44 44) u108 108),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4979,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1989,Z5863,Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z6769,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z497,Z3741,Z497,Z497⟩,⟨(R Z1340 u92 92),(R (R Z5315 u22 22) u86 86),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2237 u108 108),Z6131,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z3011 106),(R (R Z6966 u44 44) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z683,Z4014,Z683,Z683⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5394 u22 22) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),Z6419,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3201 u46 46),(R (R Z7165 u44 44) u108 108),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3238 63),Z7238,(R u65 Z26 65)⟩,⟨Z718,(R (R Z4266 u22 22) u86 86),Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6486 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3397,Z7611,(R u84 Z183 84)⟩,⟨(R u84 Z948 84),Z4823,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1886,Z5648,Z1886,Z1886⟩,⟨(R u113 Z2733 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3620,(R (R Z7789 u44 44) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1273,Z5027,Z1273,Z1273⟩,⟨(R u104 Z2065 104),Z5992,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6831,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z544 79),Z3800,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1400,(R (R Z5339 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6196,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3068,Z7000,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3260 127),(R (R Z7284 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),(R (R Z4299 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1755 106),Z5504,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2593,Z6530,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z226 65),Z3456,(R Z7649 u92 92),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4938 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1924,(R Z5723 u96 96),Z1924,Z1924⟩,⟨(R Z2777 u22 22),Z6720,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3665,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1297,(R (R Z5082 u22 22) u86 86),Z1297,Z1297⟩,⟨Z2096,Z6030,Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3847,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1470,(R (R Z5360 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6256,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7051,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3295 127),Z7359,(R u1 Z100 1)⟩,⟨(R u15 Z768 15),Z4610,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1796,(R Z5534 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2636 113),Z6566,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z282,Z3503,Z7689,Z282⟩,⟨Z1129,Z4962,Z1129,Z1129⟩,⟨(R u110 Z1959 110),Z5785,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z2814 63),Z6745,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z471,Z3704,Z471,Z471⟩,⟨Z1322,(R Z5138 u96 96),Z1322,Z1322⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z6084 u44 44) u108 108),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u106 Z2997 106),Z6915,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z645 79),Z3878,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R (R Z5379 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z6326,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3165 127),Z7127,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z146,Z3342,Z7450,Z146⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4785 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5581,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2684,(R (R Z6611 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z318 15),Z3572,Z7738,(R u15 Z318 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4983,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2001 u40 40),Z5879,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,Z6785,Z2860,Z2860⟩⟩,⟨⟨(R u106 Z501 106),Z3760,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1355,(R (R Z5319 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2295,(R (R Z6150 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u63 Z3023 63),(R Z6973 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4057 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5405 u22 22) u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2529 113),Z6438,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u110 Z3211 110),(R (R Z7197 u44 44) u108 108),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36497 ok36497)
