import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s34087 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522857) (lf 108861583835156) (lf 90117)) (node (lf 6509830173) (lf 10939269174) (lf 990900775847329862) (lf 6509830173)) (node (lf 13893197963) (lf 131948911968296) (lf 13893197963) (lf 13893197963)) (node (lf 131957033582820) (lf 12819136548) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731907717) (lf 3424597) (lf 103365099356196) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 113262784872526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972369477) (lf 9298239971626505338924) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992464) (lf 15838576735) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 720655664502898824) (lf 3408255) (lf 127554758180906) (lf 720655664502898824)) (node (lf 2007229) (lf 1080943082922639376) (lf 2007229) (lf 2007229)) (node (lf 138003407855819) (lf 1080981565829988416) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266907) (lf 1062968266563772504) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107389979) (lf 1008895937198424092) (lf 129757942218856) (lf 6107389979)) (node (lf 1564859) (lf 774704901438930972) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 630578720997998600) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 7748524298456525225992) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1204363) (lf 3227955) (lf 8560090972305744085012) (lf 1204363)) (node (lf 1368227) (lf 138551552344118) (lf 8117513259410799607882) (lf 1368227)) (node (lf 129755929673868) (lf 1008919572671741992) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846250187) (lf 1062939679261450276) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3408225) (lf 8560172045895129923620) (lf 1155085)) (node (lf 95119232770189) (lf 13087211604) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 1008901980485746734) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332403) (lf 891820484734795844) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 13087211555) (lf 115460666966066) (lf 12013756563)) (node (lf 1531963) (lf 79169132609552) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 8043744299713359953998) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 81372987424776) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 10939727912) (lf 8707746011679214305340) (lf 51131384569869)) (node (lf 1613893) (lf 1008892084880850972) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1004418174752014344) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 6567707499954620760076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 7748542319452104507412) (lf 4630814725)) (node (lf 30239724199943) (lf 107214866939962) (lf 9003002015344788996178) (lf 30239724199943)) (node (lf 999912930287337614) (lf 1135039055815114792) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980484331) (lf 1004421475568648234) (lf 16980484331) (lf 16980484331))) (node (node (lf 11611021453) (lf 3342701) (lf 11140726822) (lf 11611021453)) (node (lf 61026049810471) (lf 119859854639194) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 1008923970718318646) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867093) (lf 945864779774967878) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312389) (lf 927831143100301328) (lf 118760409858116) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 1134986279256588304) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 1008926169741606996) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 93467615510536) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615939732) (lf 1008900885470511148) (lf 8560181070686570725444) (lf 8117414157133615939732)) (node (lf 5973270597) (lf 9298086840443081441308) (lf 5973270597) (lf 5973270597)) (node (lf 16443547845) (lf 909832137485139980) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 9395896332) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 8560280123490093989908) (lf 10134560903)) (node (lf 1400875) (lf 131954482479168) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 94566053576748) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927727) (lf 14966898758) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706443) (lf 3408249) (lf 9002893904764476096550) (lf 13892706443)) (node (lf 12550824083) (lf 6346382602065745772560) (lf 12550824083) (lf 12550824083)) (node (lf 8120901717) (lf 9298167921729048674362) (lf 8120901717) (lf 8120901717)) (node (lf 7986798647) (lf 122609640030288) (lf 7986798647) (lf 7986798647))) (node (node (lf 1777815) (lf 783715955829489692) (lf 14496235600) (lf 1777815)) (node (lf 12685107373) (lf 981863891657768976) (lf 12685107373) (lf 12685107373)) (node (lf 141302345474209) (lf 8855446081551400173658) (lf 141302345474209) (lf 141302345474209)) (node (lf 974943) (lf 7231970428395444469768) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 927848737299611694) (lf 8560235113882099269700) (lf 1319067)) (node (lf 5973352457) (lf 94561624227880) (lf 5973352457) (lf 5973352457)) (node (lf 16577781959) (lf 1004410478975811604) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 7748371182666264117268) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 118757188632596) (lf 155659)) (node (lf 1319069) (lf 10939433014) (lf 7969939304621831503942) (lf 1319069)) (node (lf 14832722117) (lf 1080966172666970152) (lf 14832722117) (lf 14832722117)) (node (lf 16108036324) (lf 1004410480049553444) (lf 16108036324) (lf 16108036324))) (node (node (lf 5033271307) (lf 3490135) (lf 11006509092) (lf 5033271307)) (node (lf 33538124898341) (lf 117658683621460) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045651) (lf 1008901980485500974) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107241) (lf 16376389748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87970662154376) (lf 3539327) (lf 846770193803214890) (lf 87970662154376)) (node (lf 12684927125) (lf 774698305040252944) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956933029609626) (lf 1080987063388209216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1062970471157170268) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 107212853674012) (lf 8117414167024857743410) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 774704903452196892) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 1004392885984198664) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 972852292208951304) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3359031) (lf 7748515297854340235284) (lf 1597587)) (node (lf 24741763391493) (lf 927848738104918074) (lf 1098993765584617552) (lf 24741763391493)) (node (lf 1695823) (lf 8053751848) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 1004410480183771174) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740152582149) (lf 3514795) (lf 1044925280483409956) (lf 24740152582149)) (node (lf 130303739125901) (lf 1080981569252753494) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426915254343) (lf 8265105211006091182126) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 945863680263340100) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 878287698908119056) (lf 129754318340146) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1134986279256506384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 8265123242996786741326) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 7453151213295266594824) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280076) (lf 783720904101576748) (lf 8707755018878469062716) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 837755300651417628) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1044909887320743944) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 90169349013516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 9002920916466635718676) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 113262784528448) (lf 8707908156658962727000) (lf 88859811120682653817520134)) (node (lf 6510223439) (lf 94563637575724) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091565) (lf 1044928579018416170) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6346382602072256233604) (lf 3441009) (lf 127554489745446) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 1080987068958376032) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571222) (lf 1008908577555349562) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172250681428) (lf 990900776048754758) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3691175955) (lf 963859940119330832) (lf 134153572876356) (lf 3691175955)) (node (lf 35738222026797) (lf 927820696129224720) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 1080987063388209236) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 108860778528776) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270363) (lf 94568939716652) (lf 7748542345840383574084) (lf 270363)) (node (lf 7047094343) (lf 1080949679992766492) (lf 7047094343) (lf 7047094343)) (node (lf 1892455) (lf 945832893937762316) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 129751768203276) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 9003056024455457079316) (lf 13355835527)) (node (lf 58827831877675) (lf 138551552344128) (lf 58827831877675) (lf 58827831877675)) (node (lf 102158438002440724053245970) (lf 1008900880974118956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 778320) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 972868784883367974) (lf 7600842263877932630150)) (node (lf 1548467) (lf 702640712344371216) (lf 1548467) (lf 1548467)) (node (lf 1794139) (lf 963883575726948416) (lf 1794139) (lf 1794139)) (node (lf 66528306077785) (lf 129755190755408) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563844233) (lf 837759151358033948) (lf 16375513168) (lf 14563844233)) (node (lf 139100906021037) (lf 9298167898639304491024) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564941984) (lf 9298239996915272777818) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 8560136001704948105224) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 963877534318641198) (lf 9002983993249698086980) (lf 1826977)) (node (lf 12101532535098593296392) (lf 94563637493800) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 66528037642343) (lf 1004413777510744084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 7231871355800711905300) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 134150351650836) (lf 1138821)) (node (lf 1843361) (lf 119857706909750) (lf 9002983994349209714758) (lf 1843361)) (node (lf 14832722061) (lf 5637668904) (lf 14832722061) (lf 14832722061)) (node (lf 7449960523) (lf 122606553006116) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403029131) (lf 3440987) (lf 127554355527716) (lf 10403029131)) (node (lf 59927477723179) (lf 123151745450019) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 95663149285422) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507124990184) (lf 1004418177570586674) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5570207763) (lf 102265520676922) (lf 8560172049193664806954) (lf 5570207763)) (node (lf 1098981675118133396) (lf 8855211853688846254096) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725987057755) (lf 1135039055815114816) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 1099008066416705644) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 95668450738216) (lf 1044932977064804402) (lf 14698111115)) (node (lf 565315) (lf 8855211860285916020764) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 801715506838388744) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 1098953083654373384) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 9002893894868871446548) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 963877535123947578) (lf 1098997064119550032) (lf 10773348921001831055364)) (node (lf 61028197556239) (lf 117655797940264) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788193594314408036) (lf 1099000915765919782) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997285959254020) (lf 3260771) (lf 93469628776486) (lf 9887652997285959254020)) (node (lf 846771849111306380) (lf 1135024766928781398) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151174) (lf 1008908577555300406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315731) (lf 990899676537126980) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 878297594512916496) (lf 115461338054716) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 9297996761853464100880) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 1008919574282502222) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792886373586534460) (lf 8707529810309797806088) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186381) (lf 94568939257900) (lf 1062952873400860732) (lf 103914386186381)) (node (lf 127008023109831) (lf 1080949679992602652) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 666609717040283660) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 91268860657676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 1062930883168305172) (lf 11074183301)) (node (lf 126455045701766) (lf 117660831105088) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750412305) (lf 837764092986343468) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167084) (lf 14966734898) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154255887) (lf 3539313) (lf 7231970444888118886438) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1135030264486920288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348821) (lf 8265069188806141919290) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549875) (lf 1099000917913403462) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237127) (lf 1008895936393117712) (lf 120959567364166) (lf 1237127)) (node (lf 68723570860077) (lf 1008885487811330064) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800657) (lf 1135039055815114836) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056891) (lf 120955406614536) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 1135001672419401772) (lf 945863679390908484) (lf 778273)) (node (lf 7047012361) (lf 8265105201110486532124) (lf 7047012361) (lf 7047012361)) (node (lf 7986798631) (lf 1044940126306500620) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 8560172032700990390284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 7969741127546529169444) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 963883583041880142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410953375891) (lf 8265105209906579554348) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 14497079384) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907356971112272592904) (lf 3375485) (lf 97867943788586) (lf 82209907356971112272592904)) (node (lf 12685041829) (lf 774698303698042896) (lf 12685041829) (lf 12685041829)) (node (lf 51133398212635) (lf 117653516222528) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543863466164312) (lf 1004421478253002834) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1777825) (lf 927831143905607708) (lf 134154512400466) (lf 1777825)) (node (lf 16980091037) (lf 837755296490520604) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 105012756471820) (lf 827459) (lf 827459)) (node (lf 2056439) (lf 882780299124572168) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 1008913530592428078) (lf 8707908145663846449220) (lf 1826971)) (node (lf 50033081278475) (lf 1080958476085461032) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642341) (lf 972858889748545556) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 7231889370199221420052) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 801722102901522452) (lf 1138823)) (node (lf 319523) (lf 131952334995510) (lf 945866977925791818) (lf 319523)) (node (lf 15906414733) (lf 131948912050216) (lf 15906414733) (lf 15906414733)) (node (lf 15906726091) (lf 1004421475165995044) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3277149) (lf 846766895268331556) (lf 13624270987)) (node (lf 59926403915789) (lf 131948912214051) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610181) (lf 927837186387722286) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 1004410481660166204) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 117660831105059) (lf 9003001993354556440618) (lf 10403094675)) (node (lf 65424633159703) (lf 783705504295010320) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 1008919572671791182) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 7231754255613330292744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537319477269) (lf 13086752808) (lf 7305793462074738245692) (lf 33537319477269)) (node (lf 1614019) (lf 783712102706954268) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 909801897895477256) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 8560280116893024223240) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 7969885233938512265236) (lf 2483134469)) (node (lf 30239724216359) (lf 1008913531397734458) (lf 8117540285406610391122) (lf 30239724216359)) (node (lf 131405532717255) (lf 1080987063388209192) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788191944845590572) (lf 1004410480452206634) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246859) (lf 3178861) (lf 97867675353126) (lf 10537246859)) (node (lf 8707709974640019669132) (lf 1080983768276009050) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441748167) (lf 138546787123254) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 1099000917779185732) (lf 2007157) (lf 2007157))) (node (node (lf 1243039678521843716) (lf 878304191582781456) (lf 129754989428796) (lf 1243039678521843716)) (node (lf 138001260109995) (lf 981863889644290064) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 981902372551442516) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719069) (lf 7969732104954111623176) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386137229) (lf 107213927120940) (lf 891820483728162884) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 7896134290838605381660) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241445) (lf 882810539720867852) (lf 15638241445) (lf 15638241445)) (node (lf 3260685) (lf 765688907835981836) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 9002956945263654748180) (lf 2617319431)) (node (lf 57727112224777) (lf 123156241842240) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 9297996777246626889772) (lf 7583965201) (lf 7583965201)) (node (lf 7584210991) (lf 13154902084) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3309941) (lf 7453367402570055188518) (lf 9731956871)) (node (lf 63225878470707) (lf 1135039060579942512) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769431) (lf 8265105217603160948794) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 1004421477716131914) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659209) (lf 1134996725959720976) (lf 13556645962) (lf 10134659209)) (node (lf 68723839311901) (lf 8043744265628499492880) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095471648) (lf 9298140915524447191126) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007735) (lf 7231925392399170682888) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 837765199141748782) (lf 1062957271447371844) (lf 188431)) (node (lf 7047159877) (lf 9298167905236374257692) (lf 7047159877) (lf 7047159877)) (node (lf 15638257863) (lf 12819005460) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 8560262104693537964044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751537157) (lf 3227987) (lf 7231889378995314442276) (lf 2751537157)) (node (lf 102816082649227) (lf 1008919579315667022) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089988771729391762) (lf 8855446056262632734764) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974385) (lf 14967079004) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512712200) (lf 3506557) (lf 11409162282) (lf 10035389081661512712200)) (node (lf 16443138213) (lf 79170474672144) (lf 16443138213) (lf 16443138213)) (node (lf 104576584825608357357895706) (lf 8053751872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 1099000918718709842) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 963859940924637212) (lf 134154915053656) (lf 3959660571)) (node (lf 532543) (lf 1008892084880736284) (lf 532543) (lf 532543)) (node (lf 876611) (lf 115461539487826) (lf 876611) (lf 876611)) (node (lf 2023663) (lf 8560172030501967134728) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 1135002774548742190) (lf 7748542346939895201862) (lf 1826959)) (node (lf 12175328519691862294538) (lf 1008901980485435432) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584161833) (lf 1062972117538930708) (lf 7584161833) (lf 7584161833)) (node (lf 3375401) (lf 8560054943508725055508) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 111060607123476) (lf 155653)) (node (lf 4362346513) (lf 13086752822) (lf 1044943972181082182) (lf 4362346513)) (node (lf 15772377291) (lf 8053506088) (lf 15772377291) (lf 15772377291)) (node (lf 131957033582820) (lf 14966620196) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 79174032212100) (lf 3408215) (lf 107763145932836) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 1135020366734786638) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327403610195) (lf 1135001672419835948) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242064) (lf 15839518828) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 79724123619464) (lf 3441023) (lf 129753781469226) (lf 79724123619464)) (node (lf 1351829) (lf 79172890591248) (lf 1351829) (lf 1351829)) (node (lf 9224371956933029675210) (lf 117655797940288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 1062972122102333528) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 134155988795496) (lf 10537361555)) (node (lf 1564847) (lf 6862963500321660567580) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 666607518017028104) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 7969885227341442498568) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335435) (lf 3277107) (lf 7305793440084505690132) (lf 1335435)) (node (lf 1400995) (lf 102265520652346) (lf 9003002010946742485066) (lf 1400995)) (node (lf 129757137682572) (lf 1080977167783411752) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846250155) (lf 1062972118612672548) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559947) (lf 3440993) (lf 8707745998485074772004) (lf 15944059559947)) (node (lf 130303739125925) (lf 138551552344148) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327672045589) (lf 1080959575597416494) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 1004411581708681284) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 138551552344099) (lf 118759201898546) (lf 14161240211)) (node (lf 33539064487979) (lf 927820693310455824) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861204) (lf 8265105228598277226574) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 6567707497755597504520) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85835946946058649289785356) (lf 8053612584) (lf 9002893916859104002108) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 837755296893321244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 972852292678778888) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 7969903248337021779988) (lf 9463472261)) (node (lf 56628540203047) (lf 1135009371618508858) (lf 9003056058540317540434) (lf 56628540203047)) (node (lf 1071978770998050958) (lf 138546787581992) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175177957) (lf 990896932791222314) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246853) (lf 3285391) (lf 115459861659686) (lf 10537246853)) (node (lf 11142112669538808283150) (lf 1135026963804553306) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211661586583) (lf 1008926169741606966) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306045013) (lf 1004418178912763974) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1286293) (lf 927848735286345744) (lf 120959433146436) (lf 1286293)) (node (lf 9224227824150619963546) (lf 927820693713305616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 1080983764853276756) (lf 778327) (lf 778327)) (node (lf 139104664395965) (lf 97865662087176) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939724) (lf 1008913530458210348) (lf 8707755023276515573828) (lf 8117414157133615939724)) (node (lf 7047012421) (lf 963856087936303132) (lf 7047012421) (lf 7047012421)) (node (lf 16443547813) (lf 909804096918732812) (lf 16443547813) (lf 16443547813)) (node (lf 3440913) (lf 118756651761676) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 8707854076080038838292) (lf 11208302727)) (node (lf 32438747504683) (lf 10939727936) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026200147) (lf 1135001672419377196) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449731119) (lf 13557555274) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3424633) (lf 7969885243834116915238) (lf 11745222791)) (node (lf 16308986035) (lf 702640710331105296) (lf 16308986035) (lf 16308986035)) (node (lf 8120967257) (lf 9298239979323086733370) (lf 8120967257) (lf 8120967257)) (node (lf 7986667575) (lf 122610042732624) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805747849) (lf 878297595318222876) (lf 14764703824) (lf 10805747849)) (node (lf 12685107357) (lf 9298140877041540218896) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564942040) (lf 1008926171352268890) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 909407) (lf 7305757404690416893960) (lf 909407) (lf 909407))) (node (node (lf 1319063) (lf 95663149137955) (lf 8707809066472044118084) (lf 1319063)) (node (lf 7047094281) (lf 837764092583575592) (lf 7047094281) (lf 7047094281)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 8560027921910960783380) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 120956211920916) (lf 286739)) (node (lf 10805813393) (lf 13086916662) (lf 8560235114981610897478) (lf 10805813393)) (node (lf 15906463941) (lf 102262634922024) (lf 15906463941) (lf 15906463941)) (node (lf 1925227) (lf 891802892548751396) (lf 1925227) (lf 1925227))) (node (node (lf 2885902347) (lf 3539287) (lf 115459727441956) (lf 2885902347)) (node (lf 24741897609229) (lf 117660831105108) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995624981) (lf 837765193840148526) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419347177) (lf 882803389875388466) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 89620667195420) (lf 8117414162626811232298) (lf 1204243)) (node (lf 16443220133) (lf 7600833256674315042832) (lf 16443220133) (lf 16443220133)) (node (lf 9224371956382669815962) (lf 123153356161088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1062977068226936936) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 1134996726765027356) (lf 8560136024794692288562) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 7895981168451274506268) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 1004393985495842824) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 990866690986868744) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7969876226739257507860) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 102265520816186) (lf 990910671452045392) (lf 55528357437477)) (node (lf 44535523139655) (lf 138546787287080) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930661) (lf 1004418176765280294) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 24740957921293) (lf 3539297) (lf 1062939679261327396) (lf 24740957921293)) (node (lf 130304812884133) (lf 1080981571400237142) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426781003847) (lf 1008901982096457774) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662515) (lf 1004418178778546244) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 89619861667856) (lf 107764756545596) (lf 46731190509587)) (node (lf 94905178124558541550600218) (lf 837748699823554576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 981897976518230094) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 666607517010395144) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663780156267462668) (lf 94568939175980) (lf 9002902924058358759484) (lf 85837127663780156267462668)) (node (lf 5839118407) (lf 9297996768450533867548) (lf 5839118407) (lf 5839118407)) (node (lf 7315693605) (lf 1062924286098661384) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 6936714439023520940044) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 945837291111841812) (lf 10000375941)) (node (lf 95668720124038) (lf 10939433024) (lf 9003056061838852423768) (lf 95668720124038)) (node (lf 7583965263) (lf 1008900880973873196) (lf 7583965263) (lf 7583965263)) (node (lf 16175177901) (lf 1062954526829281322) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 3457393) (lf 129753513033766) (lf 1171471)) (node (lf 855780147877691534) (lf 123156242038880) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061472918) (lf 1080966172667019322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724918087124272316500) (lf 1044943972181205062) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838659591) (lf 963877532305375248) (lf 13288210502) (lf 5838659591)) (node (lf 35738222026781) (lf 9298086833846011674640) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 123153356161108) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 111059801817096) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270359) (lf 107213927415852) (lf 8117477227315245695044) (lf 270359)) (node (lf 5436399625) (lf 85769960718364) (lf 5436399625) (lf 5436399625)) (node (lf 7047274567) (lf 972854491702034444) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 134149814779916) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 91270471270436) (lf 11208417415)) (node (lf 32438747488267) (lf 113260637093966) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020455122562727954) (lf 1080958476085788716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194287) (lf 1826896) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 3539321) (lf 9002956955159259398182) (lf 1187857)) (node (lf 1466533) (lf 8264843985735028801552) (lf 1466533) (lf 1466533)) (node (lf 51133398278219) (lf 1008919572671742016) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 134148203872319) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1777813) (lf 878304192388087836) (lf 120960372670546) (lf 1777813)) (node (lf 139100906021021) (lf 9298239956233342550032) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564909216) (lf 1080987063925211232) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105583) (lf 9002857859474782650376) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 981880387217866798) (lf 8560280149878373056580) (lf 1269911)) (node (lf 12101532535098593280008) (lf 963864884028997672) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 8121032807) (lf 122605479264276) (lf 8121032807) (lf 8121032807)) (node (lf 3227941) (lf 7748380189865518874644) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 7231925398996240449556) (lf 1204357)) (node (lf 15100813457) (lf 119859854393398) (lf 8560280150977884684358) (lf 15100813457)) (node (lf 15906463885) (lf 117653516058664) (lf 15906463885) (lf 15906463885)) (node (lf 7449960491) (lf 945846088077295652) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3490139) (lf 129753378816036) (lf 11476770955)) (node (lf 59926403964941) (lf 123156241842260) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076869) (lf 1008901980485582894) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753663541484) (lf 972875382422962226) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3422740499) (lf 13086752803) (lf 8707746001783609655338) (lf 3422740499)) (node (lf 30239992635415) (lf 774698308798349328) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 138546787582016) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 5460866824533992112136) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 10939187240) (lf 8560262125584258891826) (lf 14698373275)) (node (lf 581699) (lf 774704905868115996) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 882780300131205128) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 8560235080896750436360) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 7453376399873705295892) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 981886984287633466) (lf 1044956066809086032) (lf 10773348923200854310916)) (node (lf 100948774286038799349235726) (lf 1008926169741606952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 12819185706) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652997286160605188) (lf 3309923) (lf 6936741474914936373286) (lf 9887652997286160605188)) (node (lf 1062952877763674276) (lf 1008926174237950042) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103366625961301253300994070) (lf 113254932676662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315699) (lf 1044942872669577284) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243039678521843730) (lf 89619861782544) (lf 118759872987196) (lf 1243039678521843730)) (node (lf 138001394393259) (lf 927820693310537744) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980386013) (lf 9298167932724164952142) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245805) (lf 9002677715489687502856) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230797) (lf 107213926957100) (lf 9002983988851651575868) (lf 121506572230797)) (node (lf 118211393151111) (lf 85769960554524) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906709733) (lf 860280996711710732) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 93467883945996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 1098959680724140052) (lf 13221666949)) (node (lf 22542605918217) (lf 119857706909760) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 837764094328520748) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 12819333180) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3178869) (lf 7453331373773036159014) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 131952335061104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401685) (lf 1008908577555513402) (lf 5973401685) (lf 5973401685)) (node (lf 16980549861) (lf 122609103142986) (lf 16980549861) (lf 16980549861))) (node (node (lf 1761431) (lf 1008913528579162128) (lf 127556637229126) (lf 1761431)) (node (lf 68723570860061) (lf 1080943082922999824) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537232) (lf 8265123247394833252438) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056887) (lf 127552476479496) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 1135014320024813612) (lf 972885277557784644) (lf 221207)) (node (lf 5973352517) (lf 8265123215508996046876) (lf 5973352517) (lf 5973352517)) (node (lf 6912794663) (lf 1044912086343999500) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 8707745985290935238668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3539279) (lf 8707610890496253411364) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 981897979403911246) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092909203) (lf 8855401020266358947884) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911023) (lf 14496292952) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389073414974177288) (lf 3391869) (lf 103365502009386) (lf 10035389073414974177288)) (node (lf 12685041813) (lf 79168461406224) (lf 12685041813) (lf 12685041813)) (node (lf 67626072694859) (lf 119852807913536) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259417176) (lf 990907373118521426) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1777801) (lf 927848736091652124) (lf 120960775323736) (lf 1777801)) (node (lf 139100905906333) (lf 85766202261532) (lf 139100905906333) (lf 139100905906333)) (node (lf 876647) (lf 105013293342740) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 7748515291257270468616) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 1080959579020197934) (lf 9003056050843736145988) (lf 1237135)) (node (lf 12175328519692063694914) (lf 94566053412904) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121032805) (lf 1004421474092253204) (lf 8121032805) (lf 8121032805)) (node (lf 3162407) (lf 7453250299084138692628) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 7748434233061047418900) (lf 1204359)) (node (lf 352291) (lf 131954482479158) (lf 990902974870585418) (lf 352291)) (node (lf 15906611341) (lf 8053588008) (lf 15906611341) (lf 15906611341)) (node (lf 15906726059) (lf 990882084351082532) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3293533) (lf 8117414159328276348964) (lf 11476885643)) (node (lf 59927477723149) (lf 131952334995540) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933972254741) (lf 8265069182209072152622) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 972880879981101116) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 117658683621443) (lf 103366038880306) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 783705505637187600) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 68725987057749) (lf 1080977167783460942) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 7305541231908302716936) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 119857706909736) (lf 882808886426894396) (lf 33537050976269)) (node (lf 1630403) (lf 85766202376220) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1004413776705437704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 9003056017858387312648) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 8707754996888236507156) (lf 4630618117)) (node (lf 56628003282983) (lf 1080966176089964602) (lf 8560262143176444936274) (lf 56628003282983)) (node (lf 113813078204559) (lf 123153356161064) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314358828) (lf 909832139498405930) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731940485) (lf 3244397) (lf 103365233573926) (lf 9731940485)) (node (lf 1062952877763625100) (lf 1080983764853276739) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311441748119) (lf 1008919572671742006) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867123) (lf 909835982755938374) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312403) (lf 89619861864464) (lf 108864805060676) (lf 10537312403)) (node (lf 138001260109979) (lf 1008885487811166224) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 1008923970718318676) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719037) (lf 91268592222216) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730829) (lf 963864889196724268) (lf 7748524331441874059332) (lf 121508719730829)) (node (lf 1035945575395639430) (lf 8043708243428550230044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 882782499154460684) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 97865930522636) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 8560262109091584475156) (lf 4764803079)) (node (lf 1333122667058085924) (lf 123151745310784) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 62128917192721) (lf 94563637657644) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449960527) (lf 13154115652) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745239183) (lf 3342709) (lf 7748515307749944885286) (lf 11745239183)) (node (lf 11289668611578869858322) (lf 138549404860536) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120901719) (lf 8265123232001670463546) (lf 8120901719) (lf 8120901719)) (node (lf 8121147479) (lf 990902975072010314) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237141) (lf 1135014318145765392) (lf 115462277578826) (lf 1237141)) (node (lf 68723570745373) (lf 8265105194513416765456) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471083827036192) (lf 8855446079352376918102) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007727) (lf 801715505831755784) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 95668450885678) (lf 1098986069003206724) (lf 778263)) (node (lf 5973254153) (lf 1080949680529866780) (lf 5973254153) (lf 5973254153)) (node (lf 15638257831) (lf 14966489108) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 90169885884436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2751602697) (lf 3277139) (lf 765702101975515172) (lf 2751602697)) (node (lf 129205167055019) (lf 1080977171206242382) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970752647314) (lf 1008900882584829996) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129722695761) (lf 15570821224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 3539325) (lf 115460130095146) (lf 79724190736521)) (node (lf 16443138197) (lf 963849490866176016) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825607806998102042) (lf 138546787287104) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615675) (lf 990910671653404760) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 963877533110681628) (lf 127558113624156) (lf 6107144219)) (node (lf 516155) (lf 1080949679992406044) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 118760074371160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 8707745983091911983112) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 1135014320159031342) (lf 9002920943954426413126) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 4295409704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032745) (lf 1099000914557960212) (lf 8121032745) (lf 8121032745)) (node (lf 3424553) (lf 97866467393556) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 9932767252) (lf 286725)) (node (lf 6509830161) (lf 113260637044790) (lf 1062958370958999622) (lf 6509830161)) (node (lf 129207314800843) (lf 102258876825640) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638249700) (lf 846766896274964516) (lf 15638249700) (lf 15638249700))) (node (node (lf 1138699) (lf 3424599) (lf 108862657576996) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1135020368882270286) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369429) (lf 95661807026222) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132323209296) (lf 16376127604) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 87970662170764) (lf 3473791) (lf 134151828045866) (lf 87970662170764)) (node (lf 2007205) (lf 1134986279256391696) (lf 2007205) (lf 2007205)) (node (lf 8191345281055680184474) (lf 1008926169741606976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 1099000919121363032) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 1080953531236483100) (lf 134156257230956) (lf 10537361547)) (node (lf 1441187619047702560) (lf 774704902110019612) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876131) (lf 1004384089891045384) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 8560181037701221892104) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3309875) (lf 7453367392674450538516) (lf 1597579)) (node (lf 1466531) (lf 107214866481210) (lf 990907372917112912) (lf 1466531)) (node (lf 1062970471896088716) (lf 123151745450024) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15772246187) (lf 12819152934) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740152582155) (lf 3473761) (lf 9002893903664964468772) (lf 24740152582155)) (node (lf 103915460059277) (lf 981902379597906006) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135043605) (lf 95665565368366) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 909834883244310596) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 138549404860483) (lf 120958225186866) (lf 14161436819)) (node (lf 32439015923739) (lf 1008885487811084304) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839366271999406669852) (lf 963883578008715342) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 7231790284410349322248) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127537679366701088780) (lf 13087211560) (lf 891816085681651772) (lf 85837127537679366701088780)) (node (lf 15369543813) (lf 8264979100320919928860) (lf 15369543813) (lf 15369543813)) (node (lf 7047258149) (lf 1004421473286946824) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 666609716033650700) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 8117477200926966628372) (lf 10000343173)) (node (lf 56628540137479) (lf 1135014320964337722) (lf 8560280160873489334360) (lf 56628540137479)) (node (lf 1071978770998018190) (lf 783720898799976492) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057823917) (lf 990885382885965866) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988677) (lf 3375473) (lf 118758396592166) (lf 11610988677)) (node (lf 11142328850567594852366) (lf 1135026965952036954) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 123153356161078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434676557187077582389332) (lf 972886377539240006) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220741) (lf 89619862028304) (lf 127556503011396) (lf 1220741)) (node (lf 9224227823600260169882) (lf 8265069165716397735952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 119854821228628) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 103363220307976) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 1080958479508570156) (lf 9002902928456405270596) (lf 8117414155484147122316)) (node (lf 4765294601) (lf 981870486714220572) (lf 4765294601) (lf 4765294601)) (node (lf 15369543845) (lf 122604942393356) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 120955675049996) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 9003001981259928535060) (lf 13355786375)) (node (lf 58827026571307) (lf 13087211584) (lf 58827026571307) (lf 58827026571307)) (node (lf 63228026216531) (lf 8265069181109560524844) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194347) (lf 14966931530) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3449251) (lf 7748542329347709157414) (lf 13892706439)) (node (lf 16308920467) (lf 6862891436130552741904) (lf 16308920467) (lf 16308920467)) (node (lf 15101272279) (lf 1135009369001230394) (lf 15101272279) (lf 15101272279)) (node (lf 16577880279) (lf 120952453726271) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319061) (lf 89620667088924) (lf 15570108496) (lf 1319061)) (node (lf 16980091067) (lf 8855446040869469945872) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764448) (lf 9298167939321234718810) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 115457138689183988937637950) (lf 846751502105542664) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 95668451049518) (lf 9002956971651933814852) (lf 1319055)) (node (lf 7047159817) (lf 94562295316520) (lf 7047159817) (lf 7047159817)) (node (lf 15503777959) (lf 1004411578487455764) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 91269397528596) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 127553281785876) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 117658683621430) (lf 9002956972751445442630) (lf 15100813469)) (node (lf 13624713357) (lf 1135009369000722472) (lf 13624713357) (lf 13624713357)) (node (lf 7315742795) (lf 1004411579561197604) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3359067) (lf 118758262374436) (lf 5033517067)) (node (lf 59926403964965) (lf 119857706909780) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135158341) (lf 8264979110216524578862) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 1004410480989077554) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1543675923) (lf 10939293736) (lf 8707709972986590625834) (lf 1543675923)) (node (lf 16443220117) (lf 774698306382430224) (lf 16443220117) (lf 16443220117)) (node (lf 1810525) (lf 1135030259721961536) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1062977062656868447) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 882803388868755506) (lf 14698111123)) (node (lf 1441222253865320480) (lf 8043555121041219354652) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892515) (lf 12818907144) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 1044909887320621064) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3424567) (lf 8560172037099036901396) (lf 1089541)) (node (lf 10773348923201055662114) (lf 107214866645050) (lf 1044953867785797712) (lf 10773348923201055662114)) (node (lf 61028331806795) (lf 1008923970718318632) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930605) (lf 1004421475300212774) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652990688889487364) (lf 3162467) (lf 8560262117887677497380) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 117660831383638) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426781003799) (lf 102258876825654) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880275) (lf 972885278027612228) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509573) (lf 774708755769425936) (lf 108864268189756) (lf 46731190509573)) (node (lf 94905178124557991190806554) (lf 8264979093723850162192) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 9298140911126400680014) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 7748299118475156291592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 107213926875180) (lf 8707773033276978577468) (lf 85837127663781805736230924)) (node (lf 5302181895) (lf 85767544635420) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 1062972116733624328) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 7231862344203410636812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 990873288056635412) (lf 11074117765)) (node (lf 126455515504802) (lf 13086916672) (lf 9003056064037875679324) (lf 126455515504802)) (node (lf 5436465169) (lf 1080958476085542956) (lf 5436465169) (lf 5436465169)) (node (lf 16980484325) (lf 1062972119015325738) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973579) (lf 3482023) (lf 134151559610406) (lf 1140973579)) (node (lf 1071961176664260774) (lf 123158389522528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 102262634971194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798484) (lf 1062958370959122502) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838921751) (lf 981874338628845584) (lf 115462009143366) (lf 5838921751)) (node (lf 68723839311931) (lf 963849490866536464) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 1135030259721961556) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 9127460872) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270351) (lf 1135001672419213347) (lf 8560199085085080240196) (lf 270351)) (node (lf 7047159879) (lf 1134992876326518812) (lf 7047159879) (lf 7047159879)) (node (lf 7047274535) (lf 990896930777956364) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 846753701128798220) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3440975) (lf 6936723459416915230756) (lf 13355901063)) (node (lf 58827831894059) (lf 113262784577614) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222074355730) (lf 94566053740588) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943823) (lf 14094426194) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 3187075) (lf 8560262118987189125158) (lf 44531361882121)) (node (lf 1466517) (lf 8855139796094808195088) (lf 1466517) (lf 1466517)) (node (lf 67626206978131) (lf 1080977167783411776) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710259515496) (lf 134155384815696) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1319049) (lf 89620667170844) (lf 127557442535506) (lf 1319049)) (node (lf 12684992669) (lf 1134986279257047056) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 9298240000213807661152) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 7305793433487435923464) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 981891932828155950) (lf 8707854102468317904964) (lf 1269903)) (node (lf 1663051) (lf 981879282806915112) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 945837291984273428) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260709) (lf 9002758786880050085908) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 7305712375291212873748) (lf 1335429)) (node (lf 1335331) (lf 123156241842230) (lf 9003002008747719229510) (lf 1335331)) (node (lf 15906611397) (lf 119852807749672) (lf 15906611397) (lf 15906611397)) (node (lf 7181262891) (lf 1004418176631062564) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3539291) (lf 134151425392676) (lf 13624254603)) (node (lf 33538124849165) (lf 123151745450051) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672078421) (lf 95665565204526) (lf 64327672078421) (lf 64327672078421)) (node (lf 140753663541480) (lf 1044932977064927282) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570256915) (lf 10939293760) (lf 1062942977796210730) (lf 5570256915)) (node (lf 65424633258023) (lf 9297933711458680799248) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 963883575726997582) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 6051162634893771505672) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 102265520603176) (lf 9003001997752602951730) (lf 8043618171440365453450)) (node (lf 614467) (lf 9297933718055750565916) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 891787499385962504) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 9002956938666584981512) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 891794095449096212) (lf 4630585349)) (node (lf 1026915284114751620) (lf 981891933633462330) (lf 1062977062656868432) (lf 1026915284114751620)) (node (lf 100949364644900102929465358) (lf 1080983764853276712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144620) (lf 14966669354) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720907) (lf 3342691) (lf 7453250308979743342630) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 1008926176385433690) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 123151745286198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243039678052057092) (lf 107212047826960) (lf 120958896275516) (lf 1243039678052057092)) (node (lf 138001394393243) (lf 79170474868752) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101304989) (lf 9298239990318203011150) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245789) (lf 90169080578056) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88521223348365) (lf 927836092177694764) (lf 9003002003250161090620) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 1134992876326354972) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443580645) (lf 12818939916) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 6936741460621285212172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 7969939277134040809492) (lf 13221798021)) (node (lf 57727112241189) (lf 119859854393408) (lf 57727112241189) (lf 57727112241189)) (node (lf 7584096337) (lf 8855274919476792344620) (lf 7584096337) (lf 7584096337)) (node (lf 7584211047) (lf 12617244732) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3228021) (lf 8117414160427787976742) (lf 5301985295)) (node (lf 1466419) (lf 131954482544752) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 1080966172667183162) (lf 66526426882133) (lf 66526426882133)) (node (lf 138554908754148) (lf 945866978798223434) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429642899) (lf 1080953530431176720) (lf 129755660517446) (lf 14429642899)) (node (lf 35738221912093) (lf 79172890951696) (lf 35738221912093) (lf 35738221912093)) (node (lf 106389051217826615441096736) (lf 8855419057754612645974) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056879) (lf 129751499767816) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 95668450803758) (lf 990899676335702084) (lf 221199)) (node (lf 7047094341) (lf 9298140883638609985564) (lf 7047094341) (lf 7047094341)) (node (lf 16040927463) (lf 1062954524816015372) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 1044912086343876620) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1140924423) (lf 3260753) (lf 93469494558756) (lf 1140924423)) (node (lf 102816082665643) (lf 981897981551394894) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970954113218) (lf 963864886311043116) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040714415) (lf 14967046232) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728588) (lf 3416479) (lf 107763548586026) (lf 10035389081661512728588)) (node (lf 16443220147) (lf 79169132494864) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357961290) (lf 123151745450048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070710125199448) (lf 1044950569250971730) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 972865490509791368) (lf 89620667334684) (lf 127557845188696) (lf 972865490509791368)) (node (lf 1135011022429847708) (lf 85767544438812) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 843843) (lf 107764958093380) (lf 843843) (lf 843843)) (node (lf 2056415) (lf 7969876220142187741192) (lf 2056415) (lf 2056415))) (node (node (lf 1564823) (lf 95668451344430) (lf 9003074065242245660740) (lf 1564823)) (node (lf 12175256455500754599946) (lf 1135001672419213352) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121098345) (lf 990873288258060308) (lf 8121098345) (lf 8121098345)) (node (lf 3227943) (lf 765693305882492948) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 7969795161945964691476) (lf 1335431)) (node (lf 417827) (lf 13087211574) (lf 1044946171204337738) (lf 417827)) (node (lf 129757137682628) (lf 138546787123240) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040943819) (lf 1004423674189283364) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3318163) (lf 882795692287361060) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 131948912214083) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327403610133) (lf 963865983540953134) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 990895278490615868) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 119859854393379) (lf 107764085456946) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 783705508053106704) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555767837) (lf 113257751412814) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732019293) (lf 630578719991365640) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129237020685) (lf 123156241842216) (lf 8117450201319434911804) (lf 51129237020685)) (node (lf 1663171) (lf 927827290380222492) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 122604673957896) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 6051198665889813790732) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3178813) (lf 9002902902068126203924) (lf 2483200005)) (node (lf 30239321546759) (lf 1080971125435793466) (lf 9002984000946279481426) (lf 30239321546759)) (node (lf 131405532684431) (lf 1135030259721961512) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091627) (lf 105014769614890) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95118293082253) (lf 3260781) (lf 107763280150566) (lf 95118293082253)) (node (lf 1433647) (lf 1080983770423492698) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 123151745450038) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329415253) (lf 1004413780866187334) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220755) (lf 79169334018064) (lf 13153992772) (lf 1220755)) (node (lf 7010609527555859234970) (lf 1080943082922835984) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 1080981565829988436) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 7231871349203642138632) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6936696433977169445004) (lf 981879287706239020) (lf 7969885260326791331908) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 8265069172313467502620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 1004410478438940684) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 103363488743436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 8707836061681529323540) (lf 4765048839)) (node (lf 1333122667058085896) (lf 123158389325888) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12396716473473078771728) (lf 1008900880973955116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449960495) (lf 14966882372) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892722831) (lf 3252619) (lf 8560172046994641551398) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 138551552344184) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288981) (lf 8855419042361449857082) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 1044946171204460618) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237129) (lf 89620666974236) (lf 127556905664586) (lf 1237129)) (node (lf 11658900736126696767532) (lf 9298122862643030704144) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 141302345474265) (lf 1008923972329013334) (lf 141302345474265) (lf 141302345474265)) (node (lf 1007711) (lf 8560090965708674318344) (lf 1007711) (lf 1007711))) (node (node (lf 778255) (lf 107214061174830) (lf 7969939303522319876164) (lf 778255)) (node (lf 7046995977) (lf 9298239962830412316700) (lf 7046995977) (lf 7046995977)) (node (lf 16040911047) (lf 846758100181942292) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 7231862348601457147924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061023700435124228) (lf 3293523) (lf 8117333094534983532580) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 1080977173353726030) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 9298167914032467279916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991999184976) (lf 15571083368) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 88520417976457) (lf 3359103) (lf 118758665027626) (lf 88520417976457)) (node (lf 1548453) (lf 981863889644093456) (lf 1548453) (lf 1548453)) (node (lf 121510733439179) (lf 981902372551442496) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 1044953867785855064) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959644179) (lf 981874339434151964) (lf 129757136912476) (lf 3959644179)) (node (lf 516151) (lf 85769960357916) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 120959097626716) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 9002893888271801679880) (lf 1958111) (lf 1958111))) (node (node (lf 2214830097) (lf 102265520603190) (lf 945864778902536262) (lf 2214830097)) (node (lf 14698537163) (lf 117653515976744) (lf 14698537163) (lf 14698537163)) (node (lf 108807751488355205487820840) (lf 1004393987374891044) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457321) (lf 103364025614356) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90119) (lf 3260715) (lf 115458653700116) (lf 90119)) (node (lf 6510092321) (lf 113262784528438) (lf 1098987168514834502) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 1008908577555300392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16108036326) (lf 882795693293994020) (lf 16108036326) (lf 16108036326))) (node (node (lf 2885787659) (lf 3473751) (lf 111061680865316) (lf 2885787659)) (node (lf 1417261) (lf 117653516222499) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 95663149203502) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132188991568) (lf 16375513183) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 87970662170760) (lf 3506559) (lf 7231970447087142141994) (lf 87970662170760)) (node (lf 2007189) (lf 774698304369164304) (lf 2007189) (lf 2007189)) (node (lf 9224371956933029675162) (lf 1080983764853276736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1044956066809110620) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 1080971123422527516) (lf 7748479285549995622450) (lf 12550643867)) (node (lf 1441222253865320508) (lf 7600833263271384809500) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1925351) (lf 738665112055087112) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 9002902895471056437256) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335443) (lf 3326259) (lf 882786896194338836) (lf 1335443)) (node (lf 1351717) (lf 927843788759089210) (lf 1044950569250865232) (lf 1351717)) (node (lf 129757137633420) (lf 131948912214056) (lf 129757137633420) (lf 129757137633420)) (node (lf 1941613) (lf 1004400584578973734) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559941) (lf 3490145) (lf 972867685371740196) (lf 15944059559941)) (node (lf 130304812884139) (lf 1008923977362178134) (lf 130304812884139) (lf 130304812884139)) (node (lf 102762089264516544363790356) (lf 1135002771931168814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 122608700489796) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 734172510832263184) (lf 127555295051826) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 79172890705936) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305051) (lf 9298122896727891165262) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 7305577260705321746440) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280084) (lf 138549404860456) (lf 8117459208518689669180) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 8855274910680699322396) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852630117) (lf 990866691188293640) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 6272631652368769122316) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 8560199058696801173524) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 113260637044800) (lf 9003002018643323879512) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 94562295398444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 1044940128319766570) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611119757) (lf 3408241) (lf 120957419880486) (lf 11611119757)) (node (lf 11142328850567594819598) (lf 1080987066810892384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 1135030259721961526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936103172250681444) (lf 1004421477447696454) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 107212048072720) (lf 129755526299716) (lf 1237015)) (node (lf 1548349) (lf 8855364976076177129488) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1135026961187029076) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 107761266884616) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615890572) (lf 1080971124496269356) (lf 909834882237677636) (lf 8117414157133615890572)) (node (lf 5973352519) (lf 1008892084881096732) (lf 5973352519) (lf 5973352519)) (node (lf 9003074085041038983332) (lf 945860934504169484) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490065) (lf 127552744914956) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 8707908119275567382548) (lf 11208351879)) (node (lf 32438613270539) (lf 138549404860480) (lf 32438613270539) (lf 32438613270539)) (node (lf 102158438020456222141603906) (lf 8855364991469339918380) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 1564752) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3473785) (lf 8707773021182350671910) (lf 13892968591)) (node (lf 1089973376418857106) (lf 702640711002193936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15034163414) (lf 113255335444544) (lf 15034163414) (lf 15034163414)) (node (lf 16577781975) (lf 127556167467088) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220745) (lf 107212853133340) (lf 15838576720) (lf 1220745)) (node (lf 103916399599773) (lf 1008885489422041104) (lf 103916399599773) (lf 103916399599773)) (node (lf 9445746397716005191840) (lf 1080983765390327898) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105595) (lf 8117414143935113560072) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 107214061338670) (lf 8117540277710028996676) (lf 1564833)) (node (lf 12101532535098593296452) (lf 927836086473162792) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1908841) (lf 909808494965243924) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 6567788569145960087572) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 129752305074196) (lf 1106053)) (node (lf 1319057) (lf 117660831105078) (lf 8560262136579375169606) (lf 1319057)) (node (lf 15906611403) (lf 113254932676648) (lf 15906611403) (lf 15906611403)) (node (lf 7315742763) (lf 909817291058266148) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3391835) (lf 120957285662756) (lf 9597722763)) (node (lf 33538124898317) (lf 119859854393428) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734814781461) (lf 837765196256067630) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 1004411580500721714) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422724115) (lf 95668450910254) (lf 882798990822244394) (lf 3422724115)) (node (lf 16443023509) (lf 8264916043329066860560) (lf 16443023509) (lf 16443023509)) (node (lf 53332555817045) (lf 131949449314368) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 1099005860212703295) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 94568939094056) (lf 8560172053591711318066) (lf 12550627467)) (node (lf 1597507) (lf 8264916049926136627228) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 14966390792) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 1062924286098538504) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3506487) (lf 8707745989688981749780) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 963872585778118714) (lf 1062968266563715152) (lf 88255274378863047984037892)) (node (lf 61028197556295) (lf 1080981565829988392) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792429613) (lf 1044926379995160614) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9887652997286160605194) (lf 3228003) (lf 8707854084876131860516) (lf 9887652997286160605194)) (node (lf 130304812884109) (lf 1135024764781297750) (lf 130304812884109) (lf 130304812884109)) (node (lf 65426780905495) (lf 102260219002934) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 1004421477313478724) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243008891726479364) (lf 783715955024183312) (lf 12617121852) (lf 1243008891726479364)) (node (lf 103916399648939) (lf 837748703581650960) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 8855446074954330406990) (lf 14832853149) (lf 14832853149)) (node (lf 114852565098911132447113276) (lf 8559955857719852957704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86322065875085) (lf 837764099630121004) (lf 1044938474622943292) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 1008892084880932892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 860268902083624972) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 738667310071709708) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1044916484390387732) (lf 13221601413)) (node (lf 1035923583015338118) (lf 117658683621440) (lf 9003074085033454960744) (lf 1035923583015338118)) (node (lf 62128917192783) (lf 94566053494828) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484269) (lf 12819251250) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973575) (lf 3506545) (lf 7453286337776762372134) (lf 1140973575)) (node (lf 1071961176664260750) (lf 1135030262339436640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 1135009369000771642) (lf 1777753) (lf 1777753)) (node (lf 13724936103172250566740) (lf 1062972120894373958) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237139) (lf 981891930814890000) (lf 118760544075846) (lf 1237139)) (node (lf 33539064438813) (lf 981863889644453904) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 131949449314388) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 118756383326216) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 516129) (lf 1135001675037114412) (lf 9002920942854914785348) (lf 516129)) (node (lf 5973270537) (lf 8043744272225569259548) (lf 5973270537) (lf 5973270537)) (node (lf 7986798663) (lf 990868890211549196) (lf 7986798663) (lf 7986798663)) (node (lf 3293461) (lf 882782498147827724) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 7453232293481722200100) (lf 13356032135)) (node (lf 90068884532267570048622626) (lf 963883580894396494) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133605361377491) (lf 1135001672419541036) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 14966997074) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035172900632860393480) (lf 3219847) (lf 8707854085975643488294) (lf 10035172900632860393480)) (node (lf 2007219) (lf 9297861653864642740240) (lf 2007219) (lf 2007219)) (node (lf 67626206978123) (lf 113257751363648) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515480) (lf 972892974609006674) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14563942537) (lf 107212853215260) (lf 129756465823826) (lf 14563942537)) (node (lf 16980091053) (lf 774704900767809564) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 1135030259722158176) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 7453367386077380771848) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 1008901984982138926) (lf 9003002007648207601732) (lf 1564827)) (node (lf 58829979639883) (lf 1008900880973791272) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274537) (lf 1004418175557320724) (lf 7047274537) (lf 7047274537)) (node (lf 3309861) (lf 93468420816916) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 7453286327881157722132) (lf 1597573)) (node (lf 303139) (lf 123158389325878) (lf 9003056051943247773766) (lf 303139)) (node (lf 14832672909) (lf 123151745286184) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 972867685841567780) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3244381) (lf 7231970443788607258660) (lf 11476787339)) (node (lf 59927477723173) (lf 123158389325908) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133264076821) (lf 1135002771931004974) (lf 51133264076821) (lf 51133264076821)) (node (lf 140753663525096) (lf 882808887433527356) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5570453523) (lf 13086916643) (lf 8707854088174666743850) (lf 5570453523)) (node (lf 65424633258007) (lf 783705503623921680) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398294557) (lf 981897974504915022) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 76974940848136) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 10939269160) (lf 8707908135768241799218) (lf 1286173)) (node (lf 680003) (lf 783712101364776988) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1004411577682149384) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 8560262102494514708488) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 7748524305053594992660) (lf 1409392645)) (node (lf 1368103) (lf 1008908582051905594) (lf 1099005860212703312) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 119854821228584) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314407980) (lf 882798991828877354) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731940491) (lf 3211625) (lf 8707628905994274553894) (lf 9731940491)) (node (lf 1062952877763674252) (lf 1080983764853276707) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215052822) (lf 8053588022) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 837759150552727568) (lf 127555966140476) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 963849490866372624) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 1135020364117508174) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 7231862342004387381256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914654638221) (lf 94568939421740) (lf 7453376426261984362564) (lf 103914654638221)) (node (lf 963883583311200390) (lf 927827290783072284) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638241477) (lf 860285394758287372) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 7231889365801174908940) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 8560235087493820203028) (lf 1543577607)) (node (lf 57727112241161) (lf 123151745286179) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223377) (lf 837764096744439852) (lf 6510223377) (lf 6510223377)) (node (lf 7584211023) (lf 14966816828) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3277173) (lf 8707709970787567370278) (lf 9731956875)) (node (lf 32439284424723) (lf 1135039058432458864) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510288983) (lf 8043744288718243676218) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 972888576562495562) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 107212048367632) (lf 134153707094086) (lf 14429642887)) (node (lf 68723839311917) (lf 1134986279256752144) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095537184) (lf 981902374564741206) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 134149546344456) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 107214061092910) (lf 1044942872669454404) (lf 778267)) (node (lf 5436383241) (lf 8855446047466539712540) (lf 5436383241) (lf 5436383241)) (node (lf 16577798375) (lf 738671709124853780) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 1062926485121794060) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541129293829) (lf 3162451) (lf 6936741473815424745508) (lf 22541129293829)) (node (lf 96218878664843) (lf 1008919577168183374) (lf 96218878664843) (lf 96218878664843)) (node (lf 981902380672499858) (lf 8855419034664868462636) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8855513644349823500462) (lf 14765514844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512728584) (lf 3441021) (lf 108863060230186) (lf 10035389081661512728584)) (node (lf 12013838485) (lf 927820693310341136) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357961242) (lf 131948912214080) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 1062964968028889170) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 107212853379100) (lf 129756868477016) (lf 1269787)) (node (lf 1564735) (lf 981870486713860124) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 122609103093823) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 8117450172732132589576) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 107214061633582) (lf 909835981749305414) (lf 1564815)) (node (lf 12175328513094792527882) (lf 95661806960680) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642281) (lf 1044916484390510612) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 8117333085738890510356) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 8117369114535909539860) (lf 1597575)) (node (lf 1351843) (lf 138549404860470) (lf 1098989367538090058) (lf 1351843)) (node (lf 120959836651660) (lf 113255335444520) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943787) (lf 1044925280483532836) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3375457) (lf 7748515306650433257508) (lf 13624500363)) (node (lf 11068532865973856010252) (lf 131954482479188) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327672045637) (lf 981880382318870574) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896947) (lf 1044938474623066172) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 119857706909763) (lf 11946033202) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 837748699420868624) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725987057693) (lf 1135020364117213262) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 6051198663690790535176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 131952334995496) (lf 8560172059089269456956) (lf 51131384569877)) (node (lf 1728707) (lf 85767544553500) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 945830694914506760) (lf 7315726437) (lf 7315726437)) (node (lf 141304157569248) (lf 81373255860236) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 909808493958610964) (lf 4630683653)) (node (lf 56628540153895) (lf 102265521111098) (lf 8707854110164899299410) (lf 56628540153895)) (node (lf 1071978770998051014) (lf 131949449314344) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175177963) (lf 945860936517435434) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537279629) (lf 3309933) (lf 111061815083046) (lf 10537279629)) (node (lf 25841409253391) (lf 119857707155546) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 131948912214070) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867109) (lf 122608834707526) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312403) (lf 107212047908880) (lf 115461874925636) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 79172890787856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 117655797940308) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 7969741112153366380552) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117288054694580748428) (lf 981891932693938220) (lf 8117459212916736180292) (lf 8117288054694580748428)) (node (lf 5436399685) (lf 927827293198991388) (lf 5436399685) (lf 5436399685)) (node (lf 15906676901) (lf 891789698409218060) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 107761535320076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 9002983966861419020308) (lf 9597689991)) (node (lf 1333122667058069512) (lf 131952334995520) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1728595) (lf 1080958476085624876) (lf 1728595) (lf 1728595)) (node (lf 7449927759) (lf 13289119814) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222795) (lf 3375481) (lf 8707745999584586399782) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 702640709391581200) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769429) (lf 1008908579166224442) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986896951) (lf 1062960575552520266) (lf 7986896951) (lf 7986896951))) (node (node (lf 14563860617) (lf 774708756574732316) (lf 14093533264) (lf 14563860617)) (node (lf 11658900734477227884572) (lf 8265123208911926280208) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 123709890961569) (lf 9298167937122211463254) (lf 123709890961569) (lf 123709890961569)) (node (lf 974959) (lf 8707664918298619166728) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 927837191689322542) (lf 8117513256112264724548) (lf 86441664369572614215221262)) (node (lf 7047159889) (lf 1134992876326813724) (lf 7047159889) (lf 7047159889)) (node (lf 16040911015) (lf 882786897200971796) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 738671708118220820) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9731907719) (lf 3342675) (lf 97867541135396) (lf 9731907719)) (node (lf 8633913991695816810658) (lf 113260637388878) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51133264076883) (lf 1080958476622889004) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323242088) (lf 15839256684) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 720655664502898824) (lf 3383707) (lf 120957688315946) (lf 720655664502898824)) (node (lf 1548437) (lf 1008885487810969616) (lf 1548437) (lf 1548437)) (node (lf 121510733439131) (lf 1008923970718318656) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 1044957723592818776) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959644171) (lf 981891931620196380) (lf 134155183489116) (lf 3959644171)) (node (lf 516143) (lf 1134992876326158364) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 129755190755423) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 891787498379329544) (lf 1958079) (lf 1958079))) (node (node (lf 4362346525) (lf 107214866432054) (lf 972886377069412422) (lf 4362346525)) (node (lf 15772278987) (lf 123151745204264) (lf 15772278987) (lf 15772278987)) (node (lf 131957033582820) (lf 765702102982148132) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506473) (lf 107762072190996) (lf 3506473) (lf 3506473)))))))
set_option maxRecDepth 524288 in
private def p34087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18da9b5c10700ce093a167c24b04a2177c16747df8fbe077a3e7c89d0f9e04d23fdc8e50ff543860a990e102e922264548888905b2394416528ba5160b729b4cfed0d954d9e335868ea6cb09d419e5363841e041a9b0c18703793fb642b88d89fd73fac7f6535fa60a23629aec06701be093a1dec06f0bca0ef206fc0e301be00aa8eec53f0f2e155a82ad00b226a066c7e25029a0aa120c24e84992051436e1a5935ca0ab4154248848d2055415682a84a523b911e61cf84789fd74d7c7f584a521b54d7e248848d1fd14d7628e933ea6b70e0c06d928ea6b305e40d351e1894a12448f053578322035c0fd53558f1e150c9a88461111a223c47f88f5113e220c3e281cb09694d4e2d986048fb7213c3ed533f840e4cfa9a8c1810e0a118427b534f8e1a0cfa2adc53f0ab50e9e02483a6a69b152c2a384e6a697176c30253498cce19942cd53479146238e47288e2a68b14fc100851d0aad4d0e67b8d0108c2341a933c5db0c0149062e29266a06340c48f4848523c9419683291ef091e490223cc6b508f1315e62b8bb317520d245c950eb8f3219243a350e18a961fd499a86e709953fb67f690eb091e43829a0d1492022123c8b84479824a11e299fc53f0f2e155c9669260a6630e74312859a98af4cc4630834b18ad0ab602682ad04694cf62c5801f04a10d061c0834090172104405533b841207ac0e05339823611ea99bc5e32669385670e8e1508fe386299ac06304a14cce2a4854b08e9178e2f185df0f010b7610e82dca6630d3c1aa8ccca65f0a6c7d4532d873e046c23c532b8e1a0d020e3c799038d4ca61cf8478a64f0e6c2ec83b8a64b47148e7842b23b54a0611085db0499204e9408812a647034416345d18ba21a7c18a857b04921ec445a531f84160dac29c931e86870e041a1532187021c341a1531f830e070a98ec625013e0a0a168c38305a14c6e7d98fbd05223f2298cc2cd0ce719cc337859aa62f086c0438272a62b1e1c395531382a6132293cc3950c2a49e4986531180764c2a987c1e103d605d2986c21b011a09ca985c5a90745215e44e8856a613044401e849125364c1e94a8134a60b22743e747d190821f42933c055046920162c385890e311fd62f292668f8b137c2ab44438a8e037422146df88b608143c9853f0cb20dfc0688321113e229447f88cd0fba204c47e87c511964c0c16380f501ee1a0c34282610b9a0164043802f0c1e167c1398809100a227446e87ab115e1fd4006857b0492052436f81df0eca05dc37b8342a60719641bf80d105894c0647988f5118d4bfe06d810487171e241bc820706ae0e2a97ec6590c5a1a0a1c4c78b07114bee29f879308b61562941c5a725054be694287e6a5ef1a7424e810f026a0b7497ac1090f95207e0468270821323b440f41038212079408152f381ba0402978d08304a642f218ec37d06394bbe2dc8234a5930de496452ed8b724bae15092e9809a08d2973c3790f264b2c96892e590864b8e47f8812a5c33f6c1298fe4a5bf22843eac8f50fa94b76940886a8e0f1c24383859aa5b7036c08352d9a11243041298f4c846b087c11a424f8442093a933c22124cd4b5e38585310e954b560bd84f8a5a7196434252d18cb208e416352898a9a039c94452cf8a7e081c9648559259b212c453c8a9114d4b2e1be92c9840e0e32963c37d0472196416381d9063d4b1638281810651071e3328780838b07140f081c6a56715ec9598638a5871294087813691df169411847b38fd223bc3d952c18cd61a4a95fc29704654af63868780a57722ec3f552b98c6215dc36652b7805e03b405652b58af64ace45c88ed11594ac638f84a30d99058e10b803902c54abe14c92ad8cf64aae3068634a553085c1448232836b183c1498634835f03240d781b503f54a9e42988bb91ba22ea952c1b701fa0322951c8b90c691ea63d488d70d99058e14c823282b3058c0ac81faa54316b401f84a507454a7e34586890f014a762488111026d4a6e2d78232a53308040ef85570fba23fc44f5297826e4a563f687cd91861f32949c0b110c3218447687b4a52319a4349528f8cd60b4234bc70b0a0d18ee04980c88ad7151c2b546378bb601ac128456d8c7615b431b46918d221dac34b528d8c1a18e2945c81f11da234a944c675088541f61c182ce90cf153433a84468e9f0a4483e474d8e9a1d9c3a747f78a9a110a3d8c7b10fed200e4338802a50f1d9434288fd250323fc462485b91da21823d1c7a310b50016002800325014a164768802a4f7183c93d52838e4218e245bc15303f521ee3d4887a8f4b1e9445b528186461a7416f48238f52208a93fc6e91f9549f643188dd10f149ee45c8638a4f30fdc3d68808a4ef18e493ac86110cf23b445c42cb87060b2a3d6c7ad10cd1fce47687f2a4e70e641d3527190422374402526f914a49b646687c482af05540ab802a829f05440a7802aa4d7034407b52698d2616cc34a526780de0942932c54907fa110a931c83111fe23c2930c3790715497e05580eea4bb3ecc14c9102a4b73ea4849829320e9496614c8fcaa4af1db43b5839b073a111a117c217045d49563b78767030e0d027ced1390cf644da78fc76f0eda3c56033806b03f53c4e78a8f13005e00cc7ce4f139e2a3c7c01c8f129e2b00c401b803d1e29494e14d82911f654946148829720e9) (ReplayFast.packedGroup 6 0x505e32586908dc31bec0bc837b0a3e1e24100853f113e228441887d511ae0cac19481a703521cb439592cf010e183c34e810f0c6a22e49428109115a09c416e86e10cc222c2a0ac45b27694ece32b93b2a827034c21b83d10d095046068940fa4c24efc07a540d8cb2501aa05c0db281309d483e5407a78e234434154058e5a500e3ed88faa8030a647dc53ff83021c1419553fd84a603ba9fdc1a9271203d29fcc18109f14fde0f281f302e94fd620d92c0a7e7018c12753f18ca61a4a9f7d3810ab14fb69df9260a7d7083429b8568a7d314cc2b45377841a4dda9f3c66901ba1a54934938d08894f960c48508a7c7195c21a53e180f603da9efc17b0a324f7637c84f8a7b70ff428453d98b560a640b193d7a57618e29eac1d527a70a2c19553d187fa4a229e7c0dd279b02fc08253cb919e1a129e4c3fd0d0f064c38b85088d031a1c3aa8680a78f07fc9e2c79524c14f0e06e8104a783098c16253bf8f8e212a9dec79724c14eee0ce900ca7734b7c0d453b78c8e4a429cac0db27294ed63cb9261259a15629d9c0d308694ec606e933ca75f16d430253ad82f206a29d5c0c1084d4ea632b83ab086d4e9e3a8926091a3213446853a580ba1e8442853a3842615a29d0d3990ab54e7e0308082a73b05ec37c846109ed4e6e2ac9399914e233a9cbc0db04ea4e56335907ca72719d483e53918cc60b1a9c7c5b7271b1764302538ba0524d029abc0f726ae1a129c4d26d0fad4e1e43d8854a70b1be427b5383a6021cb29c0c72d26ff235c450537da5f64dee93780f6a6f3095c84853778a6a15a29bac8570fc54dce40587e4a6e322c444f406180be01840fd47ab8f561f8a9b7c5b30c014d960ef88b4a6bb03d434193578f9223429aac66908894d462d99266a66f19a4346532f8df223b2991c0d301ed4c6684185ad21294c2e2468ffea613232c34152fd8cd60b3297bc83b11554b567aa85a91e8d4b3e39585a70e591b7e1c086de835f012c0d752998a7e4a62167c221059d438611090e0a5971b6c9aa45d184321742961c38326314ac61109336a553087497b52a584424d72818d02920611f163c787c4a5371e1c97e52798b4e4ac292fc379259d24260fe925e920f0e049b249058a924d5a384c54126a1071e38481c69207023493c48ff852e4cba47ac37f26450e261bc838891e7085c98448ef87224c2a40fc615103d23b62a092d491cb00f494d48dd8b5e4aa2466c21711dd22a63cb92ca913b010c9524893807e4b0a16dc21d05b50e361bc838c858b0dfc162426f843609ba139c21b04e509c610d827087f70e541fd484f840649aa2acc53f0ab10c7e1be831e8493086412442478432091a163c37f058d0b0e1bf82c287ef0e541fb431b86fa0c6a118c217046108b610b822c8467085c11942df843a0b7a1c3c379070d0e161bc838487470e441d14469872e11a21d7c393075d119e1cb846688db0e5c23644f98a8213e221ac545086913d62a084f48fbb213c3ee484d909e213241dc84f10752076427881c9003213c40047c9909e1f220efc8a903bd1f6645487d890e322a4438485f9152224a3e3c8a90f8d2106454885e801b210400647f190821fc23dec8410f79209e42088268f5722743d5489b913a226a3ddc89d0f7521f644e887c91972334465486f919a21ba42ec8cd10b9206646688189023233440847fd919a1ff2440c8e511012216472888491af23d4479488f91ea223a419c8f51065203e47a880e916323fc45847af91fe1eba446c8ff111921ae47f886a906323fc418482991fe20a2461c8c311ad22664618898907f230c41f489791ba225a431c8dd10c51ede46e87b6915b23b445647a191da1e8243bc8ed10ed1d964828764920324243b248fd92021d9245ac9070ec922ce4818764916323f43b2457b916215ea457c8af0af522b6456857a8fcb22d42bd47e3916615ea0efc7e303bd1f863f081de8fbb1f940ef47af8fba077a006c7af00191eae3d5800c8f4f1e9c00647a18f42003295fc2170b4e4afa196c37b06590ca61bd832886570dec19544fb8a8213ea27bc54109ed12c62a184b0896b150c25a44b38a8612ca25bc543096d10ce2a28432886f151421b43f5872a0fd21fcc39507f10fce1ca83f288d70e5c23545578a7e155a2a9c53f0aa5155629f8554a3bb081c8ee534f87024d3a1d3c399074d1a5e2a48696a66b088499a53138a964c4a998c22326614cae1c0932aa63f02fc98f5339873e4ce297dc20525f54b263cb92c8a61b185498652a187224a820b1c5ab02c54b161bd92c4a51f0e0c947536d8b6e49ca166c38305990b4e1c182d2888f1534223427d844609f2140c223050109fe111827e8a0715242814407873a101a220c54d088110fe2a6843e888b15342224475873e11d21a2c38106890cfe1c0833e867b0e0419e425184420942126c22104990a0e111828288fb0e7c23e4477873e11da125c22104950eee1cd83ba899b152c26644cb8a96132a264c54b09910b9e11282e6850b088c14243b987360ee21dac39b07690ede1cd83b688f70e7c23d44c58a961312263c54b098d159e2a38566a67b19a4932450b8a92142a283c5490a0d14162a485048a13152428445658a8e15922b1c5470ac515a62a38568877b0e6c1de42ad8b7e0ab2999c39f26654c76111931c8b33166499e46378442)) (q (ReplayFast.packedGroup 6 0x396420c8e7e9b8336ccacf8dc0ab7b02c4a34928c901320243dd9558ab771aa499455b98b6a49caadbc111026956d67128383250156ce3929588ab630e041c195ae8e8716d43a19570ab5f0aec158861b0509562e1c0838304fe562c13e55adaa7a204c47a55ab8b7656a639f86d4ab4f215434e88c30d95569627e8474ab2b0e041c1824b049a006caca55a381260a12ad0c0870159567e1c083832b3b189404f8284ab3700cc466554baa9649e2accc61507ed565e44484b6ab2b162417355798b4255e2ac9c54501aa077aac8c10f2aa555e634e9578ab1f0e0cac6c5e500de093aac5c5870032093aac4c5ab04664aec94655878fce1fbc3f5885b0f7622ec1fb80ad08a618d2a40d481034d55de0449576ab0b19ec31a55838972560603283baaaff023430a83f8aafb215c1d1557ba60e08caabcc6e9093a1b2aabbc7ef2aeb1eec0585573837a105c0e055718d521b52ab7c03d026955b61c0956b824a1ad4173556980a64db2ab3c7b7015949c6000800304e649c416f556587020e0caaa556380aa55862e29272aabf0e041c1943aaabb4d7c09a555b826a4d7c3655559810e02c23dbc7b70fd5555e0299438aaab024c13e5553826a4a544665551807a04d494a8230a65b12e4996554f897217641dd554d84661b2caa5c8c30fd955260299272aa8f17041d355458d3a1b2aaa1c5b7074d55069379502aa7f0e0c031824aaa7b1964341553b86f61bec45855398f2a503e101940eaa6f088c11082ccaa6b11cc2665533996a115c59055318df61cb213bc02b01be09daa97c1fd035154b63ce93a2aa5708440a985670ed2132aa94c6db09b61baaa93c65908b21a12a92c2132a471e742b5552183ca1fdaa8fc6270d2554763e58134aa3707ac285546181aa5182a8cc15302e9545e05f820b03851ece3d98230aa2b064c38b8506a9631e24a58551381ae03640155511830a060ca87c08100fe00aaa86c21127d31e6c9f453bfa77e0e32a85c1790df60ca2a84c7890a221562a83c20d0acd54163cb95029e3f1dac78f82d0a8ff0814228947eaa07081422b855aaa031b8c0a6831ea8830d6c1319440a9ff147c0d454fd905a20d2a7dc6b9062150161a99404a9f3047c01554f785c20d02a7ac8cb0fad53ce28c85171a9953c6100817b0a264ee69dc8556a9df3f1c14c9090a9db42348bb82991f8553ae37c93eea4b3425492c9184a9d31b6c37754e7830606f208fc123023e07ea66ec6fb0df23372a72cf55078a4552a71c18706c606f2a70c381030e07eaa6fc187068553760c484030a111c563b387110e2a49a42cd54db817e040a9dec20710864ef2a6cc67501ce1112a6bc28b1c0153568408fbd051643caa53c14d294d534e1a494d184c64ffaa67c32b29924982a66c26306921c140c093bd29970caca64c8331089531e04988118c360a02406c6590692098c14e880d10224b8c42482c5039a4f12972d2e505894c861b59320a98b081c9de54c384c60d2414e880d10224b8c42482c50eaa4982a60cb4916ce11346984b4988ae11245a454bf84064c0c3ca92e310860e32a36c0ab1f511826458946c8c0f181c2be8608a97b49bc07a547d8f260814a3e47e18fc203d2a5dc043019152ae33a94aaa973188c14154b783a60caaa5ac6f90e591b7ea2186de90df21bc45254b382a6132a984c51b261152c62ab937f0e554fbe3c493eea95f037c16854ad873e0e7428254ab81ce0b42a54c1870381529e371831ca9434a2498e9392a8e3195c3df87c710d6233ca38542d87fa52829aec78703fa18b4055935c90db50b443654a5829a1b8c9b254a3831a07eaa50c7670ed6527e284949d83da1fdaa4dd403035150160bc86fb280a06a2984c62d08b61e2497d9381114a1d6c9845499809618eaa4bc04b019109de13b907ca92b05ec27b549383da1422a48c5e500de0eea9c9c0e72725523e106943ca91b02fc97946af87021abaa45c04500c200aaa44d37f0aad521e0f68106a7b71c2c9ed53b5840e4ed2a42c88f1141520e93081a929031f64425547f81a603d2a3ec65701a64d729f5c79b27d551ee0a984cca8f316e4302547382f251caa3bc183030a00aaa3ac18b03f551ce1a9943ea8e310dc1e68684a8df13dc24187268fc349b43f0546d918a1a0a9abc5f900f64d5a990c1872641517632c80d1113e2294971926d11964c0ca2e80f4a8d71da43b8874aa8d31ef446054678f160d34a07546584c643caa31c6e50f01518633184348d5f1c441a086af0f01517e33182c4a8bb0a4c341545b8fce1a7445654598f5a1f8aa2bc03b0161515638585290e95514e3d087e704655146068865926b9513e0bc834b035151361ac8388a89707f4a2386e186a61b82a24c0d101e9511e28f87890ab1511613a87670ed60d0c0f69408a8872294465926d113e4b8c068865925a623d412b80f6a88305e4a1fc6fb065550f63ce8568a877186c13f54398b8249ca45bc54b116d50de3ce9376a86b1e2ca19d2610e5a050646b88448277050409d802aa8631e649db542f84c60caaa16c885096d50ae0c493daa7434e8434153818f264e0497d542987da10d2a10c0ab2841501e3ca9406a84f1e6c29993a28cdf0b2c168866f050550960f68696a84749bc2ad542181a2098c07a9303283f4b8c3df541d81aa10daa0dc7170a155066371814d096d) (q (ReplayFast.packedGroup 6 0xf0c1ea8ebf2be23672a11d4231cf937f66fe83bd1c19508e1ec934d2845573e1038797071a4b348ee54239d5e3c14ae78ef09d7b3af46c24eff9dfe35126c2cd851cf93bfe6a58513179536166f583c91bca57c41f18d849db3152c2a495f29d7b39e475e8ed902d64af473e8eff257a508c27583e5079a3684af88ec2a847151c2a585491ac6135c6ab4eff8a8e15242a68ef109d6358c69584491dc53b6673c95ff1d7a4af473e934d1db21ba473e8eff2be23b1c1e48ee29db3151c2a585491e0a3be427584e309b6354a75ece7d1d7a05ac76c4ebd87ca0f346cd95f11d793b4622880d3040a508c07b4ea38a9615342e685cb1c5338a41de8ea29c5b152c2a68e2d077a3b1a718c54b0a9a38c41de8ed0ac07014cb00c5bd24e557fe6ed95572bf94e669cc8682abfb028420f55fb8dd657e647188b2a53b1a6c9af929ca68f4d1c37955f78d3a1b32949d29307f157d630684eb07e557ce23b93330026160493955f18a96153495355ef8f522152af0c44f1a851ee605887b90f9a04e2ae3c5470a922f346a385131a99570e2a4854d2b53027c3128406ab0f006406455858a9615242a683b5076e161c00c8406aafb04d49afd35f0d9955ee3a583010e89517e06a945eaa0f035433192e4a9071e4c22d92fb28674e6434253178f2a0e1a983c1410e553bfe2a3854b1dfe136c27184e11a753bfe77f8da507c63b8a95ec54b0a924af297ac6a926654af608d8476a54f01941db45378f3614dca835297979a2f162888bc4a4ef1c5c0c983429e171e2c37c94329e1318342d492a69dd314fc28d86c10f8a4d1c3774edf86ca4caa725c7992579391e087869d026a4bd416f4e4386420a0a71fc5db04a138f614c88e49bab20cc194446b8aee11aa6e8c1631b9b022430695869ae30a546b84dc782220674275955908d621dc3da4dc190b622e431a86790c0536e638f8db78ada23043f881629b674ad4ac24daf852a08ca6bfc70b0a0535c60cd9297046532e607680b2995f0ad415d83610509325e04480ac991f05c40b081fa991706242854c87811218341fb4c0b8c1e0a4c98b4b9b853223ca5cbd30702c51cfe36987468d430224306927707ed09a608b82df04d208ca34fc03d0646043c1398807250a208c3f382df0ade08ca319c4fd26710dde3f78857008216c41d1435d8f2209be93095eb0ddd02160428e5884d304243f3426784d2099c11e4085810a380475b826f1b6908f610c823d047e1eaa15fd44d0f5e210a137c26f1bb2129415f42db83fe520a137c26f1c660a94ab2426f9c9e376413782bf86023a12137c10f0b6201041c88e2504320e041c1869d2afa2394118828704de08f411f82391916099c13487aa84df0e041c18caf190e098c62442438b62010411942418b62066602095ee810b394c7008eb703ce07bc1378db91b6e36bc0de80410b62043c15f82330fce1fbc3f687eb0fe20424982883f11760c4412182df0d3202146ea85bb2b561b546e6871b033e0d7a042c109021e0b7c34c857705b64a141c88d711c4a08641c08383033236cc6e0928d0c6a1c6c36a857f0b6a0a146e880850bea1e841208c8e8487043c1c88383064636cc6e0835d026e123c2508dc71b9a1aa4ad58dd5251a0d345cb824317350d761918dc11b66043c1c88383033e0d4c1a58dcd251a375439f8cb9192e090e16c8e2504320e041c1824304821f943d0860b010a0a1215fc28705120a5c6d9955f1ba909be7008eb7181639620ccc83f021e3894191860f03320b6c13782391afd06660878e2506ee0c8c307826f04e60b7c1ae835f05b618cc16082bf01161a7c350879503320c4c9b24c0b8622393cabd8c0b1bb138ee00482de981701042d895f10fd622ec3f6883f0fde4c143f38109250a38941c0810f094238ec144832305b64c3416f85770d3209bc1398239057e022c60595e1181a35fe1c0812f06b23012605cd7f18161b526bfc5bb1e12104476f4c0b8e360d7c0cc8c0b1afa1cfc6bf4e3b8942123c02085b12be21fac45d95a91c76571c305857f0b1e38f4ae195c70afe161c71f86051e1538fe1ea8ee89c7b18e438d86d49c77128424785b11c7e390c3548e3d0daa1c6c39f8e4b0c72183471d4e3d8b6a391c1ea8e3cab530a1c14b95651c9638fc72185bb0d5256a2af8c233050e0a24af8557b8b6201046ec957b2afa08cc14395f1aaca38caabdc10f0b620104144957aabdf55f411955ed8c1e18e271dc4111c7557ae42688eaabd30b7c41387e4abcf1e4437788eb109a0e32605ce2506ee0c4c11c81df10960e046028c0b2bcb1e441c64c5986b23162af1c6270565578638d8638abbf04dc3e688550745576e2d6803f2bb621641d155db821e576aaeec58f0da9519e10194669d6f3adc1758e00abb71f4409a55d98f421f2aaebc2a12ac957563f98246aba700fc2528111026a1f34ae5c85525413adeae585b10b5e0bbc75b55d18c1e18d2953c3a3254e18d2ae7c48d074557362478e6cab9739641768dd91b6a572c1778e84ab970104ab695cb0466572473655cb850e5594719828905d2394aae4c49102224c1aae3c3810706568aae2ce85091a39b2abed57d0fdd570e1c083830c36568aae0c82d0f8556fe14c822eab6b022427583f8ab1f4aec31a4e259c4a56d4ac78e5f0792399a938c32324e156d6ada8e7aab3f) (ReplayFast.packedGroup 6 0x51c622594709c5b143c71652af8b564aba362c5a70d8935c601c8d709dd31e147744cb9805e32e2a75c51129d5564601e9590ab5b1964ad654ffa9de4602a3ec45328f9504610094fea81b1e54a0652cb8406504226cc4d925954ac6a9f92b09e2308047884e83840a3a0a718c5131c6156fe01c95beac2300f41184e4b8702392a71ec2171c79583e01d83a2ac1b16a494652ad8b3e4ab2ac9c37f2b2553ce28994f29e3f038c78f560b840651229d4c44b275150561029414a73b145c9ce47c58a7e1f12968c37f25a1566e149959aa52f011c94b560986aa4f1aa9ac6e52a6954ae272952aaa170d4ca8554dd8a5e5372b03c1ff2899511e1009446a7b714b49ed542b8a5e50aa988c3912621207e10d881e91cb085c47252c78dba4b1a977c04725dd531e15494c6a6ab03749aa560583c207b408255f3abe65814521834b131558161a6835912d157ce5118a6706a625b2adac187068906662d884a1033138562488e14ab37021c3078270ab0b19bc13e55618baa175c3c053818a3e4e02774c4df1dd1554e36e831ca97b09d493b54a38a56523aa46c093011e41f2437c55910de10daa27c6910832040aa11c1890a0d482e10685649f27162c2c185fe9eeb3dd41f183c91f013dd690583cb1f252d965b283d7079646f25b2cf83077e3dd25a3cb4716ca113422c8d2e96cb2d1c5a2844b16c9187630e8406968f115c22a8449168d504e2ee83b8a56f01a40fd5217889a33aa901c44d19753e368b08f4f01da3f0a7c2c49f094a41827bfd2031efe3e341e88f849eff480c7bf8f7107923de2901d2171f1a480c7c252179efe3db2901cf8d07c646e27c2cf8523ad3e361eb8f8ca38347041e183bf246d470690b83d5240d3e361ee83c524053e161f183cb23813dfe7c28f8d07863dfa7c2c3d5077e3e1294bc36d25dd4a2e71282531b19497e2a680dd03f53c4628985569e0b225c43c4ecf8a7e150c6ae4ec3995603445b34ebd8cae034c42588490f8e21c4465941301ed3a9e336859a9d47149c1fe8e8fa85a15a40f081e50a121dcc3fb4e8381a2116ca5e92fa9cdf1e5c92f4e6581a6114c32b84369cc3024c1414e578ed61dcc3a24905841e2414a878e518a92528a726c2130209390e105948c9c83195ca414e3182f6389a716c4d10e1252142aa4e2b8402069a714c20508a25422713c201035138760ff944e9c3322ac42692c89c2b00f494e42dd8d3a0b726fecc1f184a113c6134df9a52e2f1a6edcd1b1a9211445a9446b89d611acada4dad821e1a7494595789b43128c24b8f049b17125c2458ef0877b0ef46ed95631b42362c1ee8dac9bb7152c2a68dfc877b36846c585e7077a36140b583e51c590ef61de8ddb1bf10ef66d08d8b04b20ef401995529b5b152c2a68e2888fb003c93943bd8222043c23e8dad0d6a0ef26edc49d090a376a708c2331c1b1fbc704d305025d11f62a585490216044423e8dac9c07042410e88ad05be182c72143bd8a9615341de4df9a69a38b26edce3125ea36b26d9c8bb0c610ef674783bd1c4d36b62a5854d1c560ef47614d8b8a9615346cb83bd1b15366e12c959a9b131064704446581260a02028cd8900a2102c6cd40519bb636b42328d891cfa1df43b6854700a236cc70e92bd02d6386470a868d1c2219ec2a88d489b6710247048df907b23862028ce7d1b5a167c6c495c300a24af47068db31cfa36b46c4805107b2380a71ac7db1201383670183d91c19380e95e8e031c1a38d46fc8ef09c6b1a6c1878df91e09383695e8e4d1d55380e95e859f2b86380c6d9ce391d463aac10d82930c1e0e5c6d98ea69c07570c701816b1c81380e1c892bd0b3e086c3078df91de20c3c782848d2622214445685cd0b9638b2362c71f0d8937e61e183dd2b0a05a46cb40518b8a01449394dad9cfa36b46c444659b1239f470184651b5b37e4ac28ecf07a20f346d681691e0511966ed8e351b12570c7018e0d1cfa089c050877d0eda1a3c15a8465257a39ba232c2170b4a1194ac28e6088cb183c2e58e6b072e152c2a4867b1b6631cc2328c769c9b1a8c34d8e8d05f63ae271acd892b8638d2706c29905163932701ce7d2be636242058e5c9b133af46c48e03007239f42d28e651d060a640b1860d01125812701c4151b373c4472e4d899b0a366c73e816b1b11363e2e283a69b13380c6c48d8f1dc5380e01d8e5c9b1300bc7018d892be20f347064e03805a55826c7c02f0792363c6d0d5f11cc1366e6cd8e831b0a3684701828700a216fe2df82349b433af46c284151b42397495e8e7d0b4239947378e03011212341d1885110b2215408487bd118602c41848e570d360bdc72886cd022e0d4c16f4da19d7a36146cd8da11e221054704830f1d713c46af98e7c9b43388c1878f109b3736146cd8e03061e3a226cdcebd1b0a36847328e7d0b3e4af495b942300a6189c95e95611b35508e35c8e7d0b3e508c72e52b78c1a02242a3854910b2214c3de92b69b43361414d8e030612395a6cdce7d0b3e1df43b68e110d1a4ab46d08d9b1172216c643842b2be23832b02c5470a921fbc3f587bb256f22ec0588639032e1c6c29d42478b9a016412b82469b4302242cf92ad28d24ada6cdc59f0a8e152c6cd8da11b3a0224306867b255a22e445f885b0f76321c1fc8c9708a235242308d5aabff186c14155f387ba)))) (q (q (ReplayFast.packedGroup 6 0x31545c88349174d5d0e131945eae8359b42fa9432ae7f17d4342573d8efe1df408f84c324be5b7c0ca4e2b82f6144c715480d901a292ab9dd175229e0f0c8a05739a2ea45841e4914e9b8f44048ae912722da40347e390910d4600dc1458dc6ad931dcc3bc96c8ae6f0f548a057358f2a0e3218dc6dd06355cce3ca8682a6174c2c803573187920f5489d572f86ca3384b9782251d4d5cbe1b282e319c14e863c993a0ae5b081cb17c7972c5e156ab95c7950cfd5ca61fe8440ad771e5433f88d1278931561aa834b18a91ede14587b6901b26dc54d89e5101a28aa670d34f2d764caa5d2cce1069a0d645d24ce199c20d2c5ec572781821082a01c6fb02f2500ab92c6f902f6146427b5403a8061cb2b33d66705cd5c8e0608e4ca5ef511c97b947299cb030415d4ba999ca0d341ac8ba899cb2f7c1a58ce4ae4308443b5971f89ca15aab8ec1d3065152c636084df0a3652c2b8dc533084d5c661b782baae2f57ac37857158c96340ab89c2232e23087c158424980ba09226eac64b05752b965728ae706a62caa415cdd5105558b6b169472ae1f1b4418853e58a564f92b7bc7912ded2b961a6835915c95c36103855aae17193c3a55709acce00aab30d6610ab15c1e9c480f0ae0b049423d57038dba474ab80c36f0e7d5bfe102878f08ae4d1ab7ec6892dc15bee2248b4aa42f485c59d54e98ee61de4a7456f983fe474ab7bc7851a195bd61ce83990841522628f9488accf1dfc3be811d2ccd5bce1b682baade3084c9e156ef8f224982b59c39b2d655bb65d78cc906a63432b59c39d2d66592e06e8440a41f1e3c3c88d08a3a71e44b2550e380b601648714f83adda474c1f183c91f05474e7cb83cb241d2d965b28f8923a60f148ff56ed9f1248b41e891feadd7084c2b556e98b6a5a8ab73c5dd076903fe0f180fe8cef15f433b56e59a222ec41a98ccaad73078cb5c4d038446087c15a4cf199e2136c68156e38182040ab70c5b32d4519de2bf8676ad67162cb5956df8efe1df4047c091011e07eab6ec04f01915b6e57f844915ed1ece03483b8896f1b6c1d587b3096d58feb11963e9a07134c67c4cf19a06138467856d988922922b6bc2d52589521e0f09486adab339c2248cf4ada707b41a256d184460894529964f14455ade0f196b6ac5b498ca984f118a7e58b478856cf8a222bf2a08c39f2a2a2b1296fc51f25be5042b66c61f04fd5b2e026863aac4f0d8c1719626ad931b4435b56c7873a1072b62c457161559ce00e83b8a3834704b3956c3840a11442ad56c183fe0d641c495eb2d3d5afea0984cc89670eac2594235a5d208d40238102ad7b191c20e56bb831e0a02b5cc1f3020d5ade0f98104962b59d458a56b58c8e1d12b59c5910ced4f3e10593cead63187c23256af8ee61dac1b88746ad5b54ec37d83532d5723c439556a98a864e7437c96a7911e23f2b52c5f50de55a8e2ea85fe9d4f19c475356a197220d64640569f8f0a1b04377569d829a58cab4dc1871dbd5a661828746ad2f17d4059569585fe1d1ab49c39f073613124e4c9c91396166a4e1c9c11386166ab18c87127515896293850298e331c463d84d718e931c627184db18e121b622680d310d91d4e2fa96308deb088c11096248de31bd43a986f0ad2306240df568f8d821caab46c0e903f55a2e1008ae6ab2f23a41d5814d2b2d2c2e2248b0aa073132c81c84c4ad13025c1405687a45a474c1e191fea9d3142c0f584cc90db05344365403a806069a5fec8e329d21bbc36e8bfca9135224a98486d87561b8c436568586b22e3a8e0d1c123e60f248e243eb8bf60faa9b5d3f326d55a0e29893e4ad031e3c2ad567f8c861a42b3ec021003603a2b3dc14d09694b7e96f8556acf3019422056778a4e158a436c86d086d59d628f8359267d40e60aa847aa05740ac81c83c320b559ce8e091daace30b54aa953ad84020d3c9d6566f8a12140c0c69328acdb1e4c2ad566b8f26154a3d9c1d9086d01f63d9807cacd301041d1467d8f2619f42ad5667824207eab1dc57f0afa5944b1d8676accb010411855d5abaa1f9a902cf8f23b20f149025663840a138c2ad9661a4de03c2b2fc45908962c2ab2ec829063d596e4478844ab43113c5f747b780721edcad040af807202bc3dbc7b7045d06b60bd949b296906ae0d581c9035938d629f8e35282159662528240acaf0ee407182caac830244b2056558f1e4d1ab29c52d0e89594606d9362ac9f064c1a2564d80d60942b25d2612c9357ac3794ee98dba3ba2b1bc1ed2c6e0b2ab23c06d097e0eeab22ccf71a0e14546885643a05a3e148345587801e561ab20c1b1019158fe0b9815d099558f627294b2ac7703749b15635ac6a2f9ab1cc6f310ba239ab1bc331013619bab1ac3ab17d558ce1d584b6ac6317ec5f840ff83e603fab17d2cd298958b63829370a68f138c9a3855a81671b7437940af816600040575375a6ea4a82b15c065264d58a61078104ac4f061c1a055f9abf21bcab12c0db059519f645288cb0cf9586eb0d8bf0abb3576409b562380ca0ee2b10c10905bd587e34e810f05bd587660e835b16e5586e2fa8bf2ac3304dc00480b0ac2f2fd45b7835917c958568ed83dd1f211cfe3b9876b0e7d584e2c0857d04a2006c1734ebd88b23af294ec491253909a63518268972f00e45cb4277aa6e09da38ac7730e29) (ReplayFast.packedGroup 6 0x2f0e10e95e896ef04443e746d388b24d5a368c125235d187e2ee859a82471e3c2ab409181221b4409196b10d21048e048866716ee19a4b1181230da618141d38fb4824702445bb87730ed61b443a3812302e654943bc86690cce58fc0ae8081041e0ba4335861f2af659acb4c96231786181408296050b02160c2c29513024e14b423a4bc39fae31c489141238ee61dac3688747068e5abc048866b0c3e55ec286966b2d32199c5bb86692c461dfc3be87790142010c07d80fd0d2218142c185850b6e05cc0ae807f2c7e5494b6f81fb005605dc091974d27165b545e1975118d92f0e3c882db17864c2a2dfc0470b7d1b46323809181225a64368836f19c91b46048957b0a1a5a645bb876b1f5619d433686711f2a187c0b996eb0c0e3f8436986d10602431492889c309c627227f0cfab16ee1dac0b980912af61dcc3a396af06ca083c06e8779020a10447f0964b0a5a5cf498950aba2c23fa61df914e9faf496cbac925d05163f227dbc25521953eae5bb8fab0da65ba40b983a720b25cea7d5c0912af63eac1078b77074e19dc20b92fe9f572ddc82c8fab0cee5a8c7dac1732e753eb679f91151fae0a2c8554fab81b61dcc3b580910e8e2ddc3bf877d041e05740fd92b12c6d3e9ebaf849909364042670cce105320a4c83c4ce19f6e0a347d6480d8ff6211a326caab157a118454f46178c2e0a6c14882971f4d185e1728fab051a3ed2172c29919c1024632791e10cea193430b96b32e5e2ddc33880dd284e3fa4b7086270efe490c107808102ba01fc082925f0142104c048964b05ca203426e84e11595490e8ba916107aa450420c9628a3c32ddc82c864d2dc247841d39748a3c32ddc82c8fe92dc25ce282cc065282540c60ae81fa890340c4814849b09024162862d08d22ea43f489990c5051209549d24feba11a45d412a90c499e733d45d6851319e53fa60b98b769fbb3f747f54fe18ce25604b254fdd9fba0f547f08fe8a21345ec1e491509f2b018c7ca4897912e214a84fc28b2211415ead08bf09fd3490c24790689fc312342528fe104aa415a7eecfeb213e3f7412a91e123e53f8624684a51fc13f767ee8fe904aa40b2985cbad2b9e2f1a89fd13f26164d02bc1cfc704aa3ec2bc0d695226d5dfebbf9011093e3ffabbfc4a309424522bbed08922ca09548605695a102095485d566b8ee61dac1839694a7331ef4460c8c10ad9445679f911497fb1e441c68bfd108d2f0e27084db17854dce3c993992cd5177e2ef824c91a32344b9a481f8c2a4dcc40f539b8f264e6c3415767977a0d2c6685401aece306279fcf3f051a500279fcfaf052641ea79ccf971e7e095479c5759a4b60a3492e56998ee61dac17e96988c3f1dcc3b5861e99c30a4c14d90768c3f187cb6683652eb23382b95cf5504b2424a5cbc10f172d5686ad08be691a32344b955779aef24f12bbdc5fb0bf2353abbcc8d12e655666046959897070c8c5c1577798aa317a9d2cbe52b9e2fba5bbd3a502051eae2878b7680bb01743d557758446087c1595773882e1d1298cc5af23093e562ef824e9ee715442914f33a63216bc2d891488987130c2854f2d9ee63c94796848d1e653dce7b984a5091e3e527b9cf7d09223dcabb8c67b1ea95dae87e828d22ed5da68bc84a520115d7e8a49141093a3ffabaed3791ea65d7479a5379aebe4de4835575f84b2094c864513fa6821244252913eaebb096412a8f3aa14b1a6c366509fa13e3f7424890a4a74b5dacbb496b127495c067aa8f35051a3d02b58c5d52e0218129d2d76b0baa4e94302563bac7644f4bb88f46ac7758ecbb883bf1e9158eebae8f4ca74b5dac05d9769284e58ec33596b10baa1dfc3b9876b0ef2160c2c286d30b6e1d14bb684112ec2083c9b1947b26d6544c8d7810b024a046c9d2975f2ee30f2c1eb913aac775dac2ea963b0c055dbe7a790c504a64232bb6d76d07c20f4c7a3576d9e9a0f6c89e56c9a2ce0a3487c4473860e05d2172c59b077600ac17284732d915daebb487730ed65ae4027841724e61b4c3a257698c8e5b8420c96b8aecf30241a58b7aaecb440489b828921215ae6b5c97479e9a45941ee913cad735ae41ea83e31e8d5ae67a983d7228951eeb5c9487020e497c3d951afa8f6139a39fc7730ed61d1c39f86d12691467e1a597469ed3467c7b48f6107aa3d928cfd19f07c60f748cd519fa33e0f5c8d75737ae6e45d2bb1d1611e9e0f8c8ba5761a2c23d3c1eb9140a343428c889828923415c261129708a74b3d5c7a18f211e823d2c7a38f491e760874950803f072a02349d2575985de1d1a9ebc29927ad5c1635a9704a8b716ac1185123a2ee43f48bc91751f86453ca76908d2012448c2cf821b0c1e00dc1c985cb28b608caba8d7512eb15d7e7a6913d2ebb0f148a554e5a9ca451abadd08905323f02bacd14722aa0efc8b3573bae765d26ba4915307824512ba4c3cd07b244ea928d2512e91171e36985c6aeaf3d4c1ed9144aeab4244ba9d101051a4602ba8d0f7077e5d3e87a828d210543de842828d21ed5d368b3913d21f245a4844915f051a12341205731ae9a5cc48a283bf22a55d3689e914b07864592928d25122060a24849574ba1e60a4c89c5253851e494c8815749a1e644e41469080aaf71dcc3b5957aae8f05e416d57178f225c5c1c657458efe1df408f847698ab)) (q (ReplayFast.packedGroup 6 0x1942c2858310a2216442d87f110ea4afc76b8e9b08764e1c6f880450236100401553879af616142c1853d1c7a23946e582870086025444e94f88c6716e42c0857d0c66361c6ca80411ca2367c25c83bb00364ca2728c5410a864e1a319c5b90a82150c7288e0b008218cc7609387891a1a6c9c388ee8c6701042c0859d2c8e36fc14c82430482373424f84a51d763b243198de2ac8f150429f964711de214442a885b113221d475d84111d925e6e38f8522ac8f12940b48de29ca316e42be962b2b0212e4bcd8e131ca21294bce4e51808215f4ac084b900ca591c477885110b2216c3f888751daa10ec7288dc91c7a5e760b48dec9ca335e42c285830a8214fc0218095005613940b78e511a815e6e2ce85410a86123434d846710f621541d192a100823bde0b48dd69c4316e42d9859d0afa15042a18ecd1c4236ac7809581008212e477b848d0d360e8c9c3d38708cd21d62a285410c1a0fca1fac08907e911762a2853f10ea1174075808282fb1e742b1408ba50a022c139817d0f4153de29c94f6ad9b147c1ac9414903f086c40f45e5ad9a56743fb406f80de1792bccc2110ac95e5e1b8874c9e2b3c5412745e58bca0ee2bcad2f904655e4e37384caa9730ccca5c57918b0e15fc302578f87823d22bc6c45f09ed55362d7954caf171ac43568780a3c740bc8f6848b23c55e2699385d90f6601bc9475263a4c60caabc3c6a70d4a1e02bc2c1fd06b602ac0d4577f8df21454393575784060d5c93053e1840611349f0575384060d24930539181aa4e42715c3591c555d26331823911e959ae32b84530d054b4e10192d2ab7f07cc2224861992e218464352d3a77e03da968c66922131e7434a4bf18f262fc2409c5f70f1a0344969881325a13dd63c6845b17e2228c45288e311961bac6e3c75f0d092fc6102845b0ab508362d688930d3a4d7a0c2c04f26d905460a88f4f22ea0f748a04151aeae0f941ec8f4680e3083429a807109ca1592038c53500e205441068143037e06240c28bf1254e50dc3039731009256fa5f8c20d0a6a01c40a181bf0312060c23b8dc72e7a07141b196b1030a09f40a897491c9a50dc17e86071fae56fc5f8800f04965d726e3d73d0a6a01c40a181c506c65ac410681bf030a09f4a1b8371030606240a88bed076a0bf4ba897530b7a17fc939804908ee5774174824d2eba371cb3591091eea122cbafc4892021371eabd8dc6aea714d40388143041a05440df8189030a107cba8c619080d17862f08780ae9b55842ff55bfae82101c2bf861924af49cc2134bfda61e06fa0a8c0712e923934b9e820d0a6a50dc2a38ea30ad21dac22287f7292210041ff8bfd001e006c0a8806508ee538414281432d62071417e86072eba2fc47eb840b2b7d2fc65f88be915e21164b354bfdae9214d410685690ed61fdc1ff8401088a52442b284cf24ae4fac0388e4d2e7a50dc1dd858d0bb204ec0df818703060a1401596b117da109c02480552eba3f5c5fa8be917ca2bc45fe8bf2ae93083429a807103da050c0df57418846580420f563789b658dab9ec1432e795cfea4882d10cea5b9ab9ed73d0ed64ddab9ec20d0a6a01c40df8185030e07b483e973d2d624c74141857f0c3649cc212573d841a14d403881bf03da41f41688185030e003cb5882830b0e0942b9cd5370056037c03182d0ae5f101c211571d84420b4ab7bc015003a020ab76d31d05a55b861019778adbf0e741cc8424adab01a41db56b384064982b58c36d2d5f050c0e2569984061e5475e9260ad071e34b9f56378cae1e342fa86851192233c4429636ace74efc07a525da4ba413a118c03d1c1a08c2b35d163200a122c8af5649911258de43884b6abbb16ecaee8650ac670e741cc85910b06194420e5627a27a458c2509004a41714d49054fa79f4e5da4baf55e98b1a59ca9f6c6db09b658ca9f2d3ed01f101c629a820d00e21592952c5890f654536bbf914322fe12948054bfd8d82080c5fe4bed8afa161c3284071a86e181c27280c7017e02e40618535041a151c2b487670ed61dbcadf839924e610342be857f0b0216149f2847517da01c41da8f1f877601a43fb4071887e01c25f6c14f050611940c394e11e3e037c09d8127065e0702038d5bf2482496c939857d02e60e642c2858108ea10645f6814300e12fb6b64975307c60f247a44071829e01c40e081fb05d2049c952975d2c6a2fac5f48bed08c24532038c14f03da060c83e802b049a01c2adfd7312d7256860328082aaf730a42fa8c26aa6b59241c654f786e6193c3a654dd83fa0d6c05581aca99f211c421882d10625c7418e54cd8f1a1154ba0541d86e614e40a193bb818e07129d2c7730ece1a4a9c5c34904c61e5432c938b058a07340ea94cea7172054971883310860cac0e493c48273517ca308871103504ce09c800302654d5e2ec8602835f031c05f81ae96e30d345b8530b833a06847fe52b1a7763f1a6e3cdc722f5497681383c32069187e1cd861ea4b7424484483c92109490e04f959d29ee00aa907cb73183a0d4c6024bdd869a2f725d2cba52dd92de66198c3d0a322de23d5c51d0f5547867e3828b220138562d78e14a29f081ca6644d98a1e1362891c78f2ded44563c6920ea18b198ca0e4fe18b5656fa7d5c7112c4d3e56385968282ab0554a9a4dc18e265372672c5ab1b81) (q (ReplayFast.packedGroup 6 0xdb4280cbed26dd100e696854510f60ff46dc8a7f1a3a36c42018099000e3a1c29e8d7d0f463bcc280879d0c0d36e6696887b07fa151429f8d309b6f3bcc3d1c48d09223ac4ab48df48a030e74280846f0f4536c6696887b07fa026401680071d0e15142ae8d1c9a5b21ec1fe8099005a001c7438d2d09ca151429f855d1a3134b643d853f0a8a0ff427280991d0e34b4699870b0c0e1e64b5a4d918f321e02696c53f07fa15143608d189a574fa43cd870b03ce5ad4ba6487b813a139404c802d000e3a1c2a0853f10f615746a04b599d960efc759487b8a8214fc6a0853f0a823a1c6b186c11aca15146948099099e00b40038d0510f63584b5185ff08b217645af887f81ba111243dc76103a2191c3a6834723a5157e1d395691b0637b41e584b91bc51576783849f0946119e75995491bed0e5e3ce80ff842215a204ec5430a823a1c6ab8d390a8214fc2a18d530d8254346ac40998a8a15042a1853f01321044207809d1a42354c2ae80ff1aaa1164b788b5881ff15042a185452522348204ec5450a8614fc29383fd1a45026604c84091cb50266272887f072e119c04c809d080e3a1c2a0853f1a820f5c252848d01fe12e443d40ff83da1114334802d000e03fa233c87f1d0e150429f855f08ce0f5c6a084a5091a21eebce8d9e89771de421c84cc88cf001c016887f0a8a150429f855f1a52079425c84450cd203fe1df96a31d95026643f85450a8214fc04c84e51a51026607f84b9013207dc3bf8444813321fc07f84bb09720e7474385410a7a14fc0fd809909ca2acc6a084a50a7a0efc1eb8de31b2a046ca4540ff88ce21fc1cb839d005a001c74385450a8214f429f841110f6123477a8d791b9213945598d2908ba100469584cd02ae011407f8d9f01da2d7a695c4bf087607ea43dc5410a7e13946a044679d0e16b42088d2b091a119c43d885525420e8c01d8db09a5734ac00383bf271a3b02695c02d1d0e3bd46fb848d08ce21ecae5489987ae36a243fce870a8a14fc293852d07fa3464432cd330d8234c23d1d5610b3511762eb86e50b350e5e201839687f71e6434943af877e0f5c766962b1b550e5e74385450a8214fc1ff8d290a66345c0accd2b0d8234b2016c7a3072e056474385a1000e0e9c20b9273081200b4029805507f60f8c6cc8d831b0e0a646e68e3c872f0ebc1cb8007074e11721cbc3e3000e3a1c43284a3074e0e5a432ce870b42056433d871f10fe226444d88bd11b24ae21d7cd9110ca3a1c0ac83d50cf616847588e510e3e3aa47058ea507c6364cac185891d360eba6c8c3d5000e0f241f18ea117370e9c6ca486587be39ca3d6c04d01911e8e1ea8e5a8c330f24750415987aa056472d45ef87c6364a1d7c5410a8612e495383fd1a7105660ac8419082a102c00383af074e3a1c22e84a307c60e5a22ec3e31b4d0ebe00383a7075e0fee1f18d80875f0e9c1d783f507c636621d7c3a710ca22641f18da7074e150429f8525033a0e5eaa48d8285e7013c9394159800e0e9c1f18daa815b18642cd400b8a8a1504046861507f5001e7438159000e16f474040078b7a17142db85810afe16742be85410a7e002c70f80071dfa0f841e38da91d96588c179840907fa3c1c38f84951a8e35043cd8562800f17142db800b1c3e16f42c0857f0b3a15142a182f3081a10246e98f07053200e4728871f1dea058c3f387ef0fd61e8c3dd889b117621fc31c856d094615cc22c8df7015a4cb400383af1d950bce76e860d10ea21a4432885b0fe221ec44c88b91e0a3a7c1798ef5072e3c1c211871f10fe4a342518287051a37dc72493390d0e39821cbc41702c6374a179c5410a861a6c233846d0922045c6fb82f31d29002e2e2859d07920f8c1ef845d1b2239440058d991db6383c76b84171b862e6c0b48de680171a6c1cb85410a86183443a886910ca1eb43f8887b08ce11b4248800b00061f8c2f7945b1b0e3bdc70b4d918cf617142bf859d0afa36446db8e1310ea382c42d871f117236e495784171b7e3604ac18dca9c27366476b95831d75382e306887524ea18c26dccda71d9253e4ac04db78cf63b54760860d10ea37c442d928911724abc95686311b920a1c146871f082e1194722445d87be0f8c1e4840d270e15f42e28d910b020e94204845c9b23361c7058e172b06384a22ec67b1b7237c41fe845d0d3a3644ac094f91b6e3bbcb828e929b23367cb828d909be30ed4b118da30972367a6dccdbf1d920a646dc445d88ba368c6cf84b908e9117633d80652b0253e46db8eef267211746f888c324f136de38f867b0972372414c8db6a9f33bcc25c8efaa70f19ec1f183c90b0a160c2be85410a861a6c1d28e510812369c76480652c461174200887b0056042c2364f05852e4a0a74dc48909463aa49968dde82b3056474343f58a8a15041fa487f8a8214fcbcd44678a82150c34d846682b315f40ac8e9b07ae0f541e983bf1b523bf4765958109723bd42a1869b0a821234233887f0fa205a46fb803f2b6d3a6e0ac8eb307c60f7c6c981731d5939462a085430d3612247288f0508cd39462a0853f0e3e12242914e21812a00aa319c0930055056672d85b90b0a160c2c0859d0a7a0f5c1e983bf1c4218cc6d18ec51af6385cb158065008239447778e9b07464a8424f8df126723bec022811b09fe00ac07081589d37) (ReplayFast.packedGroup 6 0x63604c84c5027613243b8926502b307b421d850a8277026400385450a82150c29f813b02b22ad46a98d291566110c26283b1031a119c35b84c901ba1da43728b5f0b3611646b086410d2506360ac818c8d6f14fc0ac8541013204ec2a18d530a8a34a426283b115662ad400387f708ce1324372809c88cf150429f8466898b131c26281f30ef21112221ce8702b2150429f84431ac9119e2a181531aa5110e2a0853f1b6e35020acc5410a8605646ab85430a821c1c0ac8d591d0e1b0469c41598e0e04ec04c802d000e3a1c35b844302b20ec423385ff15970844a9146b79596026409d84c903c615ac3ce876b0aca07cc2628707000e3a1c35b83b10fee17fc20483fe959702642a285410ed21de42b581e515961fdc68b4acb813204ec3b4856b03c6131c1cd86e70dca1c1c0038e870a821adc546809c8e0f02642b0c79b0a66158a221c2110ad61da43b5879b099656fc35b43ff813200b42b0413b82762b2c04c802d000e3a1c29e83ff2dd65494a1382130ed61dbc2b2811f0d6e11ec2218589081217fc2b0cefd07a63aca1ffc13b01323a1c2a083ff0ac61e743cd870687ff04ec04c83ff0abb08442b543ff827614cc5658099005a001c74385410a7a1dac3b785610f3a1adc1ff811f088a1fdc22c84770762350c2ff855c95970264743854103ca15ac3ce879b0d6e0374383c3ff08b2350c6b386c11ad11ade2a2854102b2345a1ffcb4f16c21b045b1413b873e02640038e870a8a15042a1853f1aa634a4559813b07660ec40c683ff03ca0374070843b16be11646b0870715961adc2cd863f0842012c02195188d6f150429f86b6959714fc2a08ab3073e00ac08d8fa71a811c1e93985410a7e150c6a98053009254621ffc5450a8214fc694818d0fee150c6a9813b07622acc1cf8099005a001c74383ff0b3635042ae86030d6f358c2a0853f1a8214f436084e11aca35ec3cc978a8abb157477e840909323aca0c6c5410a7e15146948099005a001c3348d412d46150429f8efd09c2358a09dc53f0a82151469485431aa60e7c04c813b088a1de4a59413b8a7e150455985451a52150c6a98099000e07ccbc984cb0ef21b9421f809d87fe166a04cc5450a82150c29f8099013a06346a98d29027612e421f964b0cd22d7c22c8d608277026404e85450a8214fc0c68d291566150c6a98ab50d6e00b40038e870a7a219425e83b307622d6c3fb81ed03ca07dc06e80e116be11646b0813b15961c1c6c8413b8a8214fc09d8bed24e6013c0df85391aca36de3608d6297db2fb475484a51bd92fb62468dc28277150429f8ab3156a04ea233cef5091a12442334b5b8a7e063404e85410132150c6a985451a5221941d883b3097e4a245598ab50d6e00b40038e870efe19a46b0845916be2fb492f8b5b17a651dc72183a7008e01149f98c3326ae3f725adc5410a7e02740c685451a5219a46b0845916be1adc01680071d0e065c5ad4bed84162d6e0488acb8a8214fc5e98d650a7614846db855c90cb10fc220877903e613320c6c865013a026400385430a7e2b2c0c6839f1b922d6c6af8acf17d92d6e432809916b614b46964b5b8132219404e8acb031a372433486710efe150c29f84b92b06356c22c8b5b041e51ea6e4c5430a7e1fdc21f81ed09724f6c6af418d9596219404e8099000e14fc6df87a3073606343fb887b03da2b3c385850a831b02643b9850b10ca02745658dbf0f4610f43bf83b3097e141429f8dc908b214b45b48acf0319372604c88650cd2027456585050a7e14b46b64dc38922377a6dfc5050a8614fc2968d5e9597027427380991b7e3a1c003809d0d6e2194360853f0f460e6c6e18acb10f5370e04e86b710ca3a1c36080991b7e1e8c3b98dc90a1610f43bf83b3097e14fc22c8dc3159606360c6819103c20e6c01580bb120a4bca6e4c6690a7e35aa6e1c53f16cd36fe0038099013a219429f839f09ce12e4237843f2c9619a4753895108b22b1a6dcc43f2c9619a45ad84591ab534b621f84410ee6524a282c5030a0a1dcca4e48658a8a14fc04e8e870d6e34b44324db18326506a696c09d013200b4296853f0a8a3e54267876103a21a1c6988ceb2ece474a35bc09d0a8a14fc68c809d0a8614fc69d8d2d0d6e027404c80070a7e2a4c54b8d4d10f61c2c753846f1a6f14b42814d2d813a34ae2a08bbf8a7e350235bc09d0a8214fc6a0809d0a8a14fc68c8007013202745df853f0d6e10fc1cd8a9310f51ade33487730ef2001c04c809d177e1d743ab853f15262a5c6a48ea708b211bc5a894e90a06322c28586b701ba0ecc2868bc703c206440c982d52e12334ca8580bb06a620c497988f1074e1cb4313842097db11bc7534bbf813a150c29f8d3a94ff3a8c693409d89ca3a1c04e85270a82150c6ab85331a721b046ac409d89ca027404c8e8f09ca00b40038e870a8a150c68a85450a86349429e855d0d8234ac69341598a8a15040ac487b887e1fdc25c83b103da157c28547a3a9d210fa387cb4f08b2350a2afc70f0e26166a201c6690fed026604c802d000e3a1c2a2854310f60ff4201855f0aba34522afc5450a86100c43d83fd0132349429f8d23000e3a1c29e8d2b1a4e1b0468a440390f60ff404c80071d0e151429e8d2d1b6236e46958d1d1a6e100c24f848909461484391871f0abe2efc74b8eb52946))))) (q (q (q (ReplayFast.packedGroup 6 0x1d843ae81d10eae143427f86272b561c9c34c86a70d5223dc47888e3106212ec5e883fd082a106c2858db103da336499e83532806542c6ad8117093617d437544bb8d4e150429f8543097513fe00585430a7e14246af85411aa6001c35c875d03ae07442e385c10b6a4cdc6ad850d07fa14bc2108bd1014217bc1a3835319b2064c6d8847909fd17bea4d93148b8f143421e80070a12002c2a1853f1abe15046a986b90eba1b5435386a907fa4f44297850b1b6232a45e881ed19b24cf41a98d5b262a23dc478882d25c633049638c2c8a13150429f85430016354c003852d0a8214fc2a18d530e160ff4b3786a90a0913fe38b8340887b10f40058ece898b23ec260c84d24c112eea158d52887b3a8c21e446d8bb2560221ec00b087315042a18d56805b150429f8d628017150429f802d0016037421c8b5f000e11646b08669087a11062dd85b50d1910f60fb853d000e150429f80dd16be11646b086692f0e4edc36a443980160794b8f41f583ea2264759418d871a57ac37640ad8ee213040ac402d801607dc29e8007005a5e1c07380e103da0ff49ed843f000e1b542ce857f0b82170c2dd85b508de12e46d88285031a02b47528eb31c0e38dc43a867b051a216c45c95d0815b0f541eb8ef51b52123c0b48df6805b1de400581f3087a133400386a903da4f6c36a85c108d9002e0059265005a002c05697290972001c3b984391b621414645852d0a7e0c045d28e5483eb0f542f740ad9d46002e016800b015a1fdc22084e503e911f62e09273002a166a0fac6690cda001c2a0853f1566358430f84590b82170c2dd85b516be108420e80bf0b8e14ea056c39d00160fd4016800703ea02b423d84b9004e1114753846d8b6a0462200c5b50da90fd633883b1088904665ac83d50c3102b601684e5005a002c26780070d7215040e8853f1ac6054c25d8445076207d40568d751a0a0f54b8b40ad800e002c29f85411566054c25d8445076202b401684bd073a14f43c086210b3616d43468d6108b217d45af8eb31dea100410783d7091e22dc6d48df70232543a005c02d0016001c1fa86a90a7a054c25d978702d635ca1fac0070d5214f40a984bb2f0e35e4247848b1aea10246be400ba5121fdc33480070b025a8c04e86990a820fd455b8abb1ace0f541f185f30bd6002c23e846d1d4911f634c95471b3211b6306945910e9002e00385812d4602741f183d50016131204ec0070d521aac34c809c8017001c35486ab0d320f541f1800a87eb001c35486ab0d32027433d83d507c61314005c3f51d16002c08b43f58d521604aa39273082a367c0298da70916360a08bc5410a863a947548dbb022e11b493e83f4801715042a1847d08323a947548e37022e11b493e800a898b3ad4aa38daa88fb531c740409d8a82150c76e8e951dea045c236887910c621d400583f51e1a3924a638dd2805b001c016809d0ef211f4261c6a9262511f63bc96930cda001c81c847d0b8249cc00a861e88fb001c23e84431d4d027601680070a7a1fdc2228099076207d423e8443073a027223ec5410a7e157455941f5873a17049398015013902b61ce85bb015900b6016926481335e1c35486a503ea1322016c46f000e026435487792d2619b4338802d0b3511be00385c1088716d421dc43b1d5a0f7c759443b87aa0f4c77e418d9d6a04ee1ea8f0c81331de421d84c4805b1dcc01681eb07fa130c220402d802a19a4336877f0ee61de4003853f0996132421c92731d4650ac563898108b22544107925f09fe064c20f841d146e03044e08651069e1d0472a4007813204ec0c69677027606342938007013204ec0c6847d0f3a1d9c74385450aca078410985090886346c22c8b42800f026409d818d08de1da423e800724e6149c007856503c6132c01683b88c8316242c683b107e511be0c6813b0a8a150c2378ea31a4911be0c6813b01323a1c2a2854308de190436087070ac615ac29481e524ca349a383ce870c821b040c6813b0a8a150c3cd8a7e8c8315142a18d1508fb0634751813a88df063409d80990ed659da221c443093212542418eb109fa3aa2221cead091a127c77784fd1df5063604c8007031a0ffe35b83a707fe0f1c1f08d9487ff3b141e58da2831b0634016c099005a001c2ec8efd07fe0f84320418d8a7e15140c68099000e3a1c1dc800f088634c429f85451a3249cc2708eef091a3ab2221c3b9001e588c04c800708be49cc2218df107ae3ab21f9cea7087e111420281f32f26166a0c6c18d027611f4237839f0132001c1f986b724e60ff400a8ea7087d1ade35b8ead077e3b1235bc3c707a63a821f9c13b07fa11f41d8818d027611bc1cf8099005a001c2a285410d6e0e9c9398015009e0154753855f0b361fdc30581ed0a12105438383e11dfa3b5c6e58e1707e63c02383c5450a8236646d48d811b0e36ac1f9c3f30532339235bc6b707a6396a35bc0991ce511f609d809907fa1c1c23e83ff0bb25604233447d82760ff43838099005a001c35b8efd0bb211f2383c5430a7e36e235bc007078e0f845cd802d000e1adc23ec47d07751ade2ec8641874e36a20c6c13b07fa0632233c4431d5a0f5c6d1444387c20f4c6c9418d8a8614fc0c6813b1d0e36fc69d86c11d9d063609d8099098a06343bc843b8ee610e4a8d84c8831b04ec0c681f324c9) (ReplayFast.packedGroup 6 0x15042a18d21023214cc108856b0ed2130c36a4119af32014a08bc79b0a52158a04cc5070ece158a02ac0431c41014e02a8099271a150c29f85450016348c02a805302b212fc25c809914f229dc2a08d29000e07d4b11858902321dbc08b8b470daa241429694248233002c02a80530a7e15140fa96230b1241642a18d2302b212f425c80990a8234a4003853d0daa1c2c296878103de1a5a029c09924e60e9c02781030016015404c9273001e0ee42c493272826013c00385450a7e34640298bbd168a2d1c08b868d082a191c3258d3318ca14840558dce80ab02641ff853f0016151404c8007035e34c436a8ceb023249cc02780550a7e002c2a28053177a074413788eb109a5bbc1a3835518ca193c15d41198a8a14fc005800700a606bc04c86d519d634c426785411a521ae43b081d103b61d5c08c85e70dd6237c41491d3068e5d9c0c9932b05aa0c7465d41af8d521a948d741598016119c21d962b0d6d014e00585450a8214fc694852f00a504ee104817480a7002c2a285410a7e34a404c813b05e60624939805302b104ee09d8007001615142a0853f1a52109c0d78cd103860d8c0e241c38e2e062418682fb068106be2a1853f0a8a002c6918a77000e150469484ff013229e46e0859b0dce189c0c4875d0a7a056418681c303ce33ac0d78d330e6e1c2c323864f0f0234bc63286732716326a0d7c0070d721d740e88757069a0636262872882b308240df413b800e002c2a2853f01321d740eb81d103ba028406380bf18ca2d1409d8627083a05641468297031a334498e832b1c6e20e43e383d701dd06362a1853f0a8a348c53c8a770172030c0ab85411a52370429e87172a2a11c468c818d06c63a7474b84a11bb905662a1853f0a8a348c53b85411a5229e46e080b90186055c06381890a7a056438b951508e234640c681af06160be41a041af9c36381c2508dd6831b0e0406180c7017206bc0dc80df2d12537a0acc5450a7e31940cb8541263a4ba470d8e071bfe0a4470281b91bae128401f8525112e23ba09dc007001615142a0853f1a5213fc04c813b08263e5436a413b80163ad41d7813a813b526c3954099800e16d42e0857d00160464b1181f4805b2f5c22c8aea801700b404e800b000e0264a1687390da9045e3cc86d4813311bc08b802d00161dac3b380070ec2150c29f84cf285a0ff4a158739087e026425c8d3b17a235746af96c119fd045e751802d82b200b400585410a7e06340f18d650f32341408b8d6083c700b413788eb109a237c4148159001615040e881db0a7e34140f196ee831b00b413781590016001c35c875d0a82076c3ab853f042606346b042138f3235941098d0484df001c35c87610eae1bbc1ef86ec8427237c470882911ae1ca40f1c34706b20d345e98cdb24aa0b54aa98cc2831b150429f85431aa600b400580070cf211642fa879f16be1cdc06e8f0d07ea16d42ff4159805a002c3b1854103a2150c3ce815919fa355408b85f511a10566005879b013a001c36a84e508dd045e00386b90ec207443ab867b031900b60058439013a001c01684e50f3611bc36a40ad8426159204ec00b000e1ae4355809d015a1e6c08b84cf09ca1d842a081d10eae150c6ac8cfd1aae05641374117801602b43cd809d000e1aac35c875d0a8207443ab8543022e356467e8d572f3214340a081598a82150c1a38359069a2f3c92a8cd682831cac0a096ee822f002c056879d000e1aa42c085890ed61da426485ff03c607cc2b287f7081210ea056c09d000e1aa400587690a82150c29f8d53262614fc04e85410016001c2c0876103a202b46b0811708b2551c5af9273009e040a056c799015a341208bc5410a7e358c00386a90b0216246b085ff0bea07d47598ef502d235042478df6815b35946b184cf1a825b045e9969f1f5623ac66d884d069a5bba04ec0070d52002c3b5876707fa026621f81590fed002e003853f0016026408b80ad0b021a9c35483b12512219469581590fee19a46a496a3013a17d46a543b18132002c2a0853f07fa3502056c1170132002c29f843d07e602b454983b11d4e0ff443d43b18a7e02640058007076210f42dd85b5266e35241fe80070b76170428686b90eba075c0e8853f0a5e14b42108bc71a9a02842f7835919e902b62378117087a0fcc04c800b0a7a14fc54980ac87e70e7c1ce839b0f4502b6753864107e6157c2cd84050fee07dc0568780887b026421e43b181320ec421ec54100162efa1d8c1170132002c003853f07fa1414696839f0d520ec425c8a93087a527c389855f08fa16ec20e443d800e19b430f847d0885045e04c85430a7e002c69d40998132002c2a085431d4634e204cc4e51d4603fc08b80eb0016001c2a0853d0e1e19a429980990881045e005854109ca5bac7518b4e8017045c07f800b0a66045a005c543087a002c08b85411d46356221ec1171d4610f408b800b26ee12ec108856b099e1d842a085432d8233f225dc5410a863a8c5e741178016001c2a085430a7e354c284811709762f4427f86d50b8216ec1fe841c89ff1a9c35494228977150c29f8d5f0a7a14846be84bb0cd25e1c220c4410da912ee2a1853f0a82354c3ae81d703a2356c6af86b907fa4f242828cd90d520d4c36a85ef0b8257f208bc00b0a8614fc2848d5f0a82354c21e80070d72)) (q (ReplayFast.packedGroup 6 0x142a690d4472a1234826b9ccfd14a9358e6728a49127e354c35e8a5d08a208142868d630c4e192c32389b314d21e242ac88a111ae142c4b78d699ad22992285c2050f12156445087d5073a0e7c1ad978529ba1c640bb8a550dee142a6b4c52f14aa2934360977e9acf0a6ca3f4d639aa6160c2c586050d21357e28685551ab71374526481f914a49b4a3f46bd927e1e742e792c10a6629a42938a55286e25bc28686270c9626cca6e878514c9173ea1b80250732005c1ce841d083e192c064409d86a605e437d837b0f0e195c22980d30a8a14843389405013a1f4c315883110d622c435e947327c639942e7881e9ab335fc52a452b8a5633f26abc4e32999354e1cc839b1aa601cc7c98f7e9aa7298449f8d570f26354c52e4d57927e29846728a4908a6034c6a98a5d040a03dc93688a528e22fc26a9cce51492195c22980d31aa603dc3e388cf2d0629926aac3532a61354e0fe973d12dd34de1ce839f0e1634da69cc52f19f9339633a8ce49a5f289437c8db114a9348652a8cfd12dd33961cd839d01ce111a494c39719ca24a46978d210b2a160c6958d390daa139c6a6c399073e353269ccd2b1a71353691c91e7091a491a69cc5950b061b541cd839f0052162c1048153099a1da43bc8143038a07040c382e706221814156868e9a5f13742708acc9a57191c1cc96c69a4f51ac695474f9a4e1d3c8574d2b87360e7c8d74d2785120a5c88b4d2199fa0e641ce8d21156a1454b5e8ad09a4333f41cc839d09ba146c2878ac50f32191c212874b017e031c386894f137e28d452a8cff8f2e5414966975292530e5c672839d073e260c494851b0a1e26346bf897e92530e5c4c18ce519fe24a422b820509ba0e6c1ce839f0aaa227c9158ee5243648949008d2112e63496334843e9a43260c29f839b073a0e7c2178967131246bc3c786dd0ee222c428184f312fd33fe4c184dd07364d544b984491a4233fa691c771235d33fe1cc839b245648048ea83c519fe05a47c54d2187320e7428d96bd131933fe1cf904d091e489267ec189295933a61cc839b233a469c1e28f6699cb326c4bb4cd987360e743298657088e29b264dd6af19ae06245478187145a07b40388a97149a33643cb80a11952326c5368451018e26e41a4940e99370e6c1ce84470cea279c8a78c9a99c751fca0f945e99530e6c1ce80d101a632a2670d43719b7031cb194cd9817e251a433c0e710cd335e1048cc38286070265dc627083932a6536886713cd326e06389b883071be49ce87850d822234b55413f830604fc0e04bed8fea52aa5eec20929c12f461049690979f2f3c61d84e118492f3e27184dd18512de61a694b08f571eac5bc4bbf893609025dcd78b08f52e9e3498695174b17649a94b9b86ce4d825bbc1731fd509be36e826e96c70d34a9847198a3e08049f74335866a1c625afc66920b12d6eb3a8ade96b3023cb464b45859251d4aff4abb8ce6166c30d907c956f0db40e24a7f89fa14ea47fd6e511fe2e9c1ac8ce291ff0d2c5ee48d1ab3a0d8492148998d5211ea44bc2fd056d18ce11180650736010c319488f8606225c182888e912f1264252905a911f41a424d924a902f186c40b48838f321a5243dc2a108c921e632482b2890b12145bb4875864638ec1394817abfe09fc04b82d0901345848b286e922d1200e06e84028f47191c34947638402144c2ac42a98c360aa47304761840a5a023aed3010cfd1d5e1a3925326351c4e47f9093052a3f22387c809181517fe2c485810bfd1c1e27e847a8d6f147473746ab84060d5405593e48d4f1b6c26d96a48d4b0d2c9e34697852218e4401930c8ce305e41a981a88cdb14640d643b38cd20ecc22245e584fa03842f24641882a1d1a310c49f2c1d0b762478240848b042410c869d021e22b43d0824505b9108e425887108a6195c069942901a6114c42588490f8e232c07a966b0142189c211461f8a96518a30cc5890b021812300c0db04164f322f9c79d0c961a4a2f7c0db1c9a1e74a96841b0d25171e22997788abf036cb9145258d360444aad45098b5e36ba283c361297907360508e1c81e703cc0e680f88a0b1e34423884911c6232c6e386f289ff125c24a901089871e2c0bd851905b512fe2ac948509f112f61a593c702f2532a25dc759065111f61a886fb04c611f40ea81d9065653f418f447d86a2098c37d82c3102e20544168833296e0c7a238c6590f262fc422d943288df1e4c5f8845b28b9119e0fe9420887316ac21c44438bee0972220c223043e0ae221ec41f2ea2109a21dc5a90b4616b4927443980720a646e844058b0e15fc30041d783ae46f21ffc58d0b0a18021fac2232e390fce1c1879d0cd61e021dad47703790ec6670911321460a2c7e940b1806e066c05843af8b56563c7f0426f89c61e3c2fd823901664d1c46f81cb2cb9084e9858f9f033e3ef20fac1f90a8e07a42a68105168d078e10d80870f41017610c805c83bb152c2a6809883af4844246920883a3575411741c3ab1a039c03741af97e24b34b9a41598a2a1c2208cc5172929014e4478882801708049dc400780a6001c272800a822f116468d400b80a6001c00585430a8a33a468a84cf0ec23494a8680711a4e5b045dc40998bb20ed2003c053000e056408c8527022e17042b281e12ae2026208cc00702b21704029800b0a8a) (q (ReplayFast.packedGroup 6 0x2662096cd37004a0e6429c80bf087903c6006850b284e29a2006c50b14d200941cc8017073a03c4096800d0192193c20e400d801a01c452e400d8a1629a40968d5914aa03c405081ad001a29844ee893f01a200942c8820512523a0c07a85130f7e25bc97180c726060a044d98263034904b607880a1001a298449f81ad13ba14340968e8314b903c62858a6901e229742998d52825b142c2998a6881e30034530893f035a2774096850d1d06142c53480f10a5a2952078c93f035a00345308929040a277432c850d273603c43c992fb28ba142ca41859f0d42227c97188f50b9a4c0c307888d14d2244c1c78539256625bc37e88ec834b4c84512412d927e24a410281ad13ba003453086592dbe189c6ad93a081e324fc4948205001a29843c981ad13ba1964068850d25f6520c43788a524da0f4407b400d8a1629a41cc839d0c8e108449f850b14d2005c012855f0a7229343238679014203240e782871492142c534853314ba24a42968a550a8214e44b7817b03fa14342cc81ad13ba03441bf8913071e0e641cd8d5f113e2284452886b0f5e1f549368437086a069407883ad07e204340968073001a2304902455f8a1634ac5344481899e1202285c50b118e1af452e855f12de14342888d728a17142c31386bd14ba0e641ce89290e3224fa494c45b08a229840e78a48918f1af452e8789035a2774494893f01a208142ac88a524da231c05080f48e331c6421049298e32231e28586272de91c662af80bf12dd142e52686bd14ba157c4b78a5119fa295428887190b321e2429f8d2f035a27741bf850b116a22c4453885f11e215642a987270392120c27b450b8d7a29742af896f14a233f452a85110e32142c53087891a5e1b5c46385531142235c39683471251294635e8a5d0f12157c4b78d69149a143438c85990d7a29743c4853f1a5e06b44ee837f11f223c445388b10aa61b5c463c4cf09a25a4c52847198a16298435e8a5d039e5b62285c6bd14ba35fc28687190a1606b44ee86590f12157c4b78d2f0a5e2954526868327364dcc46788c70392217c46b946e9aff19e435e8a5d0abe25bc67e8a550a221c6438d855f12de160c2c88399073a02fc21296b10ca1142e1cd839d089e142a38cc1ad13ba196449f820508b64e6a35ec55f00e225ba2afcd2f035a27741bf8399073a299435e87850b321c6452e8d7f06a6364445888fd11e220cca2089b30abe07f449f80c12e4e107c313850d0e59157e6bf8a650f0a34bc2cc81ad13ba0dfc35e871914ba364448081790abe1f746c38a51029a280a6c8c5410a8a29547518a489aff1c6452e8d7f14a2131e0a984c69aff36440e58d7f14ca1e142cc81ad13ba0dfc69786bd073e0e745128db114aa1504459888527d93646697839f073a28946d88a5502f629943c286bd035a27741bf85990a82240438c8a5d0abe1f746c38a512d5229326c3c147098d35fe1cf839d144a36c452a851902f634bc53287850d7a06b44ee837f0b32150445a885f27ba1d9440c88b10fa60e6c52481cf14c2592c49f978512064c0a697c39d073e1bec69747198b3229943c286bd035a27741bf839d073e14fc100851f1ab6155c44f88a7116a54ec6974599835a27741cd839d0ca6198c21f8a488abf06b44ee839b073a034406a893f0a17592c52441cf87360e7469241ad9b0e142c6bf8a69035a289437d896f0b3236445308ce51492073c2af80c114ba113c97b871904c2189c44bc8970569073e6c38d7f14d206b42cc8d9114c2339452485830b220e6c1ce89b306ea194431691a9235a10ac8d841ad8b32361c6bf8a691b2229843c38ce51492195c2a2896f0b0616441cc839d073e36c452a86f90a3236644d986510c5a52d44788421014206b40e788b10d7a29926ccc50b1afe361c2cc8a691b2229844b78ce514920e7c1ce8db114aa09d41b0855f0182297415b8201089e189ca7545998a1635fc6c38a6912de036c1a9835b144a26cc13a85990595365606082b09b23361c2858d7f14d225bc6c8835306b628949cb89b29b2335fc2858d8712de17bc52e8201272a09845348399073a0e7c6c8944725ee228451287d51b622954a758e311b27189c05084209b23142c2f78a5d19ca5b622f7c66b0bdd361e28580db003e162c048825105a1360e1cc839d2e4d3606048940a9aff18042854d7d87320e7405f8539084935ee1cd839f0a7e150c2a28a7914e2139440f44c787360e7c27284c69af34e247184d758c5a54c26b3c78f09c6154a6b1cd63159a1e4c56a4d638f1a1e3c5644d59873a0e7c6bf4d5387320e7420f4d219a42148428f8a969a4325dc28d898299d309d415b481f82a6131a35ec6dd1405142e6a9893f19ca29240698399073a1af452e820508a2358c2858425014233a44d980c712de207c53487890a3e348240fcd5b073a0e7c40f85131ab1207e2288205103e1552674cd530d7a29741ce83991ac624fc6728a4908a2142c6ad84250142009400b839f050e03240cb8cfd14aa35d45348a4d1252143c0dc8ce923c6418c247923e99d3114410280d30aaa229493680f11ace01cc1b88ce89aeb33f452a80a119ca2924228820501a61e242888d21acc201ec4cc450b840a0e641cf86270c96191c4d98a690f12348445088d70a1625bc67e8a550a221be439391d5244a1234526450b8a3e) (ReplayFast.packedGroup 6 0x223422d82050a821c6c28784bf09ee118c2128919035e1b7445886570cb229c467289e8835f28c45f888a51196227c22d8205071e14b4458868329061b6430685f1256606bc23781ad13ad10965188bf11156227c102839b073e109429688b10dae13340a387dd01a2034c253452d8cae1964253ca0719ca275a212ca3117e2228c4719696834b1b74509401f894e2b3429f89cb113e007c6b18ad50a5a280c21288b10dae28c41cd839f034910964d289cb114a232c936889f10d6129c5668aa1084a2b04287801f15aa14b4490838f0df21c0437e86df19ca06b4540898912ae5ccca3f94151cca520c14d85cb0b3e4aca4c4c6df035a1094560870514821be456e89cb1156213400f8ad50b2a160c2c8858b263e2624b048d8113911b7e2128ac10e0a290438086f9134a272c45288cb113e21ac97184a7159a2a84287801f15aa14b46b18921146227dc0068207267e29449d083470b3e1b7c4ab8d691502518434b945e8dbf28c41c7820508de1b7a501c37906fe06b44fb49a5803e2b542538acd08b626924e5c4a7159a2a842128ac10a1e007c6b18ad514622fc42a989a592ae113c6b48a808967116c3414425884a34e44c444259542129c5668d3715ba0e7c1ce8db114821bec1bd801f15aa14b46b1853f14620e6c9a2889f11621b5c0d2d1af0abd007e2538acd15422484518838f073a0e7c33c801f1b6234dc5208add0f121094297898904024d141a98179113e522496f8831034a51ca212c4a7159a007c69b8add1542146c2ca85830daa0e7c1ce8a310736140c6918d4c803f00342598add003e129c5668aa11582143c5188399073a10944e58cbb140510962538acd15422b042878a3123ba22843ea84b315ba007c1cc839d0c96109405080c713120d6471844b39a56007e560801f0a72262400684a7159a2a84287817b039e2a0425988a524da22843ea8647155a255c06993e113492ab62538acd07320e74b938421139602841aa8e268967129c5668a3109652206215888089674774006401f894e2b345508ac10a1e073c5408a310b2a160c36a8add0a761be45ac8957003e38a455688a3113e1184442888d09ee074c2594b5995ba129c5668aa10a1e28c41cc839d017e1084313864b139628760068a038f120d5c8ee937f2969142e1cc839f23a21294914401f943a1be42538acd1542143c0e78a811462255c714889f111a280c27b8177030229040a1850b0702129c0e7854b003e0e6c1cf8363235e08240a98769037a4fd45ac4a03839e2a042538acd1c52227c1be86f90f12050c0e78a81094e2b3429f8aa114620e641cd839d073e142c5018491091e473c8e2842f116236ae36b91ae94072a84518850b039e2a042538acd0a7e0e641cd839d073e22048d786d7116210bc812848d2091129e50185cf0a66149c56084c7094e2ab22e7d52d0b9d35ce24683bf20a522061cc839b207a123481144a7940650dc4c48aa115ba14842ca85830daa073c540839907360e7c230939d112222042538a610756483425291ba94c30e6c1ce839f2082412c2159036894f280c0e78a810f3a2a84518839b073e04a425382110ad605a41d591fd07ae3e02501c00d14c214cc56e852715821be4501850d15aa0d640ff8d73139618b4a1a4d7394c2280c0ff853315ba0d646b9852715821be42868399073a5c9c31394349ae729845018527158214cc56e86f90a1a0e641ce895703fa35cc2108627001a0d64a1a4d7394c2280c2938ac102f614cc56e8d730a1a0284006835905b529865508399073a003420e841f002e2b745308ce113120d642909134802f009400b93eb284e193c0644da98bf65bfa6d3ce192e1929f6224845514f9368e53c844b1591367e44f886b114622149f683ab03b210ca237c20508dd36466c8845515b136661ce839f116254ec37c8a549b2311240e78a849b0f1b745074d7f942e29745188a4d0bea57ea50bc6dd142d35ce3c3878515a92a961b194a88a87150c2a08aa49abf54b46af4d6987360e74b254d5f87320e7420f80c12c65356e3ce86929ab30d4c9ac4d538f1e28c43778d2f8dba28825cdc6dd12cd2ade518855e94d3031c55b4a6587861baa530c399073a1074b1982af083d171e32b85c69493260c70e8a38946329845248a3094c3134c518c4cf122628c252ec37906fe06b44f84a55956a36c451c4a518f2a1a12526c6570cb229e467289f09493136c5504a31951613845564a258a72260a4eec5950b0616442c589831472270c10489dc940714d44c449dd82862e6a4d9cce513cd2666a4096b292df094c7a1493f946236c455241a783fe05ec0d349298df21e2c395491387360e7c40f48ed81560b6a460c8c12119231ebb5908c918343f41458fc290df16c4b324719835a279a370c64b0c051af60c3833c8abf157c1cd90aa8d4306ac0fe97068d1f193422c894a8b33085c01c808928a5157e1cc914083a3174c0e8455b8b6208ba0e6c1cd001914b632c8657150233944fb42498ba60922285c399073e40a48f4905f091e48f221ec5e70d1d10de102879708ae156c452926d086e01cc1cc839b2c7510de0e784370f3210f432392c0887b213c99189e0886f4c8c542443581420eb63139758834b0a4c37040f186fa0dfc4eb400d81e229741cd800d073a592c5248449035a27745018a6504de)))) (q (q (ReplayFast.packedGroup 6 0xe7c360851b094e41940d682e7050a465488c8323236a06e420f41af8a1a007c09687850df60dec51884d902322a5c29f846303d606b453681af13cd1366286852f003e04b421e84c1801a129e37d820716f1118e1a6933e887b04b400f86c10df616542c1800b0daa0e641cd8a17156a15040c0843d09ee4f742318ac9039e29e4253842f238a123c25fc1432079129e3c286fb06f628c40ac88b288c71b043c28d7e887b285c518889102b3238cb4f4053884a014c0ac41eb946233946b481cf13ce251c54f8bf10cb24dc20edc4e70abd04b6005810d131a129c21e800b021a2634096801f1a5e2a8c1bd853f0f1e12fc56281810a1e076c44f888d11624fe427b8463150a33940f5446388c6184428781db1146238c491838f07320e6c33186570cbe10bc4fd8ad9035a0d244e98d530c961b0c24692b3238510f6005810d131a34e421e44bf8016043469c898c887b002c086898d087a129e0388ad0887b002c5628541021a2634096801f1a5e2a8c1bd878f0a1e076c44f88ab116207ac42694c5035907ae0f589fa83b71e3c5188d910aa504b61ce839f0dee1c146458ac4821b003400f800b021a04b4568820114621e3c1bd8aa303b6155c455884d069653120f5c6630cb22a140e78ad8825b007c005810d03d604b43c8800c83d70e741cf86f70e0a5894562412d803e0dec005810d1546076c697839b073a0e7c0f58a8519ca073c75189fb15b221942a18ac50cb204b455841eb803e0dec005810d1546076c697817903d62b642e78527158a10f44fd81ad0cd617bc1a5895b11da17cc4e9443d8a8a0dec33188b510be10f20f5c545003e0dec005810d1546076c6978657116a217c0f5895b1abe149c562843d8e1210de2638ab083d7151400f800b021a34bc1bd8657116a21c406984c727522ac20edcd2f14620e6c1ce839f0a1a145c28e8ac515a252b42818ea31abe173c0f587710dee2a144ad8ad9099a151432b84530f1a2ac4b2488b4821b065c005837b003e0e6c1ce839f0df61e14086850d1a4214642908d5f0b9e2a3c08c8947153e52b42818ea303d607b43b88a6d195233642668545116a58c4545410d821a07fc006410d821a35ec21b8a6d0232007c3c281db13ce06b421e86570cb6197c2538437153e06b448b8353003e1e1437d817914620e3c45588fb0aae1cac9678d55152e1aec45785ef1176251c4768634894f0d4c260443d8f0a1bec1bd8901048b2134b0341db86a61bec0bc837b07320e74331890111fa1f6c46b81a91b263552086c43702320d4c00f87850df605e41bd838f19ca35a40e789e7128e2a7c0fe80d10cb210f40ed89012d5a1f6c40e883b0d7e06a46ac9303058e542c0438037021a09b4122951c887b28c41cd839d073e4a6454b8ea310ca10fc2a1865326c910de00f878506a61bec360872b11f62134b03800c801734dc005441d8922142a0e6c5f5250d04b6b538708823319f400f400b8016005e1cc839d0a66107c00b841c8017007c08c812d156a002c4df81cd156a1c6c0068a31086e253a0e6c6491b05002e3c78a3107320e7432381cf14ea07344a784211afa1074050897f0a1a05e41a7800a839b28c4b61889f11564b8c4269753035a5d0c4f6412d8232007c0968a170c8e1c142a0879906420dec1cc839d083a10842868539014200343c88a490fa64fc4458412d839e04b40e689770a2629b4224800d06964ed20e6c647146214e46be8c9b128e0dcc0068cff137104b6323812d0a722adc1b88d26825b143c00f878f039e191c38285410f320dec51881cd173625cc4b3812d035a258c0d7c6631162227c2248552825b1e3c8ee88a3113e238c45880b30ca610f208cc01f1462358c08c8a9f15922af426c850f1556286c09685531146238c00686dd14624cfc377834906961ae44e394f7130d04b61cd839d073e219453e41199ac61c6c1bd801f14620e3c08c891d156a069429f812d14ea33946b489ed129e1964102845b17e211bc238889f274217a42f888b10dfe1c0c959412d8a7e06941bd8657025a22c437f8703035d07360068a3121b506be2278657123a1c6c0068a312e1a22ac42688a51196081c1c7926127421a141a485e90be24aca096c44f146212fa08ccd6306f6007c2a08705035e285c54b8a4d116a1d9442f8819039a15046b1801f152e046454b8d63003e0e647c98da30bea35fc24691d6823315045268a17116a217c45888c5023228944c18a7907320e74096841d12a6189cb35442588c259ea0e6c5950b0616441cc858b07360e741cf8ce51ad227c44a9930304c6270c3278865083a2a9c2868708835f358c51881af084a35a40e686570cb229b44f0850f2b9e06b20e6cd63035e109400f84a7089e0734296867d8dba282a296c7050a820dec51888b1097f227cb86800c839b358c0d78425094e113c6b487050a820dec00f8a310a1e154c44f88b1025a2e6c2fa82011462154c45087d507320e7433e8627039a1082253cd6906f6007c5188a070dba3c440968972884b1c142a0837b003e0e6c1ce839f128e1364287894b126a1b7421288b1113e359c22788651285109632b86591286339449841af83021c142a0837b003e28c4102845b17e2227c0d786db1c5a10920d7ca3117e2227c2a0801f035e282c36e84259162195c32c89b314d906be5188bf1113e) (ReplayFast.packedGroup 6 0x229c2a781150a8a0e6c1cf80f113ae198c6d588b4839f073400f8a3103ae00d41cf839d001629146d88ac50a1e118c45188e31aa5073600f878f0a9e04542a2803503ae002c518839907360e741cf86c1148a34bc6d88ac50a1e118c453843d14420df40e6848d09e646e421788b4839b0e7c1ce800b148a36c408a803503ae16542c186d5244a142c29d814314c1045608a81d70016007c1ce839f039a0f0c51c8a5d142e2b440e78db10f0a2b2455a8a4d0bea150437c9286878707341e18ce5003e28c44fd8d69039e256c56c85f508e10f0e518801f03ae00d428d84631146238c08a8ab7006a007c518839b073e46bc36b969e839b045401a81d7003e28c45428a790a36118c45188e3039a281a1c7c46103d712d40e99384839b28c408cc6dd2d3d045601a81d70b2a160c36a8a3107320e6c08a81cf1f263dfc8e0968702d2107492e4115806a075c2ca85830daa002c00f839d073e2a1451486c11b6248a453a8461098e29c201ac1d70016007c1ce839f023228b45518db10f0a2a3c2a086f9086e00d45368ce5039e279c54f8659039900d60eb839d022a0e6c01a843323ed00d625f81d7003e2a8c3c2839f073a002c5168db1151e1be408a84370a82046448b85950b061b541c7839b07de0f0c35f86bb086647f427592010a6a25dc0f586570cbe198c2188a9f115a129c4f385ef10a206b44a383a32c1e0d6401a86a083d710dc1cf839d001628b46d88a8f0df2150400f8785023228c445a888910e212dc0f543c394620e6c903842f078657ea25fc1d7022a0e641cd91b908670eac0f5c4c7151504561ce81d7073207ac8e381eb03ae28c400f8aa3073e0e740058a2d1b622a3c54b851108c6227c435888d27ba075421986f909ea04542a08785023210dc458865f0cb6228c4718917071e12fc35f86bb0fc621f46cf8468897f007c5518785023228c453241eb952e07ac4bb8a31003e075c551839f073a002c5168db1151e144423185410f0a227c37c8119086e22c433189e7035a195c32f865b1142235c48b85950b061b541c7839b085e10c426c84c1097e007c3c28917071e1afc35d88ad10a20e8cb0780352cc618044a344d987320e6c8dc44c18df21e1401f84a712521c9c1ab8f08894f1afc35d937483d70e7c1ce800b145a36c45478541003e2a8c3c28a3103ae2a5c2888463113e1be408c8437116222843ea888d0b2a160c36a8197265e14ec0f5443786f20dfc38c41eb873e0e740058a2d1b622a3c1f78511122e007c1c783990736197c2178663237e48544f386bf0d7606b44568e2b10a24a820ebc00b003e28c41cc839d073e001c0eb8119145a2a8c6d88785151e1be421b8a9703d629b422884a7128e25dc29d841f01420304a78835b137107ae67281eb06fe279a253c39f073a36c4547851114620e64228844f128e2a7c05f84210c4e192c50e89b8886f131c0eb8aa307360e7421b8a6d039e592c54f8459128d10de0038a8b073e0e740058a2d1b622a3c37c801f0f0a0464518844b089a2a7c4a385ef13ce0dfc33188b511125a7450541d78b2a160c36a843709b213041df848f14620e641cd839f094e075a260c437073613642ca85830daa130226cc4370b2a160c36a8a3107320e6c1cf848d094a0efc1eb81d7206e05a47c044c1873e0efc90644a787ae40f40b48f86886f10dc260852f098210dc25385950b061b5400f839907360e7c26c86c1158a14d456884f7237610ac5428d69039e256c22d8ad889ef1b041cd839d073e12442308ab110ca050c4408a8489b316542c186d507320e6c2c586052381130621b84a70b2a160c36a839907360e741cf8cfd09b213048f7932523ca13ac53a841f039e336a260c187003e0e641ce86c106c6107ca8b8ce112b6115c5684437894e16542c186d5003e0e641cd839d073e10dc26084d909ee1b044c694110a2e477c8df846108562ac44328a8489ef0e641cf91ef23ca13ac4bf8521282113662ca85830daa002c00f8399148a28d4360851523dd13062ca85830daa002c00f839907360e741cf8db11a5a291451486c1264910de25385950b061b5400f839907360e7c21b91e523761b042158a851ad2073c4ad845915b110de2ca85830daa002c1cc839b073a0e7c21b9325098214ec6d88a29147235a40e7893908b628f2260c3990b2a160c36a8437073a0e6c9928527098e13642308a751ad2073c260894e89b30e641ce839b264a29c46b481cf0d1d130622c864c886f002c00f839d073e1b045228db1158a14ec2308436894f16542c186d50016007c1cc839d073e13048e491cf0d8212242488a45094e40946d88ac508c22ac40a184c70a7513061cd839d073e130424683bf23f113062ca85830daa0e6c1ce83bf23f5129e1cc839d073e472c910848d2445118e3c78552887b0e641ce839f238e123490c41af873a487a096c70d06d243aa086c6dd0ddd009604886928017002c0388024801704342ca858300161b544bb812d003e1b041cc839f268204b4006834d003e04344bb86c10b2a160c00586d505fe28c41cc839b236646ac8d18169078a3daa012c025021a007c0968983098225da014c1c924c5009609681af19fa009454b8ab50a2a10f2012c1af19fa04b45188025151e1444231800c804b007c09685950b06002c36a8321005200942c88399073a)) (q (ReplayFast.packedGroup 6 0x324a1389ef12c202842ab8583135103e60d18371017a26a44ed80bf125e068c0dc858b0142168c2ab89f90b2a1e2cbab884b0f8e173c4f7947f13be03e42c8933c81f302f44d489db0f1624bcbab88491196212c3e38557044a087c11089f30c5a4c2422d900f2126432c89480f90d02094cac845cf8b46155c05e89a913b650dc75189f313be18b42e345a393b6081c0ff89ef00e225822cac9f913d6276c0508557017a26a42ca862d13e6168c26189608b4727ac4ed8557017e50dc49789ef0a22115c9da459593b61e2c05085570cda2584785851100e227ba2c5c0a10346155c05e89db0c4e162c4fc878b0b2a25841ba81ff03ae19b44f5459593b6162c4fc878b0b0a164c05e8651082602842ab80bf286e24bc4f796b310961f1ca3f89df0cd21fdc2c8c0cb08ae503a2c5c1a30b160dc44b0458b817a26a44ed864713e6068c39e841b0142155c0118015032e5824064884b27461f644f785839c6227ac0eb89d9275a14744f2455fa13e3f320d1c557017a26a410f82230982068c92844c1843e088ca6a41a38aae02f42c280230b2600540d189f30ca21c6c20d9135225e157c4b084c10191157e05f93eb125e116c4f74557817a26a44ed834906ae276425f89f88347068c4b09437017e27bc4978457225d068e05e8023002a065c064841b0c8e54b44fc89ef0a3e44d205ec21f044602f40d181148a5b087c11182b30562189c050866c8347068c1b789f8834702f43258347034625844ed836113b205e429689ef0a3e340c05084f31c4d14b61b089d9017a1e744ed864b2522340c4ef80a1018224bc069844d28cd13ce3ea8845298911063138d02848b031c325844083470db41c440bd817a09140d194f712c1068e122827113b202f44ed89f30f2a089410f81ff02f20d2c1b783110252498442587d9034509c6112822306d24d3a122c9f913b609144b0835903fe02f4112821f289a212c3ec8271062204a427989d903ae27ac28c81a689e7276c1ac81ff02f2068e0d180a12e2509c64fc89db048a25840ff944d1092232c421883110961f6442388e306b227cc3ca8287121e0854110836113b205e4a85947313220ffc4ea89f50bee0b5c16c86dd0dda1b0435f84f304e2195411f8e2f2a7509c63f187e5260a202c1388001010e04d40d144f38c2618a433f4389818e5c4a122c0bd044a087c1b68143062102f64ed852b13f202f41ac834d12c214b44ec40bd93e614ac4fc86b913b61e5410f8223048a2584296836d13b213cc37d872911f621341c48203125e02f415842458a5627e435c89db0aae27ac12285428aaf276c4f9852b13f21ae43ca81d713b21bec2ab872b048b091447d45578a4227922a1c519125114b6112822306ce1af2295c36f09e9142e0508d028a07193c15c44f7817a5c4a27ac21f0446193c15944f3843e088c31380c70571136611090ba8977087c1118d94863b12ec18e44c78f0e35d20ebc19303ad13064fc89e50a3a509c4f744bf844a088c1b2934e896f1e4496944b58f2e4b4a253c78b070d123639887510e5d10f63c780b2886f176c99a443389725242218c341067a188c232442f81ba041a212c25704b241c220ec5b10b4642421f7d00909fe402a1e1c8e5007a38321cfd15f22d240144799088873b0124041439b8f164c1c1c3439996ca0e6c1cc978e80bb174c02e439b87323db41e38f7087330f3c1f083db23710afe28b85210a3a3592109c21320a9076e10081ff03fa2cea0ebc22504461c5c1a241cf83fe07f449d41cd8a3e1cb20d7cebd2e6906b622d9450834b50240f6890682b321241c241198f2e369a08ac64b056503c63718424806b034c228937b2d85007e05582631f65005e3b98748801b0de40bd82be8017003451881db00163e4c4898399073605cc7bf400b87360e7c0a984cd0ef21da43d1800a801b005c005c00d073e0e740058a451b622b1401a801f1562118408a81d707360eac8fe401f801a03c42638ad0801b003408c8035003e1b040eb85950b061b540ac84c70359003600f81150a8a1e1437c85950b061b540eb80350d820464775800d2efe23c40ac81af085e22c436e86db098e283a08cc00d006a007c360878501e204542a281d70b2a160c36a800b07360e741cf8a3914ba285c6d88ab52efe481c4788d99085e487a006c0f1006a002c1ce839f001a145452a800d0a1a00d428a871d0a42007c3608785022a15142ca85830daa002c51885cf1f2604640d28abd0cae17d478795fa82330e741cf8db10a5625aa006c00d0b2a160c36a81d7006a007c36081191dd606bc08a8159085e1e142a284c7035a1be439588f111621b6c6c341ad822a002c1d5839d073e24fa0acc39b240d046601a801f0d821e14078800b14620e741cf8a39142e36c455a86f90e56056447b400d823203c400585950b0616442c5800d06b20d5c4c189c3018e277208cc00d098e0d6401a801f0d8204540eb85950b061b541cc839b073e476c9039229091e35cc1d5814312f503c6518801f03ae00d40e7851b08c6228c471800b01e204644ff40f19462007c0eb8035039e146c23188a311c604641cf839d1b6228c400f81d7006a073c28d84631142235c0e6878f14261be4bbf872b0c4e0d1c07881ad06b20d5c4b389ad018e33a2078c01f0f1e073c01a8a3103ae146c23186f9156e) (q (ReplayFast.packedGroup 6 0x19f4002d06b216242e49868615011a1a7c40392851fca208c3f38307000a433233ec05303ae25f411c82210d021a3c208867c8d1f075c1908597044a009c10f82210446439c83790b5219e16ac307826908f64392340c413217d19fe1128223067a061c32a971112bd19f62b489810a2222a4b2d93dc800b001446e466d8076556232ac053044a088c19e8187073614b431a823903ae087c1ac89b114a6146432a82b1044219b420d90c68cdb0c8410f8221044641cc85b90ef0822439c98692850fce105c12190de8cab0d644d88223043e578a134c6a324e209a231aca0106b22592296c99706b225721cdc0530c6a0e6c11c852d131d18d61128223067a061c19f86f703ae087c50089ab142225940ff85190c6914b61128223067a061c0eb8997133625743c581ff0a5918d626185f128690e6e19081d7044a088c19e8187044242cc0bb8053073625b44be878b070e212c421885f25c64e4431a890327b918d628a89748737088410f906d044642cc190839b21ae18d486a840f082a434c868930d25f2090a326c1ff286918d61128223067a078419f876703ae143428f85190ad22aca1cdc221043e0c840eb822504460cfc37b833d030e42cc83695e3136226f44af851903fe130c1cd8f0b007216bcbca8c0a835b189c0d646138eba52d22f8c62701420ae22e8c969015624da2e3c26d0ba111061298f44822b087c11181148847032426040bd8142110204ec0c71a05014e05e8053013a1bd42e3864d08a2184c4aa409d8be202f404e86f512550fd62878a4a813b02742f88996813b014c10280eb0a7e17c405e809d0442088c3cb83f50caa19b42e794c5084654dc1658653019618d4502466d87ea197e1128223223e0c8c87c46558c26267a1fac0bd00a60fd41128221044654dc97e82cb0ee65b4c51d464d813a088411192fd14f50fd63cb8205013a08941fa93b5298a108c51381d714e6144c28889712d362a0a211c50d08450fd604e821f04460d1c1fa8a270c9a26bcb8982b30142189ca3e464d843e088c326947d05220a5c83d464d843e088c147829520f5014e02985f1133918d61be82250442088c3ca8203223e43e48608325064f0c9c189831526c9184e110822325f917c605e822104464bf42f841a396c63c2c0d1461186e2335a300c78b2ead17c605e809d0dea17c430085c712aa114453d46018b0a163410f82210c065df22f8c0bd0dea014c10f8221158e171c1ff977c8bdf034c96945c780a602f404e85ef0b8e25422f7c053017a027422d845314ed174e49d89370696249a2e7d415276a171e22789408b47089411195b48b2b165455989810a2e2a4a2cac59512fa143c4ba45958a2614745464591869a26ba0d7c2030f2a06ba2c5c58b12be0d2c4d7458b86920d544b44583925a26d44e289b112be273c3ca82031d7a581a2abc9b114ce0d4451144af936a0d2451343f5844a088c19e833f03da1dcc1fa448381560d6c26143b18406171a0d1c94d03ae24da07cc34d2d650276073867507e9014e03880bd2a6e1dac1118221059607942b480bd0dea54dc11094ab04464bf416580cb03ca08940f68773068a07cc3b586530b2e009c00e821f00460054286856b099e4fa4293847b01f20ec425781a30142032420d828705660d1c0298a89155e28bc48d8979013a2aa2029c0bd2a6e088411192fd059608940f68773068a194c0298a33090625a2029c2870a8a02f4110822325fa0b2c065837b00a6262c56b8a1f03fa05e4229814d0fc1014e1bd8545017a54dc11182210596032c32992fd0df6014c5468a9b12ea28240c0878703fa5292029c0bd0442088c97e8053123e25f455c809d83fa0272029c70900a6060444a89650fb654ba257c959126624dc4a6894500a625221d8ca83140a29ac5378a2700a629ca0d1c1a3076225944b4897d12ea014c4c543b1876228cc241c9fd145628ec521837d0dc61e1cb5443b1843e16142c982230762189c32882b1068e120c50c8ab915ae014c54d448383fa171c533817906f607f42a286fb0f0e355447c88f110e2077c45884af1cc90ec610f82231fae340c4de89cf135626dc029c6e300a5068e10f8223155e28bc4bc835303fa068c7eb8d031375068e55486270b8e293a07cc7792d7d02f605e89a9043e1614111801501f2120c2ab81a30c8e160c1e992730761160e24181a30c8e03e405e89a9043e088c7d641a393e6068c2ab84cf090611542b089ee834702f44d489db034625844f98557090603e42c1892f284e27bc26e89e48b07582442488cb0f2a087c11186ab07ca3f5c31386808aaf068c4b0848301f202f44d4855713de509c49780ab0b0627cc22c8fc08b07120c2ab89ef01f2161400a864724e65c6a2abc1a312c2168c2ab89db267e58bc289845508ae11244f589f3125e4ec44ef41a389060dc40d144f39f820a2c844448389e603e424189eb0a5e050c5e8448393f2120c28a89e4890727e44ed878b0aae168c930884511ae212c42f84f3034602f44d48f0b125218b44f9943713de4cfc241836313b1120e4fc8181270a120c4f244f3817a276c4b0855713f2068c1ba81d713d614642d184f30c4e3c2a279c0bd135203e410f82231fad03e62d181a3017a03e4279859503ae0dd2279c0bd002a008c07c80c90aae276ca1389ef09e602f400a802301f2) (ReplayFast.packedGroup 6 0x509c00241df89ea03ac1128223000a4d3c0118015067a032427681df067a13e416084f503c214a40bd854100a607f4068837f0aae1ebc42183848aaf26ac0a689bb04221394a91452981d6008c00a82870192155a27cc1df058213d407581e10046005419e80c9000a14a42ab89bd0c8e13e22abc1fd00a6034410f82230156185ca614529800a0894111934f09db13044d741df80a60b0427a81fd01a207841128223000a4d3c1bf82210a5215040bd84ed1476286456987050f221b74b59884b299e077c18990ba89db05ec2a084e900a607f40688225044600149a7837f0b2e009c32c8795278a212c42181df25c623d42ab858b13fa171c18988b1231213b423d91868b17014c32c93c510864b8c47a930310621e542a080d106fe534c9628327135611642f84529858213d40f080050a523954299805303fa13d49e2884325c64c0c3ca8659000a07843cd822504464d3c1bf858b157e28cc50886dd04c622c44de86f72e15162e27a80530cb200140f084f90c4e162a294c0050f3628645698ab90f221b7438585292d661d2442386b911c61bbc26785628b171164a0345578a66001227cc79b28a90b06075833d044a088c002934f1446008c00a80c9058226c227ac4f506960d3c19e89b089eb08941118005269e288c26cc33d0b150e6e159864f00090a76511817912d907860f080050c9e5dd40f0c22103c20a7485d89ab00a608e44c7429d844a088c002934f0b1626c20f0c1e1044a088c002934f00a6098c51b8225044600149a7805304c625a414e835514450a76111821f24a20894002934f0c8e28ec22a912e83c30a741128223000a4d3c19e81e113610cf627a8004853b08941118005269e0cf414e8a22867b088c19e834f21e50cf61cd834912d90b061a784c0853b0a1c1128223000a4d3c0f0c58b21e500160118015000a0a1c2ab82c108460b0414e850d03c2155c26c800500a60cf4a9684f904c6288c4b48a3b147e07fc32c862d0bea5aea27cc5850b2600141438651058207842ab84d9044644343168a3b130a297ca3994c92c0d0cf6160829d03c213640028053067a25a428f8a36898f25b428f8a588737088c87942c180a60014160833d84c6088c2ab90f285cb296449d8451148d0b0600281e109b20a7414385850b260b043289437146e146c515429d800a087c11186a103c20b94511829d0aae136489a85350a5e28dc51982071e150b962ab800500a6088c340429d83c2155c002805304460a74a32896880531bec3c58b63005250d214ec2e503c2155c26c800500a60a74511826302f2510441c883710621f6440c88f12f0a131c49d8a5f2762517c523429d85ca07842ab84d9000a014c10f82232c0e212c42188450fb24b8c418880f28820a7419e82930c2e0a340d5909b0a4e105c51b8a2b212e126c99f433d800a014c26c960710864b8c422880f1062510414e88d710961f6433f855709b2001410f909b05160e6a14ec2e503c2155c002828700a616142c982232216517c513833d221a0a7432893b10ba10cf60f084d9000a0a1c10f802304460054316861714760324208880285cb07842ab84d9000a014c10f822309f20cf400284d90aae078427c805304460b94511868184c6442c33fc67f08360b0227cc05312da25f44b486f904c6534c0c0938b107220dc418898510be206442184f928be12ec1f6880312e10cf65298a330f16098cb16919f053241da172c17b0aae1364002821f04461e2c0ff82db05ca3c2a0f0c68f044a088c19f8767067a061c0eb84d903c214349d183158d02147c18a41e1844a088c00281e109b20cfc37b8557043e1a7c350c62724a11a7e3c5872d11f621341c3468f800a0894111833d030e155c1438023002a108a340c97d0a22260218ac5191565078633f81e10583001410f822324a107861128223067a061c050896d09b2075c5298519140207840bb833f0ece1bdc2ab805306fe088420d85692312442c86a8a59062a0b043c48e348cff155c26080048aaf13640028287044a088c1ab835b0aae1af44b644d9800a08941118a6709b20d241aa8a430d7a262a26cc053134e136411c8a1e8be32124465884b0f8e014c10f82232e6617c4b05467d8dee1be437d96d08b8f210c971884b06fe034410188f50632077a25dc78b2d66581c493448d8652171c195439b844a087c0d5839b09190c5e112911a800b014c0028317132e26c451184bb0cab1644309c239140116461128221044642c419190b889775c4c4cb80c10c250c5e33e84bb00a60c5c0028221139e164432a467d862e001433f89cf0b2219f233fd7130c26031caf94613843e007411080152176420412980831e890c5e002805306fe08941108223134e263c4ca86130f1612ec49590bb1caa43cc88d80d1040603e416083251096210c0ef953b062e264a046c05314be294c32c808c8b2316444d846038c065e0233ec0530442195685d8635847226aa309c9a7069a2652296c0c712d10e6e09494fa811b1e1c3094005844a088c0eb833f067a1bdc3b3817703c2061c0468a671586262c0ff8005073613e428685130ad22b3a1cdc895109a0e343c88ada800b02344d38a1f0642014c11c8225043e08841118005217502361128223067a061c0f08177067e1d9c1908053043e08841cd852d0c6a08e432a896d0cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdac1b98a371382098c09c945f07da20547ca883329a62aca0efc053000a0d1c10f82230f2e4b2c05086c315060dcc0ef89b48d87014c00283470d790d9e002834700a6291c533836b06e6288c4d882630272517c1f688151f2a20cca688a5284930d9c50a8a01000a0d1c02994c5276a212c421851b0a221f1c43892e3109e29ac0398053043e0884a3090c528be4e44abf88690f624b641244367800a0d1c029836714b229dc3c596b310864b8cba4899c86cf014c002834706ce5cb4a6293b51096146c3e38871109e1aec5354367840a00141a38053148e1b0c511836703ae26c4529950929d6227c45292e324da517c149947e8d87298c02986630cfa1e2429f837f000a1b74480836d103a5d0c4d8409d8c96027235fc05312aa1aac5638a7b000a0d1c52f86bdae5a531442587c710e2213c35dc3cf21891aae03886ab14f61aec56b89850d7a2ae40eb8a3b0df605e452f895500a6198c2a28005068e0dfc3c584bb108622c42e38a188d7b25544c281fd00a6034400283470df2146452f878b098650d434f80a10c4e340c4e246bb8d562554038898503fa29ec00280530a56271405594490f7e4b8ca2f826306ca28ea355d50d043e088435596f725b224aa355c071000a087c11096f70d560d8496c805301a226544d3899728ce0284b8a46abadee008c00a80c9043e088411190f921123f0496c828b131d1a9e03d8f3a8d474b8c149945e8d4325542268a7a82eb053c0ba406d80da4ada34fc0ab281d189604f8625050114c61b881890a62335a347d58d251201ba340c45b040a4df22f0c58d0b0a18122eec5dd0bc1002e00588d08cff002c55d4673801652ba02ac00b00a91176005845c876b002c1da465f80165ce232ac00b0e7d18860058ea68c2f002c48246038016543a2f8c00b2a2109de00582768ba7002ca89459b801619ca2cbc00b0e29164e00593488b23002c961414f8016053a0abc00b02ad00ae005802a8b17002c2cd456d8bea54a218ec847108620b4418831c8ab71c7c2b64557843e0884bae85850aae0e9c84145578582087c84a852d000a129417f8fda8a5b14b410f80050ab60bfc2ab455b8442001417f8fe48a5b087c110975d16ee0b0402982250a5a08e42ad803d04aa449c95491828ab7089410f909120fe36b484a452d80a6089410f8221044641ac86490b92162433401e869d021e55e4374852d11a6098cb1045579fb609548064543800a09c41b989688a6f00f4296c69d2a9914a600289ab06de287a27cc005068e014c13189fd0a520d8c0eb8965142213e45004529800a27f41b28a1e8a13043c34e8bc28a07242c48a84c3123d13e60ff851909860a4c78543138626108227bc7730d290cf6100833c81f31e2c07c44f586b2150a253c357094d13ce3c58b6289db196452844d98dba36a2261c359098513063c686a6895f034c9f044238082156a203d28b1c010ece07283b287ff00e428443f58b5a18821f9c2032e690e6e2a383f28713001c73440df80160af402980de867b1e24a4443258f225a5a18bc79101650c4e213852f080d0b061808004848b5b2484441e189e643e20efc6471fad06b62d48630822b41d4858825301063d02002c053044604540d6946503c206b408a81df00a60dfc122842307fe15040c082c1125a03441028317014200144da866308a251fc3f087bf25c620c447a92c5062626aa002c1e12862001218bc00503be14e40f086470b0a005492b42c1800a07843cc81df0c8e4b5c29c80230b264f3c05f972e83c30b040ef84f703c2045410f858504421634301898e8583087c111839b022a0c5c0f081ad00a60dfc1108223125a27144d880d10cb2080c3ca90f3217639541928327135507860d6811500a6088ca3241ad822a08941118005269e014c0d68937067a26bc0f08a3b144613043ca80a108b24b2a0f0c225044600149a781e0835b077c1128223000a4d3c10f80bf035a140c4d741ad83be02fc260811583be045405f811503be001429c96052a2d04560d682c107120fd41a48115131d108e002879903be091432392d713790fd600281ad0f32077c1fa8a530c8e4b5a1fac1ad022a26c42118a5903be001410f82230c8e14e41fa874e884750dc0ef43898582014c32a84230712197c16043898712114400281ad0f32077c1128223269e09143239291095d108e0d682c106920ffe0ef8245286e27021c4c2c1000a06b410f822312760d2443c892c858308941118005269e06b40f0c21f03c226bc323925085733ecc1448fa883c3077c0cb8225044600149a7821f0c9214b415c41ad87fe06b40f082c1132d07860f081ad07fe0b044d041e1835a0ffc1128223000a4d3c160899f03c22652160c21f044205ccbae41e183be0d240f085f70712263a0d6c2c1000a0ffc1128223269e014c0d68a230b22184c4cb41ad83be001429b8423044a088c002934f00a606b451b8937132a034497341ad8f2a014c10f82230692164411c899d1256263c1039713056602840d6442380a6087c1108a151266264c068845b26f212d2160c005044a088c9a780531476267c2c88239143107861128223224e0c8c88041df83c20014a1382c103be008c00a833d0846257a160c225044600149a781df09b225b20efc33d03be08941118005269e008c00a82c1125a174c21142c183c2) (ReplayFast.packedGroup 6 0x194ca9d85c7140902f628c8005068e130c05e8f0a81ab00141ba81d7136a25c45418a47090629ca04ec08b12aa035404e80d51276051c4ac8941011625540d18207286e25420d1c92d12761e2c09c893703ae168c4a687670ee6068c2868511291e25420d1c93b0f1600141a39261108a235ca8f81a281ab24ec0a38959128200141a38053124e073c06a892d06ea075c25d894d1086146426186a31e1503560a38941000a0d84493895912761e2c029866301aa24da0a3c035128254342248950827300141a3805304c6541c930408b806a11642258940806b00141a38053027206a40ef808b06ce00d2045c20501a21e4c32c887310d61f2444f88c501ee2fc41f28684806b04e404581df148e06a410280530f2614fc32c93b31cca09241b9803527364e8427784f106d500d602980d1006a1a041e88e40806b014c1f882050a2613bc278803528fe0c5493688a52cd900d61ca820500a603443c9853f0cb200141a3837f028e11c4b3680350b3e227ca21802f00b64b8c41888b10e1e1234163414787521e4c29f80530cb20dfc26783cd0d0a4a1c46788c50dae12a4ac992e3028e0c6416343f187e2081406887930cb24c0c671881b25c6229c3e388c50ec603dca9e8685005e167cade43738352077c10281390f2614fc029821f044611bca2e855909de13c418a80a11e7e0dae26783a900a619641bf95ad0d06182446786d70952564c0a383198632132c506431580a603443c9947128fd09260ef81390116291c73293b30352014c3c986590492206c46793032a7a1a142cf8315079a11ba18ad5ed24ea55fa124c053148e081406887c701ee229c1b98bf083bf24ec0458959128206a402981390cb200141a385cf298a081cbbc884b1086212443892e311965184a2f84ed07da167c0ef8927062a144c49b957f04c6216c93d408b827206a40028347011624ec12485ce811706a410281390f26014c1b5808b01a2196434188cf0f8e03dc43893a1148e0dce1e78e648117022c316862700a6147c74180a1040a1e4ca2394431a06263a045c0530cb203443c98a4706e64f2c02980d10cb208141b9881b058e4c0c314862b0c5a1e4c29f843510e61f2407b80f504ae0164486808a886b39941e88e65040a1e4c1e68034811720e4002834700a60dfc10a802f04ae1c3caac86fb0f6a22d4045848c86e718a43168205114e1f1c438950901ee03d401793b301124a4a1b5c053027206a4002834706cf5cb4a628271909621243e388cb109e0f9427641a980a604e432c8005068e09c406883670352296456796e12a72189c31680a11a0627020d4c36700a609c4068813903521964002834700e225b44c596e12a72189c31680a11a06257a1b3c05304e2034409c81a90cb200141a3821f04460d9c4b88a4706e65b84a9c843513690d9e1388139035200141a383672d3225b21b3c71b027200141a3969906cd09c60d4892700e225420d4c053027219640d48271128224dc1b5846712b21e1c06ac17900a603542a28005068e073c49d92611096210cac992e32a760b1c18c893288cf14ac496436b80a6098ca2f92e310861a9449d4271827206a4138836b00a626c42338a2286d7014c0688005068e1e5434f9699136909c6002836f03fa014c06881390cb209c453387870da6265a138c00502720d1c02980d10cb25b8405e9538835304e4002834703520c541b5827114ce5a64541436b827206a418a8005068e0dac4da969913610dae09c81a9062a014c0688005068e02aca9c84bf14cd0c560cb8005068e014c10f8023044600544ac8369019224b449d83ad281906a60eb8139000a0c541b081a8862b1c6c02981390cb203449ae850b032e19e42c141a98f0e00141a38053129a24b437c85190c5a4e0c94d4139800a1aac09c836b03520c541b08a36862b0c542a1800506c2288a2a1c005068e4ed428f85130a3a28ac0eb827115850c56002834712d2150c0eb898b12da0c549da41a980a61af4068836b02721aac0028347035208142ca897112da5cb4a62884b0f8e21c435d80f68b2b0814002834700a6165436180ab289249b44528849288e53145338a230e1a5b422cac005068e144c35f93b5136106a60298005068e270451b89810156075c0fe944915661f040bd87d50b2a06a2361c9af03ae26f235fc205000a0d1c02980ab1af2512235ec36b02721aac4938951126e075c4a68513000a0d1c9da893a8a170d84002436b82721aac002834706d6249c4a8893b0d7a4ed21b5c6c306d60a1c09c86bf0dbe1b8c325850a8dc708544b689152896299a36fc52b06d5142e0298005068e1e5c28592ca8d870dac35580050d860dbc56746c38d5629dc09c898114b205e402986630a8a00141a384bb142a1e2c42185c72a750dae1b581390d5600141a38053124e25044a8892d040205e4131945f103620544538833285e1d442ac86bd8a3a25121b5c1390d56014c1b58a771382260413181fd0156517ca0f944886d7014c0688139000a0d1c1b58971148e26d43cb869e86d700141a3805306d61af44d8436b800a0d1c029826319c6517c05592e3277a25b209cc6bf0d5600141a38053027225044a8893b298a4ed4425887128c20fb40ef89590493146c4a241df800a014c1b583731f2a24dc496914f129904e6002805304920d9c0ef8acf14ee)) (q (ReplayFast.packedGroup 6 0x16bc6c48e22828f1a6434d869d26663a4209cc49f1d55045628681f119ad044e699844d16d103e62a4854d2bc2345a07ad63907cd02f600c8082813b0b4c11b83bc811b081cbbc405791f2217c47b8885071d00d604d816d206100a622884531a91008e15281b70c75007e34e85a70e42183c36688d3250a042443a401d8b5a127c38f95ef11dd005605e805301ea007c0028225043e0884014801506c20db45218911144625a4b03884325c627f411c82c105fe42e483588f5219a3f942d786610cba142200ac023017a007410f82210446005408a4023806a02f4029821f0442008c145811320d5008e01a80f900a60994014801f00ae0274046802281f302f402982250442044c85c4023806a02f402980050046088400a80f9019206e47f28113847213e207cc2ff1f3d027601480bd000a008c00a809d06c603241808fca813b014c11089fd04720b04866408d821e02f40298005043e008c10a8221002a1a7416f8825104e4c1404680c90376065c09781330452128c847408d9f523ec4115823b0fc9015e0028911124a075c1b18502806b00a407a801f006a10a40028347044a088c4e789af0d860d8c4af82491362130c28c817b0f1612ec05389991096211442f88d727be4e1427a89030922391c87840298052015c0cb8005003e0c841ba402980ae02f40298221044600a404682630c2642c2046c14712bd00a605e80f500ae023402980d1040600a405080ef24da1f1c42481df05890236029821f0446023411c8253013902360028053044a087c1108223216242e4835826305820bfc04689aa8053001402b801f06420dd40298225043e08841118029216242e48358263028626ac7f282d705820f0c866409da0ea098c4d54029817a014c11c80f50406015c00f8005068e0e144218831000a0c841ba834700a6087c11181431356287c13183ad29a600a4508850d17a1015e05e805301ea034400f8005068e0a1c1b6824900ae262c4b684bb108e212c42187fb0f8e4b8c04e80ef0142340c313864b130a1964b5d82c70bce09542ab409d80a60014112821f04424de42f3896504720b0417f825b217202368668fe505ae0f0a02bc0f5000a0db412480bd00a6034401a8429068e0dfc10a822102f202740d18915011a028407c867127f61f4c3eb87d5000e20c4446926d0fbe51cca8580ef022609ac02b80770f4e218cacc8a0127be08e452983fd217d03e626385191d46294a046c09d1a06189c00281a30cfa02f407a8035068e192c52f938114b23a8c5298519011a17dc531409d81ea00141b68249017a0d1c2c2858d01f2340c313809d0df650d429086e10a59027607c8d0301ea007c01a809d0c962b5a07cc17901ea00141b6824900a6007c01a834701420abc07c809d15ae19a434892910be6179c3c18acf05b64b2c56d85512e0606a207cc0a1017a014c07a80d1000a0d1c25d884b0f8e01ec07740f5803e00141a3895901ea24ec1b0836d0f1612ec49b8927109621140ff87d911ae04e43138d03014203e433840f581ea007c4ac8005068e014c10f8023044600544968263126e075c1b1894d124e032449d86f90a320eb432640f58442088c07a401f8a56007c05e800500a6088411184bf06e2257c4b48263216208e44b2401f800a0d1c0cb836f097e073c00f8179053a24dc138926d02b1007e00280530442088c1b784bf003e24b449b826301eb03d4858401f800a0dbc25f81cd0f8e008c0cb8015019202f4029821f0442088c0688271003e0b94136863520d509b6002836f0e360b1442192e300a603441108315058623d4136865927b2271432390ca862b18d402942e59f524ff47d8427180a603440118197002a032405e821f044226bc2e8946d1212094c7d841cd800a0d1c029884b04e2034416281cd070a288a162c005068e0e144d84271909620e4002834700a624b449d8937274e50ba0efc26301a2206c42581de8493080c0fe896c83bf0b143aa9752839b014c1318005068e206c41c82c50eb650ba0d4c2870a5102760bc820300a60344002834706fe19643ca93c710864b8c41888f5260602745618541258a0c9c50f409d800a0d1c7518acf08b60274b9641a3800a0dbc5334147800a0db44d840f9806a147c07c41398df600d40028347039a355407cc9510a323a8c4a640bd817a263c0298005044a087c11180f912ba0d8c0a1899504c63fbc83a90f1021e08c42d78301220903e609c89a7017a263c49580ab01f104e605e898f1256014c00280230446005425f8371132a032400f895c81f3065c38d8005132e0dd426181d7133502f64958035017a116422b899f133a19a43ce85e10d2902f6002836d12ba0dbc4d389972c0e212c45381cf006a511c4ce8ea3017a266a07ac053125608e449940d58e16594a04ec27100a5022e10280f4806b027404586a10069027604e803501aa03e4a86845714ed03e604e844d0069035604e8035000a03541b1836d01f22a0c5338a43139e11441018139159e1e0c9bb40f980a602740a38a47144e26d407c88431062534c53994a314ee00d422b809c828f50dc01a809d08a20b944e08a3704061e2c09c40d5813a00d406a844d12e1035604e803501aa113454140d5813a00d4226809d006a001c0028a4701aa0d845138179028e115c2f98a76828f03e4421878b00a6) (q (ReplayFast.packedGroup 6 0x5234021865f07060aa4134818b023a10dc1a087670d2912feb0e835506ae2dfa25ec3212bfd12ee8d28f65078a466a12dc14f04b512ce39b821e861b001418644ab82da05740474035812e00d2254c16d02ba0772127c06308ca161c127430d8b2e0d0a0b7c30d2c55057e0b7815f03b908d611a85b92cfd017e02f967888d70e04170808f0055119e2358466891b5d6c8b34487a96631c2241d0891f820a54897447f83ce07dc08244718ed21de4349446f806e4c143dd9618877b458c8ac83bd1f8111aeb62844d18c9119e5858b0e886b43dc8aa442b8b5e58421f8cfe12576156a0dcc29903710ebe14c860d075d0f9e8b9871f22f1024604883748787183c34b41138226115cb7d43bd8112067401b87b8875b18341ca85a70d364ad495541d78222067401b81d70f9604da0dcc08903710dde0829605024e174a1b9c2e905d60aea1b5c18f06cf062c01543658cd25a8a193d6db089a115c6104319ae624164b5c43158cb25a0a186c41310050bee22b8118828b49dcb8240df827a051406f42e5841e036c0ee42df85be11542258aff10fe308216fcc391602112443f8c2285b74cc430d8420858f16cc9ab42c58f3614cc2b3409d8a420272160c0df05a501ae035806703b90a7633487f725125a22138c09b03b909b632593aa80db1434a16405180a201b2135c0510bb900d6028803484d301445a2426580a22ee212dc05117b909260288c8e84770144ba6408f80a2023a10fc0512f0d08560288f14840301449cf41fb80a255820fcc0511c95047e028811e83eb0144357406180a201820e3c051038d07c602885e283d3014494f41df80a21e020eec05103f502763c2968e80a30144735809d0a9615341df83d3254e4d34763405180a239e472e84150efa1db434980511cf239740ee841703e907769a68ee31cba02740ee95431cf9077604e95f1079a3afa0dcc1630072559a0d4c4d71a7d02769a681b90352027473e41a983ba06a476341b983be06e473e83df1b3906e60ee81b91b2d077e1f283cf07c239f40ee8ebe83af216c43b846a839f0a34af641b9879e06e20e6c32304d1027677183e3079202746d241a9835236940dcc3c71b3906a61e783cb1dc505662d795f6828f043caa84139833e04ca08ac297045a1fb43f588c3117604063668577250503e62fa85f916f901469a68050813b57c4763408d86ee21ba028c051011a06a473a408d80a204542a385491dfd00a60148d1880a302342a3854b00a2122c23f809d09ce1704aa48df2813b051c028c775013a1db428680510e96023497a80f91d5612841868dee81f3023497a85c101f255246f740f9811a4bd49a68d8a80a3023497a809d03f2151c0f4854d0b76191c02880f91d56106477083a7020103e604692f500a212842498def02d63bc2028c48b090e04e404e8647022a03e404681470832056402881dd2ad237ac6f4842b1bc905660fc854703d215346e29547020304045a341478916121c23f8de102d63aba09cc09d0c9e02343a081150eea07c4ae1841308160d0c71c8e991bc236f417d828f03422e0c746408d813a14343ba876d0a9615242a68745011a5d44205802108ee051c09c8ef9090e3ae209cc4890271051e3b687750a1a02743a2808d0a9a104c1f686270c8e07e42a381e90a9205646a08d171a86051c0828b4e82b304543b687750a1a02743a286470c9e02341f6854d082605640fc854703d2144c68c8c69039a00a40dc41cd83f2151c0f48dc5015606e60828b5082b3189c0fc854703d215345e38bb71792051c0828ae8813b045404e81cd2b8d02762a38549057e0274287851517b102762a48547057e2f5428d8bd2811b04542a38549011a02740ac80f90372073c15f851d0c8e35820e7c5470a9211245e941b98a1e145428b8bd90c8e2f5a07cc0f90a2e151c2a4854d177614746944159811a02742a385490a9a056428b851d089634a20acc08d013a045422580f98a8e15242a68bbd0a1e2eea04ec09d1dc24af477684a302b102762448eec811b189c08a850d0eea1db42a385490a9a0734ae387490c8e0d1c0dc809d178e2edc5e4844f0cae0234679409d8eea1db42868115039a571c3a483470c8e189c2a385490a9a027428982011a2e03e46a186572ef233ca04ec627022a0734ae387750eda14343a485470c8e35243278c690a923504277854d0a8e346432b83470efa07e41b28cf519a607fc9c59407097a5aec650842b04c202720dcc7750eda143408a81cd2b8e1d241a386470c9e189c3be81f90a8e152c29e85490a9a35dc0dc8c6906ca2f1c68c8d411a76352467a8cd302f6195cb0481ff0f2a1c1425e96bb1096210c9c5826110be22c465084fb095602720e6c1150a8e15240e68bc5178d07362a385490a3e14646a041b98c8e06e428980f91da506e632381150a9a2f245db844f1da5051e32b844f0f264ecc96e84b2822b0454180814682f316b49b49668828f4d340a341599bf6122424f8def1db237820a3c143028e36846fd84951be5051e28681f103d2050c0df80bf002a030c05c811505fa0ba40ba81791d12065c099930511b21f3442a850d03e207a40a181bf028e4a840ac927903523abc20c8f028353151c2a584e30347136c69d4179828615346c28df32a8658ac6f083c11bc905663e6930510aa236495086cb0d8a) (ReplayFast.packedGroup 6 0x340cb5b826d041e14ac1bb448780aa099415a81df086e4d6c243434ba5ca498219fc33f241e0d641a58c0c867f2dfc5b88b7285c70b8c19f418d8f160632243c3612b3a1082220c339062110be64a8239196d0cf67a890c704a6423a0d4c4dd09c606a2132c64b00a9047e08f8264863355ac1884251adc601520efd41700a902de2a281de80ab121c18c85e700aa02dc5f08bf517ca2fcc3c286dd04a22fbca92879d09ca133c9f38beb0166565c5f3431980aa02dc5fa8bf3067a54b43ce93e706310cf605b805517ca2f845f78251840e3ba45f4424f86a60cf206cd64d046e389410794870cb9026e84084412175015604d8055041e040c9b180d9017610bc993936d2c7508d61278c5c81370154b28809b046e38941078055290e01aa04dc4f100ab01540ae953f010201fc128824b0b0e4e5404d82e480ab08d40b9820f00fe015499385e1aa86173a02ac5e101ba200c9aa93c308da4f9c3b4876f00a908d605b82350ef2199c3348b5f02e658fc314952518e118a60b98feb24823ed211ac23502e6442405b815f1fd5173e35286af0b9d18267ed82551fc9178e35483108aa34504120908c89e308d4bae44878c8e009218cc6910d2a105418c448383fe0e3221ac35318a1057e0af84dd09c231ea212cb9306b2320a1b3c34b18b10c3608c8c7a84d31dcc3a5424fad0a31f2105cf39084a43b412990ac83eb047c23d418b8316180a0f8c4cf090d0786a8a84790aa105be71281f082bf31b42718c6881fb1a3499b861c816f0a1c11a84350c8e057c21a80b7083258ec21a815f03c209a405b816f298e03f428494870bb251ec186820b06a105be34585b326b6176c0fa40fd83c202dc7a2815f086a1064326912a816f09a40af81e1000a03f407d824f02de184c05f80b706a201fc1a1c04309e200aa0b7c15f086a10640f0912b225e182421a816f02bd09a60af843508325ae40af81e1000a10d402184f7049e106413480bf016e0d44b98834300ca0d9a134c15f086a093c20c81e104d25d92127c15f01fa078421a8287298e093c9ad415f8206078415c82870d0618a421a81e10572186c2e3828709065adcb02815f0bc518a60f082b9050e1a0c0f09137050e0ae421a861b2c0a5adc89785c707be44cc0afc62902bd174612c86851e39075e24581d68aaf16ec36a433b8676048417345478622538c173450b8d761a52167c2cf22f50dae1f28f4883c307841b5944f2d710b3e7a883d122a108861e983d91dcd07861b58435050e078402180fd01f602dc03f8547044254fc0a781dd0a160b3a2a3c07f086a104c4018419008613dc323828726b6531c2e8854683c310d40409601050e5adc21a820f2c0a171c172855703c11aee33483188d575e0c7d446a5a29644f41e0916086d71aac21a82870d4a0dac20c86890d161aea1b5c20f008603ec2f0836b017e02dc1ba814f0702077235ed2f11e8d1aee5d3963a8d57040caa186ab03c31aec0f0817307a6230235dcfbf21060a2c87a46af87a60f1c89d46ab82060a1c341c43726b61a0a352c647086b10d4348407d806601f22f8c50f17a90dae03f85f106d60dd2351c57d0b121b52342c3c91e351976172936a8caf0dd41748550886b0a1c342855b0cae1974122970107960f5c21a938f0ce1197632b82870d0a156c12295430ce20f4c0b988c68caf5e44143868508ca036c9ad85db266a4d8a1a8c6570cba2e8c1a88bb480bb0e4c02e46a18c46077a34bd2c92bd610f2342c28702064bbc7eb847f2d6e58141728683af225a24b1446819b6a39fc14c8e008cff0f747aa467d8eae5d2c98d4671ae9e451a330d081226e09647a2465f9c6639fc1468e008137026c1418281031619ac32f465d86920d5c5d5465786aa0d6c1a78cce8c9b0f5c89746379e6a0f5c8414635a2ee0a5c846462b9e6a42141e290828c530b94b44461fa26e0f2489642698c3e44ba127c269049d187e1ea912a8c2738cc1448e008c130efc89642b9a9aa0ae414a828f20e9178e2f1829521220f7c84645e39f8e0f7c7e145c7850e557c2e345dd8e2642047de829922711746af497308b9f3fa48a045c79c66535c6da45a3807e3f6a2cbc3df228916562d59318804b1e64012458d83f64d4a2c1cf2d07ae3cb41e591c5204612448dd41f383e618dc1684345868a0dd22b3c09b0505156e2dc92e88a53174c9b144f1829e13c205ac0fb01fa010c2f880b50a51155e408850b2abe035c0ee434585d20d1202ac043012a01540ab811f0991154638b964e8a8f02dc05f802b06ea062c2a344f78ece13da2a6c051077501ae035824a842b562c0f282148a9759bc23a4215ad12161c10a42318b4a08c2277c01909dd152602883b68a8f0b841a244ef801e13ba2a2c61f0dce162a2a1d09d07be428229fcae9166a2d44b3a8b568a7b2d0c2278b508a6713f4ad4452d837618ea295ca7f084114a60a781dc84b70af402982c904f2096a289c8170599142e198809b2bfd12ee25d850b1ec60efc7b0450b87960f5c8cc450983ce07dc0834503820e07dca3d40e9812e03a227dcbb1069e332a09bd35f026d13e65958351168109f6049843104f913c60c581dc89df006c32f44eda42e112459944d783da07940e041f5800a036c0fa867e898f131c1ab8355179907d63359395290e07d415444c799f60d6c5d642698cd6)))) (q (q (ReplayFast.packedGroup 6 0x9363c984152f321e6c9dd84190b7a1a1c9a896a305a2084c12683ef89fe0fbc8bc84a322e51a1e3c984190d0e1b0eab182b08d0f1e4c20a97990f364eec327841908160a8cba0800f0022084c36195af049a092c34384ff2eba1eac8b946c3850e1b5c5a383bc8ba31b0c8b143bda00a45a48b184a307790ec63e083b124b61134958819d0ba2307a223d289088d1bf60eb915e8d4b1bf447f86a50bea489c82792331faa075c90e47c196a6112c5a14723a2d21c8c8b147b9a306455c1e88f568f6b3c8480683d1200114de40485368f631ec401b803d1f5d1ec67ef80391f491ebe7a880ed1f891e9e8b5900b092245fa3d1d27f1f8d1e6eb018792815f3d5c8c18fcb212a03b405747938c0e1d763ae86e382e6165e2cb86e28f130f647df46e3a2c21b8c89e4549a4be15223c1c49f01191d7630396b88d4b116422586a489a7134c3ae83d507ae3e6a037d39300dd1546b9f80e301ce0eda037c55100de15f4b2b4781a12a43341298f5688bb1174a5942d185a2037e06f93f684771ccc39b823a8efb14d40e2477b8622051489f47759fca066c7d84773897211e22a8d39300de154495282ca8ee307b40f281bc8edb30ac6128c2715f23044b668b748ecb42248b282591e991d8e847917b04b23d423aecf7d07c647ca223d58d0496177c03384468d0b1164342470188ae115458044d3ac2a48da00bc76b002d06a60d484e109a6357237acb3516ae0d6457443b197922eb457483b1176d06565e4845915d1055e0ab81950056133403481dc816f054c2648769016d1b265ec851517a505beaca816e8677309408c8c10816f1dc43bc80b6849b1bd4364416f849a01ac19d816e8a871c042a147578ee21de43bd80b6844339641108e70834706a40d14145828a55aa364cbcb17922e7c5cc8ae910262dd22f1d7050bc611ea11ac757046909ae135801900361b223adcb03160a2b7c57d8af903062bf23abc7571a1a0d6c5d7475786ae0d545ec405180a2077404b802a886f1e6421b86928eab3ef489780ed1e891d46a0c8c1284e3025c138474f9b661faa3a2c60d27b114ee213853b0841053e06180b9029d1cfe04794968e7b2ba45a7851916ad0efe1df8f268e631b045be472f97de04645f2472d95ea2bfc5ad8b048d4355943508e608e532fbc22b8af089f313e41ab8b4106922cc238ec21f08011c662db934a8c0719ac30147179e3e026229dc3fd0a751bf65d486fc8e2b17e463f4713882a05f22a6c5d90a9919d633a886701ce5bb2388c1fb0b151c3e33a80e705a51c36b8083db0ce11b3e7aa8f3505323c5a2e1c5c325d1047608e82e68d930654028456f8d9e15bc36446218c4210fa384d735071a44546b545f1857e146c2f846fd8dfa33341a98d128e0b0f7c1e98fd121420a648f846518b1e1942135c26b07751c061ec90a888df324c11c8c16889f0674237418d8d820632116c25504590486090844f16d2114c699444f889e116c5a544c7898e31bc62d835917111bf65d48bb284d7201413540fd81fa10822b4c4170ad11b2e8b283cd229502f605e86cb0482168a29bc53722c11bbe33d917c836f19ec80741b1836e06c40ee46e1a2c21bbc8ba412196d635b42288d34823b047409044fb98aa13ecbbb465d8cba1b8237bd2b122f51b7e7eb832f0bb91956b2186df0ca9165e2cb97368deb2f24574845b178d189614386248ddf19ec8bb46e784aa43322cbc6e70b2e44f2373c3d30dc70f648b246cb9e661b2a32ec5fb0cba343a370c65d18311b7eb218f850942493236bcbed29b11b4e6ec8e4f0ce71294aed4623808219ca132c5870afe0992220c62329721104141420d9f8e40348c19127228a066c390820c8d9702f412083a3212a569c83f46c587be1aba29bd005211245a488f849d0a6d187e30f912e8d87401425191688d7f3edc84946bba9da0adc24e92588c4b18947eb4533884214cc21340af8b4a02ba359c3df2ef91abe1e391528d4b2b945a544ff89fe0fbc24e917e8d3f431c8bd8255211d19462c086508c9b19348a241798d3a05e2127c24f16dd03e607c8bdb0bf62dea127cbef17ea093c5f1468596f6310461c824f18111a0e7e39091052a44da339c03b1f5119762fc85f5183519568f984a323d5193685e8255210518d618082ba8c530d5434f40578a2a015a006c1ff00190ed600283b48a5b0a9429642158592085218ac4590629073e2d581ce821b1e44086456d8f1a15b2301d5370ce516462259636841b129410645518aa21642171c71105c5166615096ca85cb0e0c172433b8d660cea2a8c6f5002905be11b816e8a8b07f44cc452b872a1662006c5410019149624885248a2f0d5447641838a2e060a278c20917f9121ebb69760886f001432a43778c6a44ca1b4c42518c10b6e841914705323efa15bcfdb201e0a647cf426d8f8e1ffa132c58f05b509467d38550817b452488e90830a6e3ffa02ac0110179002e02a941700aa192c12880552a86030402a800b2a5a1e749488d5b1c9a035cb9385270c39077e89187891a2505063c28140804b0da4142400b80aa002c3248024824304840ee400b8016030402a400b84a2077c02a843726b609b4002826505760adcaa1804700aa10849d29605013e002c00d86028613325ca3492aa8347068c6a5426d83be0994aa1848705e20c2402a8047252e) (ReplayFast.packedGroup 6 0x11cad042cfa9565e2206ed07f12de42e202bcb93171203745c782e517221e74108830d059e13841b58b8705a64fa456580ff172a139428685270d822e2c5c686db07561be42308057076212c431388870d1a21742f383e886d72e2406e8b8f05ca2e44108952309ca2e2c36d879d01fe143427082cf1d464fa45c68b950df2118402b87850d820ec4313868d0bce1bac0f5c8e91112217c0f542e5970a012c57082e517122e4c270835b8a0a0fca162c21109ca0b12186c04b061a2b8206ec54f01ba137408c8b84826f1a74087813681bb03745c742cf97260b3c27184db171e5c845c542cf859e2e443348b8700162b84329835b171e5c845c5886d17010d6e1678b910cd22e1c0058ae117261e3c768830d80f62dba167c30d1726194c3bc9683119e229c438804b15c20b3c2c88e6517160ea4a59963d099e2fc45c7430d85a62e1c3348b9105cb11640258ae085a7113422582d2859f2e1c3348b910ca60b941678b8e85cb19a45c886532e422e2cb4188c911c61302167c2051aad037606e8457059d0b4e5c882cf80162b82134c76b04d109f62d388211046042445d857b11a618c42f486c6848b1e649d28746844349bc079420f80320044041c04b010503d626d86db075603d20d4c1a3099e2b2a0d1c1a9034507d601c822e831f14e40e2418b8026006c041413d8ea22fea082cc192b9e30e2081c5390e9903ee33f914681bb11545c840db88325dca06cc4251a260d6c5d940d78b7a1e4a060c61f231902fe7a683d1229502ee1868c60816f15441e6836a816b5a8462f40ad8d023ffa048c43518c502060cd8fd280ff169c2cf918280a715e42b886388097012c05f847f0016181c029804b02ba01fc07d80b50362001203fc05302ce05cc040807f0096083c1da836d05fa012c9058081041e002c08280db0b2e07d40af85f122e9014ea6d804b8016181c0258081041e02ec029876f0ad639c41c0838304420e9cab196010afe02440af827f0cbd024602980c108fd014e029800b0c0d014e02580bb041e059c0ae80d7015a0af406d82e500a6062ca5080b72e76558c1d3857d0afe16042e093350ace0b4cb338091062102b606b804b02ba059c040807f0176083c00585972ac60e9cb00857d0b0a170406e818f2aaa105c06c80ad04fa5d5412240ddaac602ec107800b020a03740fa87b30be24594357917481b33e9c20b83ee81af012c040820f01b2558c1d39601018215fc97f810501ae32ba06cc0bb0b2d02deb11857d254e588caf485870b12036405b404b859e00140818503009604f429442cf841e02ec17f82ce8a0702ec10782ce899b16ac9eb8fe085bf1b4c74240bb82e65b8c0b980ba84fb5decabd4245899a31a422a8c6a83eb58049398fd70afe5a2206cc20f0c2e07d205dc103017649042ad96b88177002c30396b9020602ec1078245020e0374a4392db0a120584267800b04fa139493985490be215f47a9915301b24de4b1a427d84fa01acbae427da0ae1cba122c00b0c0e5ae408180bb290e083c96d81070832105c13e824527d249cc9d1857f0ece14da122c245020509f600292510ba609f41709554848b083c08380dd25b6002c075841905e615f42bf867701b2140cb44975d05be0912266cbe9099a31a2352cdfd067513366228c4904de31b20c6c18d09991a1e21d868723e6169c8f846878b3e16848fa4685878a40d2340d00d07ba3c8230fc61f1eba0f547ac461f87c60f5c8c7461387c63dea2f8d61b0ea61c522e3d49105a61c3cb73459b8b5a57ba212c42506ae0d545ef455f8b2a424c2cf90908aa33d4c1e79152839b183c0e645058bea1412167d3f7020d063e07d808f059d062e0c7818a8a7b2c9c29e8b1c8a232ce459d85111681151e14691068a7b08e45814537ad120d12229d13d08a6458227fc41d210616948a244f1a3c24242235c6131ca511465e08bd908a22bba22dc391072646da229c49b20090ef67e09159200a1bf48b143b78c961e4a1d8c7850e4d0e7e10193bf01dd03a616480e8868734745aa84531a9d04563908114839b0a240e6422d8b4a08b200fc291003d0c662e38680842b07b410a42e3802a002c54d42cf87020d0a155c22508d504562d38114854737e42f886c88053376c014853c851f1daca90402988b600a2126d4e70a8d06960d2855f052a0a247dc41a59f5e41ec1479098831b1da43ab416f840a5a2a037ce1522bd017e3c9841500de05cc0b685650832102c3cd8287077a2d1c02f839c815f018c1ce406f8f2605bc30380af054e0aac1a3864f082a1064205879b0b7a0a1c3138a6906c20ef40d2927309ca003c037824b2eba063475183b7049906363ad87af08b259146208c2719ba30fc101818c80df1b5c037824d8f721ed416784a3076106961de8607099e2d1c223975d0d0a1cb20b7c64f0f26105420c879b015e0aac205828705d2181c1f784f12f3214dc5a384472eba1db2057c79308321b0c3c9841508321e6c2de864f049a181c109817127760a1c1518311034a05bc93984e5001e11e4125839f2eba0654057873116fd05be18882130c0e133c9dd879f02de5d7407c872d16f611648b241a585461e4c20a84190f3616f4327824d0c0e4eec2058015050e1b5c0d28319073e2d1c27286a50aa2187a0d2c27505c60ac42cd82eb03490c6615182750631)) (q (ReplayFast.packedGroup 6 0x742bb86990d3a1a6c31c8fa1202e404c80d88b9117e022401d885b10ae0fe447784e9093211d480e801f897205cc029401d8606000cab183052022167439085810b4e007436688d911aa215c45d86390c1a3e8c9889024803b0c0cab183052022007481284992086007c823817307ba3ca200fc17309623ca41e29032803b0c0cab18fff060a0c0c80885a70b3a1c8400195630b02183431c88bb072a0bac00e801f0722083200fd0110932407481083dd02e63c8a00ec2eb060616e4302934b0b9222bc10c821d1fcd000e00e841700060c1418190110b3a1604175801f0b724bb40268ffa80a73c8c1e29014809b1c842d3821d0d3a02547f983950c1a4acc2e48604803f01341828303202216742c0862705fa007c0818053012a127c2598ff8893f0c1418190110b02167402980950c4e0bf400f8103009a127c7f884b38542012c31d449f860a0c0c80885810b3a000c029839107aa40fa1c8c3910d3a087439085a70c1a58349598109917a230c2f586c680a70c0c17580532041007e1828303202216742c082eb003e0a847f78ffb012b1c842d3860f2bda22e4942810901290f0e19183c2803f000c18283032022167439085810b4e0bf4175801f0c7222f4461849f2042413c816869d0d9a223c1eb81731e5d127e2c08305060640442ce872105d6127c34e8052893f169c31c88bd118627444e692b30d8e17b45fa401f8c4e182c306860f208e40fc7f9867b012621ec7308c8100164d9c92a87ac803b000c181801d0c1a400a00ec30506064044175801d0d3a3fea00ec581060a0c0c80885a70b3a1c8431c88bd1186007497682fd0c4e1d3415089d1139a1b3495986c7248217ac32a401d860a000c18190110b3a0bac00e9563003d025634e8874803f1c842d3801f012a0f0c1919013093e407a04ad025093e411200fcff7093e3fc200ec305060640442ce82eb0965000e04a8305060640441758411081a000c80f9013093e014c00e4003860a10442068303229a0bf4313830508221d342068095060640442ce87210b0231bc00f800305423fc41ea8ff480a7404c1ea9018803b0c0c1758ffb00070c1418190110b3a1c842c085a70d3a007c36688d311aa22ec02986390ae616f48308ff9205a007415080031c0516f69768fee896712cc7fd459d86060bf47fe458186060bf47fe828724820c0c14d8f9f1ffe156c974900d024a0f740b98f208afb0a5c7f145478afa0a5c2a3457da0f20a4484b43f1802256c21ddc3bb07e20e9c79043f187760fc2291c04b15dd12ce00f8fee877717142db8fdb077640321f8c3f1201a0eecab18fda8913111c5a343f1aac64d2c9704125a01204941ec8ffe824b17147ed81250777096412a8f211fca0ebe02484b2824b0ebc80585c1202216f480785c51fb60494801840d200a3e7c15b867b07e104961d7900b0d9240042de900f0b82404438f85c51fb616042ce857d0c1a401433d8631117222fc45e885b1136230c0929007091213acafa84490a45049680886d3003604941dd8ffb09720fbc0ac46d3a0164ca423d84b909d240241f78f72875f16f480785c51fb6102420b9003200a0ebc7cf46c987924012361c01b0026020a0e6c5ab03991abe087869d2af912163f7803d090919163ce929081d3019c07440d78c8a035a22dc39508b505be103804b02dd088e964870880a3088c0284681811a1cfa33fc5d90e2d19de1388280816f02dc7c1465f90b2391c3f8907f225238f47dd4641a5c60b0a312c625084118f620c87928c3f1834643886110b61164951461799ee116459a408b88ae550404540258576009415a40b1806e02c40cd8009026117c60258af08bd3012404143af8cf60eba2e9c0f526dd0ec60e283b08b8f57346ec456987963d421b5c1c500ad0916a48870f2daa171a06dc6470489023617f83071d0a023406d8e59093205ac738408d86d6028406d8eb7011a3804aeb85691c9e394c719801f083639fa2b4c3071d09023606d8e59044e0cfc046436b81b63964183836b0606380474287831ced0dae181833f82ce101a090c77707021dbc729833f0c820daa06dc04b0ad2174c183840d1d0a0e843bb877f03ee1dbc06d84172b3e399c3fb8e770e3e04822b4c76f03ce15a22e9c77f0ede1a543bf876f02d603d43494591833e1284172c03f2bbd08ee2dd82e504751636b7485b50d52164a2c2ce610ace06f2249c4930942126c8b94493a012124c805457b809600540a745798286061c104836319ae1044a714081810240ba2b8c60f256a57422a8c04b08f611d499c818b2a3115263c8953488bb028415d40f581ea1a2c3448ba70b9d03d613c871301e90b06345858c84f3192c92040f58016550c5d2841904f23e341d085b30bce0b049a5976f08162bec57f8b031a4a0c9c3c780f515ed0b060058ba50b660054bc8845c84f3002c2d980150c7e2e9422e81a2804300840088279058114de2e082f28a53066c02b4139892e04e2284c04b2b41141603185038086020a259c063010512c62dc938c88ff126c1218461a52a04ca212c0432c82015444e8200843f16d410f840087e7301408c8c06843f1ce439a821f0e2107d610180ee807300e4abb81f4876b5564a3495ec87630ae4109805686d71dbc3bb8748861b081493542e58f3216d4399863d0d1212cc38842d38096) (q (ReplayFast.packedGroup 6 0x25473681218922554204ace25010e39c40b98d8d00b238040428dd9011a10ac3f380390b6e16bc01e8381070606149398db50632003c295954f1cc6397cace839303c638ca043ce01010a37642d7849d010e39ec046842b090a39b4ab681471c9d023601c9543080d021e70080851bb200f47128255119a1fb424288c31cda55e4ab68e4e810b0cfc01c82ff060e050c09040399cb200e41ea8e6680770edc15a4039807604dc72c838103ce07bc1c18e531c66567473180852876559413f8e7f1b6a182c2d4829b03320a6c1c08303067e380401c84cd06b210d2042c085011a0c0c1db82ba810b000c1db845d010900ee001803b04c204dc0f381ef010a11ac05081bd0562007a01dc03b04c204dc72c8381011a000c19f846b056239ec7298e011b6a39fc0d085b108461edc04387ef0f76515c0cb84fb08b2399a01dc261026e189c0d6808d0cfa00ec18782f71ca63a1404a8e4e807706b40468129067e189c09b82610cfa3964700803b1b6906b63138261026e079c0f780030566021492880a1033306f400fc057003e376209bc1371bb239ec0da80a1033239641c0956d05ea39b4ae28e85022216b4950885511860b9485281970e360dd414382f12cb238020cccdd91cb206b470083192cb209040cc8e850b8e1d0c73b41ad835a39620dace591d6e02140d6c30b05bd04de72c8e6707ae0f4c6c681691ce100ee2d8803b045e1fbc42b93110fd622ec3dd87e7250a1edc09b866c834305ac07a413783fa06d4acd8c0b0cda57b429087871ab253d4a9341098972026204fc4b92b7502063ca848280a7151c8d0404d9f9203b48b3401d893a00c43574003841a0c1400180531ead000eab182d3041a0bf47b48003035a00c40d081090b42020400e82eb0e42013404f918d043a1a7409b84a323aa10448e383950c1a0f0c13e83c1221d027e08483e3035901360d08003035a0424040801d009a0bac04f83e31f9d027e21080310b421c8494e829b076a0d3c8c691d1221e043c1328533013e3824412409f813e587c19086d705090d3e33d9399197106b6040820d2ac63d1a0d0c1090102083402695630c264762084d56305a64514040c01d05a6083400182eb01024a8442c87d1112604247ae83d72321042617580030102007495088590fa2224c026820d077e04240018081003a4a8442c87d11126214c45d885511861294169804d060a10ec17587210d9a15dc0d6867b223d042616983a107e9020618282d307420834269401d85a60834182956309a6042418282eb05fa000c02682d32ac6020434384a52542215446186732316465c390801d0d99042618282eb05fa000c026820d2ac6020408483d51eca3e447ad8f8f0e421294950869d0b350426ab183dd01010306374852481030b4c106830509a60b4c10682eb0182000c1e5849f033e01341698303043a1a742598599021247b48f8808121be104434783c482130f2c24f84b30006067c169820d021247ac7e890dd08221a3c7bf4109893e1c84001821d0d3a013418282d30d0e06842b9857504fa587c1a78109250506861e5849f0e42000c0cf821d0d3a12cc2cc82fd08b60f8c0d0445b8006127c0cf804d060a0b4c343845b08220f8c8ea445b8006043c2ce84b1072a116c34790d88b3b18341f191c6896308742584599809a0c141698687041a3ddc7b88f7b1ef23c6479e84110cf61c843478f6f1eda116c30685cb0b3112ce34e821d0006067c026830505a61a1c10684b31eee3dc47bd8f791e32104433d87210b9a3dbc1ca860d0b3322b445c86308967013416984b323b20f8c8f844b38006067c026830505a61a1c0cb82fd0e4212cc8f58fd1082247341e191110b03012c2cc44b38e421a74087821d033e17341f181a123aa10448e383950c1a12c65e1834f2565127e16983f5841a0bf47b443cb85a6083400182fd03363da21e2c3d123850f06b0f82a1064239842bf92ea877f0f747af43a78fa204ca1c8c71f0d5d0b4e2dc938d041a558cb1d427984061b742a4420daac605cc08141a19f9e066c8cd41038096011cad085ce82031c842d38100809b040c2df810324820132081d563076d014eab18073009b5ae4258963a803f066c729401da3061a74893400380060074181900d200a0f8c7904003860a007c9208003009609e402f4003808e142400e80030606419c81d8173079a417200fc173008e00743ae800b2b425cea00ec01d003e03d4303401f8606000c00f903b003a417402683c1205d01361818003003e40ec00e905d2a860f3c798401f8606000c00e905d05a63cc41f09050803b0074258817300060c0c303801f009a0f2c79882791e49013681d82792045007e8288279204d00762588173060600741eb8684803b0efc795400380060c0c80240038606007c1eb8f21060a0c0c808859d0e42007400f8003009a05cc80884992ed101362d386cd1fda4c42001c30300063e7a00fd56306063ffa00ec01d00060c1418190110b3a1c842c085a705d615dc34e8fa10c7222fc3dd8857003e4c4480985c5074e1024791901f2032068465c401f860a0c0c80882eb0d3a007cab19012803f15dc2c08305060640442d3859d0e420bac001869d1f4218e445f88570d36406c34c801d07ea126480f901d003e569200ec003060a0c0c808859d0e4216042d382eb2ac6) (ReplayFast.packedGroup 6 0x4dc24e84190d7e1c842b788d9260a04e420b869e82f70a942124101803e04dc0239091007a00a40a585af022e030402181731fd61274025803502ba05b40b3817b23020404bc082e90a5a449c1c8869e820304dc0239091007a045c0b98feb0052052c24e8297257e1fb43f588c3117604020bdc01f00860aa40bd833700c20aaa060c01f008e045c0b98feb026e00a40a5849d006a059c355803703324244060817b05d25e040d0c19b08c20ffa0bdc0eb224e0a9c25e8e468183011c0cc90910d56045c0b98feb026e00a40a5849d018246040d0817a834f5514087955c8343011c08b86ab026e05b40b382e906e61ad4bc085dd049a14a20ccc047022e05cc3598fea82f72e5c893414b808e42543739182818304dc02386ab006e00a408b81731fd6157c0a580c1230645b4a7f88f28183095486680c12185052e84890950182422a014c137029600f4014414b808e045c0b98feb21220f641e69083210a051e02485088053007c0a38029008e0c04bc08117006a05cc7f5825502f6052c27f819580921424362977c82f70a1c14b88112301052e02383012f02045c11987ef260a551c09b8047022e05cc7f5864d093611fc09a819b2e62042c31986aa828f007c014804706025e0408b8035026e41ac864803d0b4a052c11987ef260a051c08782ef2171052e14382971022432a0a3c137008e41ac01e811702e63fac0b38139026a04bc34f849b0eea105c85e4029a956051c335814b008e045c0b98feb026e193424d876b022e011c0b9804b2efa1574014414baa8e045a0a3c11709de17a40464137822e011c0b3860920190496092900c808f045c6c78117008e012c090d5a12e61045e001975c80030c8c2d587250c1e0d7c41e883f250a1fb41398001046503ae0018310814f007c33b400dac0e211446b884b10be1f64421878b03fe0de42a08f0b0df2069c9ef972509ea4b3c01b839501124aac34d8111061222e442d8877190e11a4069800d095a052c45887a10cc6278a04ac44d022d001e025950d04220054090943d000e2d5c22680951a3d001e09b812115961394267950d00e2012c00380eb089a0682003c211024250f4293804b002a001c5a7844d012a345a003c13704220484a1e850d159613943ce950d00e2012c0d684c7000e051c3c580a6828f012c090879d15961394108943d0a1a04dc0d680712a1a131c0038015012a06d2053c1fd0df205ecb0384c3286a145c4258845014e217c46b844d028e4f7a003c6f90332001c5aa8b1b169a2c3459a87850db607fcb0384c3286a212c42182930c4e217c97188b127be517c32983ed1686065434641ad833204dc1088121287a143456584e50cf2012c00382870c9619142f98653037a2d5459a81ff035906f600381fd036a06b42268d1c836b113467341ad8f0a1be41ac9607286a212c421884510be22c446b93df2e4a1b6c36c84f5150e0eb20d0cb55169a2be459a86f50db617ecb7c41958cfe349209bc211024250f4025801500e22ba42268095176d0486038804b032a04dca86812108b23542090c1210342581c67b41a188b204da090c1370242068422c81371a863a8c2268d1a8343211446b884b10be1f64421804b000e05ec37c851927ba5c94bc283ed25120d0c3c28459153233dc68d837906b213d421694b511621b641d64137809606845a7950d16ae01c457481210f824a241f693df112a21340258b57026e2ba20d0c04b1d461f0209bc04b2c0e2cd2090c04b02422d4c225813683330de41bf8c9082435434038804b08b211340ca8d1b1aa2353c75187851a86146437c817b03fa113430b812106b2130c785851710962114053885f11ae4f740a3d2cf0c3d04dea86807100962ba45a18b571d461cf45a7817b0df204dc5a684e502a6157409087691096132442f978c826f012c5a98b1b0cb20dfca868b5716aa1e1400386db1166238c0258b5309822d52090d6070c2d028e02580eb01462c6a075cacb09ca133c038804b01d62edc68a8c1f1a3a339c5a181fd0db6041e2fd854881d7007c3358211287a149c56584e50f3a543403894d9251209ac122840f266e1c742ec854d066e0cc40b594790621028e108943d01d6005464c80958cd21e7494892d124d22e9c20786190c41021eab19089200a1ae420c9601082a3f04205800f0022004c8b185d122b20ef4044809510d2021c2bb869907f213a423d408791b616bc35c803d042e1b34391912f010e182c30a90f9054e0a0c190832f1c8e447a043c01f10d20e543f283f707f2172421484e9077211ec04386b10d5a07a42ff4095833a0e9a046c6e32d71021e8b285cb229502162d585a5230100e605187a0803f000c7128e01003e09540468e7a803f025400f8e7b010a021c742803907021dfc3b781e703de0c0472995730d2a17d4a00401f810e3a1401c95b9030a004418083191b6a021401c838103ce07bc1c195732b5e007a04ac085010e3a1401c838103ce07bc04a83011ca655cc62b95b9030a0fc204ace251cf6173470085a5010a37640438e8505de393c01e88cd0fd21e942fe87e70fe6043c01c81f703ce551c29b8d8d020e36d402c82471346306c58181e3297d021e04a8e7b010e39c40b98d8d07c6399a04ace01010a37642d7808d012a393cab68e6d0222048204ace01010a376404685af021e))))) (q (q (q (ReplayFast.packedGroup 6 0x366c8b295b90c0e1b5400993af02962262118d0890fda05cc088842b0eca4b6438c84332c7504468af81731e9a04448b48003211200cc0b590052b9205ac8028003211204448b4817308561d9496c871905690446169915f02e60c1c802848f0222122c89e91630582105c8b28003057e42243b2823085a70b4c802955704910b4e8af811102e63d3401881350f9a1fb4160916507ba366c89e956321110b069d785d90bae1a8ca8691ae849305ccba382492c750afe7e0819b060244ba15ad15f22d2574c89e42b1aac65ae2157c16702d6580c157860702a10abeb01816b02ce03d40a842a9805212243b241ad82de076c5d7412b835a181201cc037025600e2153d54b08550a8e377917a854300f414b95b281b303641b44293897e585a148cb151611011e02581850526181c14892410bba55a402385b70c0a17549a5938f2482550c204869304fa1e74233815f25b21cba149c607030a192cab182ba85235bf40c285b70d164d4c920934b082a55a40d683b101d60ce440b4285acbe1134633427f80962d1a13ec365087d09c6138954308da173a139c321045e1b7c16d82b724b2197c1d142718cd607cc07a847109961b5cb15426ba12a09048a4426986fa0de41bd8cac84cb000cb79426180962bb212cc3af005109560258b56849317649d7413b828604ea116c23911ea1d7c18f42198c1a0e542d085cd043222b43f3822c80c7018c014424784421d82045c78f011509162498fff092e4502121c0432b4107a67e383e51e2d07363c48fc6831f16ac215871f0e9d04fe89186f2823f1fb42bb87a8810b3f5c233406f8c6e422201fc00b002a164a00bcfdb201e0a5c7fe4001831e005c0258015000210640f4808c8003005c177969b0a62050c104818f06e201bca0e80710e36065c08f87990e724cec26b813f011e178c000931d1cc256142c384050fea111c99a813b007e133c0e680851fb6423c8439091091613ac3528d450bee350a042c085048a0a5c058900f2e56090a122d1371ffa0964121c1110461021604282430f690736845913122de456c01982972b11047e00b82ef2d3614c40a18209031e0dc4037941d032e14e4134946b09ae047c3508001a4a20734122908b226245bc890800121f509169288249048a3f6c8409075048e41fa124d00f227244a4881824789160c8c62942458b56090c7fd8ffd00023fba121c11103650736847916b22fa43fc89a81cd2249063e1b8818e80df507400b830f0b8601ba11dc3892bf108be11785a3210508be020803d1ffd063e0a1818e802f050c00b806f86e2063a00bc53906e2050c075800309ae5e5c00b804b00e21c6c0cb84131f2a1fdcb82806f0c8e2d1a037d089200a01bc8b4421f86ae04e2106c4d918b9056638f849502b106f6ba2967d08ed06ce01e8e10835f080cb3940a3808606cc0de400d801a329465084e3041900360518ca5001a329c64881af00962c6c64c80d30f2201c45cc844d0c52311410ec64906de10da083c203020d0036652878500962c6c0518c9901a611340388b99192218a41ac969919461e740bd80ff281e327c286800c835f012c0d740a3994a028c26784e309b6328464e8211192215942ae85610ed2329c989845f0a6a3a8c5cc8c9f2c0e596cb92420d8096083458d40a3814632840258b1b194a08363c79503115621349648c9081470834651842901450836648804b163611641ad8ca48333179c0cc40058e8200140f441f78f4e07dcbaf9006812b02543e041af9922328c64c81af16350806636970318b507ee02b81ff03fa2c220fbc7a70916128c8b8401f803e12aa0f7c01f0951047600f811c83d3007c11d41e7803e09c20f1c01f043d077600f82c0838f007c2124157803e055a028c01f00a106c600f81b0823f007c08f406b803e01aa01ac01f0069071600f8248811f007c04741bd803e08020dac01f116d06b600f81fa80c3007c030419f803e071a0cac01f03b905ee3ce852701fd052e00f87990e1607ea09cc4ed08ae485a032c0650a0504de6a18d5119ee130c5e441178c321002080c2a329e60afc6a3851f1a8103063808aff08b230e2048c35100ae0d9c04840b1a1220a5c8c040478bba084c1b5403f8e361cdc39c873b1eaa3d447a283071e42011c7a392d5016200fc14b8f3505f216440878f42807f3d4479084a1007e0e8c42988bb10b21fc47a2819f00ae090c94695ed1e6a3d2c7a082f924aa4c72058cf551ea23d1c25092d5007e0e8c42988bb10b21fc43de87d1050e090caf68f351e820a840588f16808f011c39c8f510e763d141838f21033e1cdc7aa80c100ae0a5c148829b1e6a3d042c08f168183170417981c4808f170439b82f32ac65c62014c0290332030402390912eaa04dc08b81731fd604045df864c8203011c08b8173032a3faa060c199008e045c0b98feb01824514024850922a60f1cbbe40c1808e045c02580c102021a7c09c801f055e109209cc047083a045c0b98feb026e126c0cc9091007a0e8c42c87bd005244040b386ab09e24ac43364101822e011c0b98feb026e126c0cc90910052106c27882408183011c08b81731fd604dc24d8199212200a4bb282408053007c023811700960304080802902f65a52014c101008e045c0b98feb00520f6432640298052052c023811702e63fac08086e90182) (ReplayFast.packedGroup 6 0x8a4079826d04bd051e41788290f8e237c079813f01420dc43b8411b8bf608ac12f87ff0ffa210447383eb0b5a1bc207bc0d305b21bfc08d814701e603dc05081cb0ee2554c1a3882a828f1f0c3df87fb1062097c19482890659046e0e981c92aa6570499140ad80e2010411b8cb5182e08e4649870f19d601d436e85fb14b633241348053015a05fc0c0823d1a0a1c0c32d8531224608ea056c0710082305c65a8cc9009601d42fd80530dba2cec02e80a5800204fa02ec8e911d6238c42087c710020fa4079825f014a0a5402e87030291010603a805300961e3c08d8af516562c8449e85fb0dba09bc0599655163223a446f88eb039607244538841105220c44009553063e118c1f583e9019a097c16c8237047e14342d880410752099c33a8b3307562cdc0a980ad0596050c02581ed09ae18441a3943f168102b61d08053028608240cb81e70506380cbc887cb025e02b4815411b8f1e06e4768811b09b23214a508cb282372fdca508c0e80eb014c038804b01e201d46858b3f00f6115c08d926d114a540c00081de823703c46858b3f199a046c13d9323294233ba08dcc95085e0c340688263023501d6078807500f62d9c5978119169252842f2853d163a453c1318b6103c642c203ac0f100ea051c22b8b4925922cbca5088470bca14f458e87fb04ba098c2f380af1e81051e0788b67198a337c2268203069234c41c294a1108632ac76192e30472098c161407581e204645b38cdf04060d241c2884b0f8e12bc4278d31294232aa029c2b100a6051c0ae82b500ea137427184cf19f2050c10490e100962d54964884b0f8e012c02a820902860a6c03984b5061a071c00640758286133c104807300960a6c15a90e100e201d40788b671a16337c1018349070a212c3e384af109e34c4a558caa80eb01c4270807519e905263e1883527a603ca066c2d70292554a03ac4e102860824039804b053601c40cb8791179e2d445488a95197a334c2fd84b700ea0d24ba9828b03aa0764066884706e20c743fd8ffd05ae097c01e95d885171e4410184b70bde579406581d501a2211c4258843032a1fec3e388310312097c079828b052a0afc64694a119a10afe19593ff0df6359215ac0710345071e065866e828f133c0a180710412051a029c4cf028601c41048053028f54640d1405387a6000c15884cf028601c4104804b053601540a3832704fe02bcaa1979101ea0a0c18981c700a502be01480af0119051e1e984cf2942179415a808d028e1b1215ac0032a86181c07a8670856301c40af40bb80960ab42fd80bb18f6115c58942ad8e5e2fbc22b85f0815b050c1d0817301590a6e55280a329c509ee1038205167d09ce14d852883bf1e5c0ef42498ab60ab43484243894a09ca118d4e50c560a5c25d422582d6110210dc04b0029086610d8570838f012c0e3421781a6346a0f1c3fd088d06e622b876124de0c32078c1b903c630ec078943716f903c60cb80f103c7009c0f1800b08aa30fa078c0f11875078e22b8b0281e330a45be817b2a1a2b2c61b8c43099e1394618939d112222140788c028373012c61f8b03019f1164013407580ea033c96941a18f463f0a0cfc447005105561f08f528297024cb6e414588ae342208dc6410f7d00960cf802482232d1c0134103806e3ea2030c019001e2274025964100c103663c8878d18bd02c63c584c512510226ac685df0889021e058913680b72bfcb678b0480730364271823480633ff42be9066804f00e48b2802722c2016c04391692a8e00c202dc3e51e9900e601895431e9a021c8b485c1004e45841e7805a806344f404490890b6200e402580270062114c0439169200a0bbc180911f225e043c6b885cf04863f02044c039004e040a043c027010e121c04380270b2e012c043913d000642240189005004e173c2ec82432cb2174c2464087804e4584043911f05d244bc0448f4d2a86051c3654089806240140019089004e458424e83e522ca06140d08fc0810f000c8448031200a009c8b0810f010e1f3498287ed11b210ac472957922ca550c0c285b725b2123407a9266810f00c480280032112009c8b0849d2add00c601881671e9900c60189165004e0f948b0405ba71a452a01cc027090d00c601391612ad244f40b383db1e99009e0b98f4d022200c404f80bf2296016c1c98027023645a40a29569030a558c80285d1010e3f043d884092112459c2468e3d22b2085c0dc87e70fde022401c9574828b044404f80bf026b05ccb1d411ba75e045c44c814b0c0d009e08881350062027c05f8013004e046c0aa90052f224db489e9627094a45a42c681e2826b044404f861908ea139c0bd8606817f12e4aa7801b0c324ca204fc031022245940b59005017e12e423c911f026a422404f91690ba2129434e913d0866105420b84092182459c246821922b1027e0b98111013e004ca1c9746826b05cc15840bfa2ca05cc05f4031806205ac802403182e63d34018811104621f3409a810f223e05148b283d10ee6452a0a2c249022205cc7a6803104621f340018135021e447c08584cf08f20514272833a828b1ad411292d90bb60ba42c582e7250209ec0a2424982e63d3401882310f9a04d4087911f02221dcc0b98f4d22960f448b285b72c7508c600187ed022205cc7a69089046245a435482490b82)) (q (ReplayFast.packedGroup 6 0x2e94056c4190269026e018800b03f6058401081712f22029c0b584cf0006026a052c057046a115c148409b8bce045c023877b098e080462440218dae000c01080f50149008633580032f22008404d82cd272601a4052c0970149008633580030bce02b42ee82b9000a0774034851300420892056c027001602b49c7871929b24a3c052846703ca1054a1e40ad82e658ec3fa82ce8137179c730809b000a03d40ee8339015305ac075409b8492025c04d94ab014b002c0138471274a0e6c233409b9cc238fc005800f04b6561a04bc00b050e1774928979108ca398433581f3014a0cdc04b82c91c7e06541049586812f49442ee82872f2239840528337274a1194238839b0cd607e4013800b29564a3c0f280e302720c9c281809b012e0d5c1aa8cc308a1029692885dd050e5e4473084650cd6002c9d28693068249540f69499251e176c9d780ea812f1774928828708ca105c167823080eb045c002879900ea4e943a540758f3216d439a812a800b001403c807501172e9409a80f480f300143c94075811a001620a841900ea0014aab92b100f2193c000874100061a0c02b407988164574aab900d08323f1c2dd957103ae45b2002d3af000a16242ab4075a2f62e948a880272a8615a2036c07518e6012c5888c6b00f201b463c807100ae31fc0458c81050a3a8c63b80b50305022e036950d18f101e603c805700e231e403a8c7318d6134408c8c5e80f301e4640950d18d631e435b8c5e80f301e463c944711562134b038c5e80f331ac03a8c7300f2317cb0388471096221442f939d18ee3a8c63393ed18fd01e603a8c73029a313203acc6b00f201b603a805700da31aa03ac07100ea31e203ccc7918fe317c06c82c500e2015c6409607108a235c0258b1103fa148405a86c10e561d6427095e680db1474036407580023204036851b18d501b662f95cf09ba31aa035c257063d01a62d9934a80bb596c9ef405b809605940ad868080a70db4018404180d600a2018c0710096014c01882ad0176010402d8b0f16261a5c583405b85f631ec13c8c4a80832c24623820d18c100c6029814300e208240258031154a1434020805b15ea2cec5908b3f0bf61b7421e88e911be229c414812308c6072c09c831f00ba15e4944405b8082050c1048031154a1434a7180a100960d8c0c3805300e2005402d806d196a1b7403a813908b234242bc814f01863494944840300d20aac2184075982e01ec2fd80f30f86238c052406d8f1e115c3b0808b048e228c065807b110a238c0da8bfb01660f4409e405b81e2342c03d827b08ae08842aa4041828608240188aa50a1a538c050818700a601c402595cf0082016c078807b00da032c1cf878b000235ba036c04b00e2014c018818702860824552850d2b9e010402d80f100f60a6c0e28f4e80b7080c0a18209154a1434ae794e301420d8c0c380712bca212c3e3805b17fe01ec08380ef0db6032c0da8cc080b7080caf2884b0f8e211c471882d0f22043418b86b901d60b54aa981d903ea0f8c0d7404196ce2bfc59287910bf60c5c46f88eb10522134253838d16d2072cb388ede8063014c038804b00ea00c43c88041012e211c471805b02322bfc59285fb062d016e3c88097108e238c03c83170bce17ec060832715fe19a444195cf0d2a01b402d4097a5920e1c1a48b2c80f31e445928b1f15e64b241038449069217ec4218b2323a620c4a5087590ebe2c5ca17826303aa0d2a020c03100ea014c038804b05f6080caf2884325c6010403c8cb117fe480c08394a10ebe322406893c080f3080caf2884711c6221417d86dd062e041c2f383c907c603041938c07283252842f28c2d17f20ecc0468263073a3d02020c2032bca210c418884711c60bec0a1807100821b7408681070d720fcc1a48c252d3e30f41b8853101d65b5c619404184065794421883110961f1c42387fb05f632c45ff83490bf601ec08384b704be03cc3ac93d4806301d4029807100960104018807917f601ec5904079809601c402081430dba025c57a8b3b165624f42fd80790f1e595405981cb039223a446f88e1114e20a4418880f0aa6033418f95530a1a094c16c800109f22d0428886fb17a20cac05082670c5e0a7a04bc07100f6305c1028c111dd2000460e40418272528400095330dba010402e845708dd017657a823916310106020845716562c6423e8b4080833324649847d1a1900c603a80530006050c03882090096010460b8b3b196a17ec36e803104ba1ffc3fc87fd0f8e20a447380f306361bc409f80a105aa1ae41b8970f049900c603a8071008232d436e8c170bf633240258b3b00a6050c10482370472324c01882d7019a051c165811d029100c60388041196a305c11c8c93046e295c52d8cc900962cec05680f70062025c1419791005100c611b8181047e08dc03a85fb0152014c08d86dd0006050c03881970372182c30d823d0fca05fc3e8805d025e04fc1b880308373000c02582830ace01540e2820a8293014c0a4411d85d204742c7858481ef01c40208cb5182e08e4649823700ea17ec664804b1676014c0a182090d320b6407b811d029305240c0d28f0c0d05268c981731eb903de07380f6815b01c40208cb5182e08e4649823700962cec03a85fb0152014c08d8cc902861c3c16580ad01ef03dc67540a98152) (q (ReplayFast.packedGroup 6 0x2bb200dc2f5024d00662f38607060201d200ac005012d003e012803f001e1e643498ba70159003e01f8173004a1a2433393af1cae105cb1d86890cce4ebc00086690ef2002c00a87992dce504c084800f0032006cac3817101aa04b40ab403f8c32017c01f85b7090e2d7c2e7405f81ea0fea02ed2bb046500960058799000a4a443498667275e543406a80250842187400c8055264e58ea012c7990d26199423892c12522002c9b69563002200941408085004d0036053808d1792012c5a98d4f012235443c28cbf0dba022c69e814d013e33dc1ac9607108e212c03c882d11c61f64a53800d0156017c8cf81ab00ee01ac72386ec801b32fc0458d3d029a353c05380911aa202345e48cf72c0e211c416804b16a6210c971822d001a540411f94a7108a235c418807906b21e1454e8c6b00ba141c66a86fb28e613cc16c92cf043101760538cbf011634f40488d51011a2f2467b9607108e20b4a80823f1096217c025807906b22d4c0fe8a991a864f7cb92805d075a02c204fcd4f014e32fc025809f16a5022e0468bc9012235440508d490a3e33dc0458e6e8143353c0538cbf012235443c2808d1792012c5a9821109ca33dc03c83592c0e211c4258843105a1f1c97180070142151409490e12a3201cc2f7884f1a3652ac00640a183aa074c0bb84b7045a06d403980df001901e60468bc919ee581c42587c7014e012c5a9851f0a3201e46a4409199ee32fc6a780a700962d4c36e8091013f13646a44091814e012c5a98107099e158202fc04b16a633dc300884b0f8e1c6c0468bc90156017a046c04b16a633dc10180011aa21e2c0388d49013e02342868e190ab1023667b80711a921e5c0a1820900962d4c000809f011a02446a18d1b03122f4406981c101420d1ca07409f80e2022a048c0011aa201c46a48797028608240258b5305c602346a193c903122f4466a81c10142053c0d8834d2596039c006408d9aa2012c5a982052a1222ac426838b14d231aa045cd490096115c5a94089800a225a03ccd43095e3a8c68d405f99ee04dc0fa8ea3042d017602e972509d63c2a002c0052a1a022400280710116035c31e879300be1054aa4830100f2084c07c408b811602243288501000a009c003808d01fe5e64157876709ca45340fb840b0a95022e04495dc80bf0224025805e8113022c20a80050f3a0224285408b872e0016013809f016e0244045804b01760c9c05780048177024405b863f0c8e022c025844708060a7401481ed01c2039439480bb0182023620a808c818307940f68643018206fcaa4841e8183140c00240bb89ee000c0258345057252ecb6e96b8816f02440258b470182067c04fc09108160232048c08b0c0e03d40b980048117035c02583b70c96102c5a380c1088e032c01440898116181a034c21109ca5462033c6d700cd0016323806903da02442018089000a105405b96b8812301a40f68091267a0012048c069081602dc046408980d207b4201809f000b01a4044819306ea00e400280690322064caff808901220dd4157930f099e000c313804b01a2093c19380ba81a3022404883750006198204fc069013e02debc8861903ba0cd401c409f80d20abc987809f00960224002806903da100c193810100061d8a002c79d01fe1054002808c80d30014034879d01fe1054285406980d2001402580b7038a000c3b28029011a070c20c840b1a4a530423380e90bf613c205bc151081600a434780b68177069420c8f6880d30014157806900964fdc0a8840b004e2b2c201832680d30014044804b099e05c4149863f004e13dc046841908161054a1e83270e5a0a741a28754800b000c04482af0096179c05d80690d162e940028039004e0dd4174832101a258ec20584151a4a03fc19340d18f02037409a8419082a0eec789833d0946391a044c64b0061019e125806701110336025811081970b1c13e40bb81ea140205ac493048a450a004c5b10532058c0d987ef00121eeca2b40a7984e02d45bd8071187202ec61a850f00962c041028c19014e310407887c509be1b0445188e3021a3002053c0b5014d02ee05a8b7b031202ec2978cd681770d1c60c8c27016a2dec0388c3900960004620851b01824ed205ac0bb188202d461780f10db6309c26a96c1183102ee05d950d187102ee61380b5185e03c426a854f0a3a041205ac0f100962c040fe8c19016a310461385210d820d640a0875909c20d7205ac2c51872309c05a84df01e102d660c8c39184e14748ee88ab109a012c58081fd044502a602580c0814f00045bd405d80ba581a052d7711ea5026e3b4855c812f0acc01c40338dae00e404d8471012e19ac0f982bd050e002cbc480a504e2132c053800303465dbc1939231214e3e2487491ff245e169c01990e303a1029e05282712f124d2c2db8398814b00e404d92c1288a025c052934b2c2602a2052d7890072026c23880970cd64a3c07180030576031413b816b0da203aa04dc64b0071025e01c864b012e0bbc2da866b03e600e49a5928f00060c1c0f682bb2ae2049c0628602812f087401cc00b0006008407a8097013600e43cc929108ce009a01cc09b0062000c01080f5012e00e40af91328073002c01380390149026e0108aca803f007ca5d40218042191c21b402182e2058401080032f22029c04d80970572) (ReplayFast.packedGroup 6 0x40348c1917b0946001c02940118066005420b840d004e000c002800f0cf600447ab8f351ea205ac79080ab0052111c0114033882e009c002800f015e0f8c0194015800a105c0138049002a008e00580cd2a1a008a024c00f015e0f7c1f34015881a105c0248003002a009c0058167024e02a2024c565051e158a00ac04f002a49ca011c00b01bd0056005841707de009c206804f000a003c03f857f0b8a04940068049054642448ae80af007a0a8402e91372202008c00a856525120332025c40922f5012600280478cf6003a01cc3e307be3d3a019cf570e3e3d42010c1e91f85007e0058606802742441f18f34801f004c7aa8167001d004e007801f228e55a4009401f87ae009a007c00b001e181c8c0400f803e003c07d401f8006003c849801f230200447aa401f801600642ca85b7001e3d5400f917d24ce105c865804d00b2094c03e401f8016403c00c9185094616dc0078f5524ce432c129842b0fde4c14099819d030a3f22009d18100230f8c013400f801e05cc8bb400f8016083c00791470006424c2d8900f002200640188405230a5964143801f00a900461ec9180801f04d4aa1918102e645dcaa391850dd203c2005c03300161c64046400b8022002c3cc809c80170044a5580030016003c00280130bba0aec08f4013802252ac00583470026046401340138022012433582d1099e52ac010800b0332027c01340118066002c025801100260e9402884e702c2023401080330006003c00297910c3200640238077195e11ec14080390cad014602480330006002c0078005011a5e4402f938f0bae32bc1408fd703e25dbc156404b811a4db40194049809200ca01cc005014100ce01c80030016003c002802700661e64a18809d0c4a046a019c005001e009c001800b0096189436b80330231012e01c8021001e009c00580b9023500ce01080390006002c0078005023604bc02585fb013e1c141e983e100663dec78c82991e6d00e60108027001600e4001800f000a109c210805100ce0ff427e8119057604bc09085fb017e0d1c17f96ef013e212c27184810f8e346425780f280cf0014007842100ce0d84044959d0dae56a2033c00f00063752028c36f01b500e6001800f015900ce002800f084e108430c84cf0d8658ac0d48707103d002e3ce80b1004e54343ce808d0c32001c0bd8acb09ca045c005816b013211d42c1805f0cce025a007c00f02e601942f0808c802b0a94232400f811a061404680bb2f22030c00780c70066000c00a95a302d60064075833700720b84062816102e20144b1d400f811a006405d816b02e201a40188347099e009c2f3800f013e019c04682e9017e0d1c0b584cf004e006400185e7001e01bcb1d808b01ba02ccb8180d68167038c0598457198d037607887810d7a05e406e40d7a956039c60b8c9301ae08e435340e788ae0472071c0e301ea039c22b8cb481c72e8422b80e281eb59d465e409f817e0484089812f2e0603d4b3a809e80d3031c06180270f3a001c034839b01fa05ec04b8123227d02ee05d808c826b550c12c40a38e3e128c051412982fa181c922411f8236009a07ad20301e902461a98090822300141b9410d8b8255c202dc14300b503f60028644818f001423840c3800a4e9205cc0050a75028e2d58163023e4f62029c27f088e00a4054402180a60014086814301fa082406380b90186028c0888021011900c609480c7006104a6002810d84ca00c207ec14314d200c2074c57b027500b6016845501d102fe086816f017e04a2077c45908aa035a06fc0ef01be113469a40ef88b2112c07e40e988ae0982070c0e12019034e00180ac81a3051407b40b3819604d447580ef01d202cc06984e3087a0c942f3808d01bd02ce09a88eb111603bc07480cb0166037c19284e104a902ce3c8879d0422009c2b584cf09ca02cc06883c9283104d60748347109a032cb7794c503fe034c038852281c306dc01340bf84060382045cfa7017e44fa03bc21b00ed012e025808a804b012c01241138096044a00fc04b003d04be02594c0825b012c0a54129809606b2093c04b0551048e02581bc812b012c04a40a38096028a090c04b027100b6025802c823b012c29f411b8096119a08cc04b064d044610d81748047012c011410d8096076a084c04b2c81041e02594ba8193012c064402b843600aa082c04b15e904060258b0881ff012c59540fd80962d2a07cc04b166903de0258b3c81eb012c59240f380962d42077c04b165103a60258b6c81cf012c59040e580962b9a071c04b15c503860258aea81bf012c5b540d980962cda06bc04b167503560258b3e81a7012c5b440d180962d72065c04b168103060258b3880bb0a3402e81ce8177061424340b79f3a01b2007c00f011902c60029290815f46048c1871f22f502b6002863481570a9c2bb818e81431e6406a409f974211245ce4055850e3f5c16d82b724b2090c141400b80921e74002800b00aa05ec050809f01f902860058acb09ca062c0bd847702d2543401380070092045c89f4049809249cc2db967e80670e6c019409f8086048204ec0052581025e002869281231bec04e408d800a1a42045c113043e119a042c1731f4d01e62a190a680ef5e449c7818c80eb52ac657406b8bea17e4078405f8b6e181201fc003000a5bca012c20303fe)))) (q (q (ReplayFast.packedGroup 5 0x8bc1d1885910aa1f4446181311fb60c04804900b202205641748ffa805f0c0400b4015802e0c0400e8015005e000c002870d118d00be00e80e9050e04b42434017804e005c0018005005a0ddc00c83df010d005e0098023000600b400285dd24a2024c00b800f050e041c0cb8011045e3e9c09987cd10aa23bc841829722550046aa18010805b05cc0094023850e016c01c4021801a18b4357401d800a000c01082db0c4600bc92c94ed0932003c00e802d050e00c41ba82ff05d20c8415b8e47004500860018fd7003a00b41438033004216dc0188375066604aa010c00f000653bc017925929da00b417f82e9056e1aec0119579021e008446c80370f9d00ce017800324b23f5ca76800f003a00b4143805500e20dd419880332a8653bc37481ef01e2085401440338006003c36f8023005a0c84017925905fe0adc35d8f131c8d0076016802f00061c6c002800f29da49642d3803305b6017437494ff2a861b3c0358023003a0bfc15b406b85d200b202ec02d000a003c017800324b2169c38d8039056e1aec2b782e911b2008c982810f0d5e55bc081403985fe00b2019c02d000a003c001802f24b253b424c86230b4e0e8c42a88c30e3657dc1748022805b000c016402f80060c04016c0050bb9008e83f82991f7500560c280108027009c00f96b9000a00e40358015014a000c009807d02d601b40698f17000a003c7ab843900fe10247a54015803e5ae4ab1801f2d7200e4035802707c63f1c002800f002601f40b5900d005a00bc00a80af0872008a017c0050602034c019877d04e500b601383e3003e00e4b5c800500d605ac03e8fc7005e03b4007805d085221848ae84090dee00c40164039804e007c01c81552ec501fe7908f511e6a028c78b407da9fe0f8c367406b8a6e0042012c06b00ed002e0058024801b002c00640778016029a036c00b00d901be00580d080d3002c04a406780161972016c00b0059017e00580a880bb002c13f405980164d0a02ac00b0f3d014e0058cec80a3002c07b404f80162ec2026c00b1a1d012e0058d068093002c680403d80163442019c00b057602da010cfc7000a003c2cf8fc31f96068424e80031f5200f401081a71f750086010803300063ea47e18fcb093a001400783af005204541748fbc806707347e1401580060052011c40922b90056848802322ea00cc0088fc7230600140078163002a1fb4461840905da45ec0ac91268067008c8ba8011000a003ca7790911f8e460c8068e3d093a00543f7844f0095008e84880111f8e460c002800f02d6403400a80a3009500563a2915c8023002c00a8027081a105c0b9816b0022) (ReplayFast.packedGroup 4 0x7600d801f001e011403180828037007c0338f52802b003c09a8014802f019400d401580ce007c8a2400d802a012c75180530a4e0144007807b2a1a00f4038804f003e019c00b84e5009200341d5852124264a9c7cc4017802a012c2938067009a01c4027950d007a003429084e102510056006950d007a14542748051001e01ec02680670f0a1b04270801500920164a9486db03d5005600f84e51f2e492c361889901364c4a007c0f100ce04140078c1d2a1a305cb7f80f10dba2fea007c00501e2003c2708c10801f005400e8c1300ee005c3168be501e2019c3c6810500e22dcc60886c10a4254a447488e111ce222442f88d7119600440488315182a30145fb8527001d007603b8015020a1164033801f09ca48b200dc4e50422054c265952b103e1b942938550802f041403b845900ce007c91a4015982e01dc078806709c604147ba86c11821004636d84d5071d003e13a81e0800300b400e8287002e0054021810900c2008c0ae816d011e032401580010376004405a80230006005c00e8015050e010c084806102ba05b4047802b01920004008822f000a003c01990831ffe16ac017914900420ba488e401182ba0044086801a8067005c143801502da057400e804300c2023c015810b019206ec0cb8005001e008c00183a10b52)) (q (ReplayFast.packedGroup 3 0x20442387fb105a0034036823721c2110c63a9501189d002e12e880d070a4c5c005400f8a0a003600f80288013002401380ef00dd002600780012a1a0034004807300e208442fc807b019603e407281010a42007c06a84e10d82005406c856d11d22384444885f11ae004404880c101fe064c2838040802b1b0410884e502a611cc92540098012003406780d48013006c00480150742007c00784e52e62524401440098036005400e8021002e0e840018067003e000400484e107a6090403c4009800a42b482d8fd9249259649258301226e066c00440218d86000c033801f000233c4856905b2cb2492cadd82dd2475) (q (ReplayFast.packedGroup 2 0x9c02f8007008e0f4c24e91452a8e460a000c135001e089c0028167002200d40008029001a0064bc88027010a01d40344001801e089c002800d05760d1c11b816702e60024000813500e6034c01f81111f4e0944005826b0dd202f2008c135001e089c01d800d800201b40b3816d02e60024039803100ae) (ReplayFast.packedGroup 1 0x26000c0b9801f0002001401283d9026a001a000c0012121001e0009082800b4234000c01302ce000403b801f000a05cc370807701c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34087 : (runProg 6 (evenMask 217) (s34087,get4 s34087 0) p34087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34087 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3515,(R (R Z7086 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R Z4426 u91 91) u96 96),(R Z7778 u104 104),(R u15 Z762 15)⟩,⟨(R u102 Z1901 102),(R (R Z5244 u84 84) u91 91),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6178 u24 24) u88 88),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z178 76),Z3710,(R (R Z7204 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1072,(R Z4644 u124 124),Z1072,Z1072⟩,⟨Z2138,Z5416,Z2138,Z2138⟩,⟨(R Z2882 u24 24),(R (R Z6395 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z401 u104 104),Z3882,(R (R Z7408 u24 24) u88 88),(R Z401 u104 104)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4781 u84 84),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2338,(R Z5740 u96 96),Z2338,Z2338⟩,⟨(R u63 Z3138 63),Z6683,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4174,(R (R Z7564 u24 24) u88 88),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5075 u91 91),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z5955,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z6850,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,Z7104,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4468 u91 91),Z7804,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5288 u84 84),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2743 113),Z6227,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3759,Z7254,Z247⟩,⟨Z1108,(R (R Z4668 u106 106) u124 124),Z1108,Z1108⟩,⟨Z2154,(R Z5490 u106 106),Z2154,Z2154⟩,⟨(R u49 Z2930 49),Z6535,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3966 u124 124),(R (R Z7495 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1447,(R (R Z4827 u91 91) u96 96),Z1447,Z1447⟩,⟨Z2367,Z5823,Z2367,Z2367⟩,⟨Z3195,(R (R Z6734 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z691,(R (R Z4246 u84 84) u124 124),Z7695,Z691⟩,⟨Z1712,(R Z5123 u91 91),Z1712,Z1712⟩,⟨(R u49 Z2543 49),Z6008,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z7146,(R u1 Z45 1)⟩,⟨Z934,(R Z4508 u124 124),Z7839,Z934⟩,⟨(R Z2025 u104 104),(R Z5311 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2787 102),Z6332,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3817,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u102 Z289 102)⟩,⟨Z1142,(R Z4704 u124 124),Z1142,Z1142⟩,⟨Z2229,(R Z5639 u91 91),Z2229,Z2229⟩,⟨Z2977,Z6579,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z496 76),Z4018,(R (R Z7526 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1496,(R Z4858 u96 96),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5843 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,(R (R Z6779 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z720,Z4298,Z7738,Z720⟩,⟨(R u36 Z1820 36),Z5171,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2575 113),Z6070,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,Z7167,(R u65 Z116 65)⟩,⟨Z1023,(R Z4544 u96 96),Z1023,Z1023⟩,⟨Z2084,(R (R Z5371 u96 96) u124 124),Z2084,Z2084⟩,⟨(R u63 Z2824 63),(R (R Z6368 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3859,Z7361,(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),Z4752,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2256 36),Z5704,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3036 63),(R Z6632 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4130,(R (R (R Z7547 u24 24) u88 88) u104 104),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u90 Z1531 90),(R Z4896 u124 124),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2496,Z5863,Z2496,Z2496⟩,⟨(R u63 Z3242 63),Z6829,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4340,Z7756,(R u79 Z742 79)⟩,⟨(R u36 Z1836 36),(R (R Z5195 u84 84) u91 91),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2634 113),Z6132,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,Z7047,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R (R Z7090 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4442 u91 91) u106 106),Z7782,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1955 102),(R Z5255 u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6196,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3722,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1081,(R Z4650 u106 106),Z1081,Z1081⟩,⟨Z2142,(R Z5439 u91 91),Z2142,Z2142⟩,⟨Z2886,(R (R Z6400 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3886,(R Z7437 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1331 90),(R Z4788 u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2345,(R Z5747 u96 96),Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6694,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4184 u124 124),Z7584,(R u79 Z648 79)⟩,⟨(R Z1629 u28 28),(R Z5081 u106 106),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2531 113),Z5964,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R Z6864 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7131,(R u65 Z32 65)⟩,⟨Z876,Z4484,(R Z7822 u104 104),Z876⟩,⟨Z1977,(R (R (R Z5296 u84 84) u106 106) u124 124),Z1977,Z1977⟩,⟨Z2755,Z6256,Z2755,Z2755⟩⟩,⟨⟨Z259,Z3763,(R Z7275 u104 104),Z259⟩,⟨Z1112,Z4682,Z1112,Z1112⟩,⟨Z2197,Z5495,Z2197,Z2197⟩,⟨(R u113 Z2946 113),Z6547,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z3980,(R (R Z7499 u24 24) u88 88),Z459⟩,⟨Z1470,(R Z4837 u91 91),Z1470,Z1470⟩,⟨Z2377,Z5828,Z2377,Z2377⟩,⟨Z3199,Z6740,Z3199,Z3199⟩⟩,⟨⟨Z695,Z4254,Z7703,Z695⟩,⟨Z1765,(R Z5136 u124 124),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6019,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,(R (R Z6903 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,Z7151,(R u65 Z65 65)⟩,⟨Z941,(R Z4524 u96 96),Z7846,Z941⟩,⟨(R u36 Z2035 36),(R (R Z5345 u91 91) u106 106),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2794,Z6339,Z2794,Z2794⟩⟩,⟨⟨Z294,Z3828,(R (R Z7317 u24 24) u88 88),Z294⟩,⟨Z1167,Z4712,Z1167,Z1167⟩,⟨Z2238,(R Z5659 u96 96),Z2238,Z2238⟩,⟨(R Z2988 u26 26),Z6587,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z524 15),Z4026,(R (R Z7530 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1502,(R Z4881 u124 124),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5847 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,(R (R Z6797 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z726 15),(R Z4306 u124 124),Z7742,(R u15 Z726 15)⟩,⟨(R u36 Z1824 36),(R Z5175 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2594,Z6079,Z2594,Z2594⟩,⟨Z3399,(R (R Z6957 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7171,(R u65 Z127 65)⟩,⟨Z1032,(R Z4552 u96 96),Z1032,Z1032⟩,⟨Z2107,(R Z5399 u106 106),Z2107,Z2107⟩,⟨(R u127 Z2840 127),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z3863,(R Z7378 u104 104),Z349⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4761 u106 106),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2295,(R Z5726 u96 96),Z2295,Z2295⟩,⟨Z3085,(R Z6646 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z606 76),Z4142,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u76 Z606 76)⟩,⟨Z1535,Z4900,Z1535,Z1535⟩,⟨(R Z2504 u104 104),Z5867,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3249 127),Z6836,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4348,Z7762,(R u79 Z746 79)⟩,⟨(R u36 Z1843 36),(R (R Z5201 u84 84) u106 106),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2652,Z6140,Z2652,Z2652⟩,⟨Z3489,Z7058,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R Z7094 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4450 u91 91),Z7790,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1959 102),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2712 49),(R Z6208 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3737,(R (R Z7212 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1085,(R Z4657 u106 106),Z1085,Z1085⟩,⟨Z2146,(R (R Z5457 u96 96) u106 106),Z2146,Z2146⟩,⟨(R (R Z2908 u88 88) u104 104),Z6428,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3927,Z7450,(R u1 Z415 1)⟩,⟨(R u90 Z1339 90),Z4796,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2351,(R Z5751 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6712,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4194 u84 84),(R Z7615 u104 104),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5085,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z5979,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R Z6868 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7136,(R u1 Z37 1)⟩,⟨(R Z888 u26 26),Z4492,(R Z7826 u104 104),(R Z888 u26 26)⟩,⟨Z1993,(R (R Z5301 u84 84) u124 124),Z1993,Z1993⟩,⟨(R Z2774 u38 38),Z6292,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3771,(R (R Z7293 u24 24) u88 88),(R Z272 u38 38)⟩,⟨(R Z1123 u88 88),Z4692,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2210,(R Z5594 u91 91),Z2210,Z2210⟩,⟨(R u113 Z2955 113),Z6555,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3992,(R (R Z7516 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1481,Z4848,Z1481,Z1481⟩,⟨Z2384,(R Z5833 u124 124),Z2384,Z2384⟩,⟨Z3203,Z6746,Z3203,Z3203⟩⟩,⟨⟨Z705,(R Z4270 u96 96),(R Z7716 u104 104),Z705⟩,⟨Z1808,(R Z5145 u96 96),Z1808,Z1808⟩,⟨(R u49 Z2551 49),Z6031,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3328,(R (R Z6918 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R Z7156 u104 104),(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4532 u96 96),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2039,(R Z5352 u96 96),Z2039,Z2039⟩,⟨Z2801,(R (R Z6352 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u15 Z308 15),Z3832,Z7343,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z4720,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2243,Z5683,Z2243,Z2243⟩,⟨(R u90 Z2998 90),Z6600,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4034,(R (R Z7535 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1509,(R Z4885 u106 106),Z1509,Z1509⟩,⟨Z2465,(R Z5851 u106 106),Z2465,Z2465⟩,⟨(R u63 Z3232 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4311,(R Z7748 u104 104),(R u15 Z730 15)⟩,⟨(R u36 Z1828 36),Z5179,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2609 49),Z6090,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,Z6998,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3686,Z7183,Z139⟩,⟨Z1046,Z4628,Z1046,Z1046⟩,⟨Z2122,Z5404,Z2122,Z2122⟩,⟨(R u127 Z2849 127),(R (R Z6382 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z375,Z3873,(R (R Z7398 u24 24) u88 88),Z375⟩,⟨(R u90 Z1319 90),(R Z4768 u84 84),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2304,(R (R Z5732 u96 96) u106 106),Z2304,Z2304⟩,⟨(R Z3095 u28 28),Z6656,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4158,(R (R Z7556 u24 24) u88 88),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u90 Z1545 90),(R Z5061 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2512 49),Z5879,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3253 127),(R Z6841 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4356,Z7766,(R u79 Z750 79)⟩,⟨Z1886,(R Z5205 u84 84),Z1886,Z1886⟩,⟨Z2658,Z6151,Z2658,Z2658⟩,⟨Z3496,Z7072,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7100 u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4458 u91 91),(R Z7797 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1969 102),(R (R Z5265 u84 84) u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2732 113),Z6216,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3746,(R Z7241 u104 104),(R u65 Z233 65)⟩,⟨Z1095,(R Z4661 u106 106),Z1095,Z1095⟩,⟨Z2150,(R Z5481 u106 106),Z2150,Z2150⟩,⟨Z2912,Z6496,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z3950,Z7485,(R u65 Z437 65)⟩,⟨Z1361,(R Z4802 u96 96),Z1361,Z1361⟩,⟨Z2358,(R Z5819 u106 106),Z2358,Z2358⟩,⟨Z3175,Z6721,Z3175,Z3175⟩⟩,⟨⟨Z683,(R (R Z4212 u84 84) u96 96),Z7688,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5095 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),Z5999,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3292 127),Z6878,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z7140,(R u1 Z41 1)⟩,⟨Z922,Z4500,Z7833,Z922⟩,⟨Z2015,(R Z5307 u84 84),Z2015,Z2015⟩,⟨(R Z2778 u38 38),Z6312,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3810,(R (R Z7307 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1127,Z4698,Z1127,Z1127⟩,⟨Z2217,(R (R Z5607 u91 91) u96 96),Z2217,Z2217⟩,⟨Z2965,Z6568,Z2965,Z2965⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4004,(R (R Z7520 u24 24) u88 88),(R (R Z485 u12 12) u26 26)⟩,⟨Z1491,(R Z4854 u96 96),Z1491,Z1491⟩,⟨(R u102 Z2394 102),(R Z5838 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3215,Z6759,Z3215,Z3215⟩⟩,⟨⟨Z714,(R Z4288 u106 106),(R Z7734 u104 104),Z714⟩,⟨(R Z1814 u100 100),Z5166,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2571 113),Z6062,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3376,(R Z6939 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7162,(R u1 Z91 1)⟩,⟨Z986,(R Z4538 u96 96),Z986,Z986⟩,⟨(R u36 Z2049 36),Z5362,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2815 63),(R (R Z6362 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,Z7354,(R u79 Z331 79)⟩,⟨Z1248,Z4728,Z1248,Z1248⟩,⟨Z2248,Z5694,Z2248,Z2248⟩,⟨(R u63 Z3023 63),Z6612,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4046,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u76 Z593 76)⟩,⟨Z1516,Z4889,Z1516,Z1516⟩,⟨Z2478,Z5856,Z2478,Z2478⟩,⟨(R u63 Z3237 63),Z6808,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4322,(R Z7752 u104 104),(R u15 Z735 15)⟩,⟨(R u36 Z1832 36),Z5189,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2623 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,Z7028,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3701,Z7192,(R u36 Z157 36)⟩,⟨Z1063,Z4636,Z1063,Z1063⟩,⟨(R Z2133 u106 106),Z5412,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2859,(R (R Z6388 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z379 u24 24),Z3878,(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z379 u24 24)⟩,⟨(R u90 Z1323 90),(R (R Z4777 u84 84) u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2319,(R (R (R Z5736 u96 96) u106 106) u124 124),Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6672,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4166,(R (R Z7560 u24 24) u88 88),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5069 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2519 49),Z5931,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3257 127),Z6845,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4366,Z7770,(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),(R Z5218 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2666 36),Z6164,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3508,Z7079,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R (R Z7087 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R (R Z4428 u91 91) u96 96),(R Z7779 u104 104),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),(R (R (R Z5245 u84 84) u91 91) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6180 u24 24) u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3718,(R (R Z7205 u24 24) u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨Z1074,Z4646,Z1074,Z1074⟩,⟨Z2139,(R Z5417 u124 124),Z2139,Z2139⟩,⟨(R Z2883 u24 24),(R (R Z6396 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3883,(R (R Z7409 u24 24) u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z4782 u84 84) u124 124),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2342,(R (R Z5741 u96 96) u124 124),Z2342,Z2342⟩,⟨(R u63 Z3139 63),Z6684,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,(R (R Z7565 u24 24) u88 88),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5076,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z5959,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,Z6851,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,Z7128,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4470 u96 96),Z7814,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5289 u84 84),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2744 113),Z6228,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z249,Z3760,Z7255,Z249⟩,⟨Z1109,(R Z4672 u106 106),Z1109,Z1109⟩,⟨Z2155,(R Z5491 u106 106),Z2155,Z2155⟩,⟨(R u49 Z2932 49),Z6536,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3970,(R (R Z7496 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1452,(R Z4830 u91 91),Z1452,Z1452⟩,⟨(R Z2369 u38 38),Z5824,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3196,Z6735,Z3196,Z3196⟩⟩,⟨⟨Z692,(R (R Z4247 u84 84) u124 124),Z7696,Z692⟩,⟨(R Z1737 u38 38),(R Z5127 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),Z6011,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z7147,(R u65 Z62 65)⟩,⟨Z935,Z4510,Z7841,Z935⟩,⟨(R Z2027 u104 104),(R (R Z5312 u84 84) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2791 102),Z6334,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3823,(R (R Z7314 u24 24) u88 88),(R u102 Z291 102)⟩,⟨(R Z1150 u24 24),Z4706,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2230,(R Z5643 u91 91),Z2230,Z2230⟩,⟨Z2979,Z6580,Z2979,Z2979⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4020,(R (R Z7527 u24 24) u88 88),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1497,(R Z4876 u106 106),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5844 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3222,(R (R Z6793 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z721,Z4300,Z7739,Z721⟩,⟨(R u36 Z1821 36),(R Z5172 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2576 113),Z6071,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3394,(R (R Z6954 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z7168,(R u65 Z117 65)⟩,⟨Z1025,(R (R Z4546 u96 96) u124 124),Z1025,Z1025⟩,⟨Z2089,(R Z5372 u96 96),Z2089,Z2089⟩,⟨(R u63 Z2826 63),(R (R Z6370 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7365,(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R Z4755 u91 91),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u36 Z2259 36),Z5706,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3037 63),(R Z6636 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4132,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u76 Z602 76)⟩,⟨(R u90 Z1532 90),Z4897,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2501 u104 104),(R Z5864 u124 124),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3244 63),Z6830,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4341 u106 106),Z7757,(R u79 Z743 79)⟩,⟨(R u36 Z1837 36),(R Z5196 u84 84),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7050,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R (R Z7091 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),(R (R Z4444 u91 91) u106 106),Z7784,(R u79 Z786 79)⟩,⟨(R u102 Z1956 102),(R (R Z5256 u84 84) u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2700,Z6199,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z211 1),Z3724,(R (R Z7209 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1082,(R Z4652 u106 106),Z1082,Z1082⟩,⟨Z2143,(R Z5447 u106 106),Z2143,Z2143⟩,⟨Z2896,Z6411,Z2896,Z2896⟩⟩,⟨⟨Z406,Z3903,Z7440,Z406⟩,⟨(R u90 Z1332 90),Z4791,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2347,(R (R Z5748 u96 96) u124 124),Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6702,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4186,Z7585,(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),Z5082,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),Z5968,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R Z6865 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7132,(R u65 Z34 65)⟩,⟨Z877,(R Z4486 u106 106),(R Z7823 u104 104),Z877⟩,⟨Z1978,(R (R Z5297 u84 84) u106 106),Z1978,Z1978⟩,⟨Z2764,Z6272,Z2764,Z2764⟩⟩,⟨⟨Z261,Z3764,(R Z7276 u104 104),Z261⟩,⟨Z1120,Z4684,Z1120,Z1120⟩,⟨Z2203,(R Z5504 u124 124),Z2203,Z2203⟩,⟨(R u113 Z2947 113),Z6548,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z466,(R Z3982 u84 84),(R (R Z7512 u24 24) u88 88),Z466⟩,⟨Z1471,(R Z4838 u96 96),Z1471,Z1471⟩,⟨Z2378,(R Z5830 u124 124),Z2378,Z2378⟩,⟨Z3200,(R Z6741 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z696,(R Z4262 u91 91),Z7704,Z696⟩,⟨(R u36 Z1770 36),Z5137,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2548 49),Z6023,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z6906,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7152 u104 104),(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4526 u96 96) u106 106),Z7847,(R (R Z964 u84 84) u91 91)⟩,⟨(R u36 Z2036 36),(R Z5348 u91 91),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u102 Z2795 102),Z6342,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z300,Z3829,(R (R Z7318 u24 24) u88 88),Z300⟩,⟨(R Z1176 u88 88),(R Z4714 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2240,(R Z5660 u96 96),Z2240,Z2240⟩,⟨(R Z2989 u26 26),Z6591,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z530 15),Z4028,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u15 Z530 15)⟩,⟨Z1503,Z4882,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5848 u106 106) u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,(R (R Z6798 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z727 15),(R Z4308 u124 124),Z7744,(R u15 Z727 15)⟩,⟨(R u36 Z1825 36),(R (R Z5176 u106 106) u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2597 49),Z6083,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R Z6958 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R (R Z7174 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1037,(R Z4622 u106 106),Z1037,Z1037⟩,⟨Z2108,(R Z5400 u106 106),Z2108,Z2108⟩,⟨(R u127 Z2841 127),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z3864,Z7387,Z353⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4764,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2300,(R Z5728 u96 96),Z2300,Z2300⟩,⟨Z3092,(R Z6649 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4144,(R (R Z7553 u24 24) u88 88),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1536,Z4902,Z1536,Z1536⟩,⟨(R Z2505 u104 104),(R Z5869 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3250 127),Z6838,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4350,Z7763,(R u79 Z747 79)⟩,⟨(R u36 Z1844 36),(R Z5202 u84 84),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u36 Z2655 36),(R Z6144 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7097,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R Z4452 u91 91),Z7791,(R u79 Z793 79)⟩,⟨(R u102 Z1960 102),(R (R Z5262 u84 84) u96 96),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2713 49),Z6211,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R (R Z7213 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1086,(R Z4658 u106 106),Z1086,Z1086⟩,⟨Z2147,(R Z5460 u96 96),Z2147,Z2147⟩,⟨(R (R Z2909 u88 88) u104 104),Z6431,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3930 u96 96),Z7451,(R u1 Z420 1)⟩,⟨Z1355,(R Z4797 u124 124),Z1355,Z1355⟩,⟨Z2352,(R (R Z5752 u96 96) u124 124),Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6713,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4202 u84 84) u91 91),Z7624,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5086 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z5991,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),Z6871,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7137,(R u1 Z38 1)⟩,⟨(R Z889 u26 26),Z4494,(R Z7827 u104 104),(R Z889 u26 26)⟩,⟨Z1999,(R Z5303 u84 84),Z1999,Z1999⟩,⟨Z2775,(R (R Z6294 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z273 u38 38),Z3773,Z7296,(R Z273 u38 38)⟩,⟨(R Z1124 u88 88),Z4694,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2211,(R (R Z5600 u91 91) u96 96),Z2211,Z2211⟩,⟨(R u113 Z2956 113),Z6559,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z3998 u91 91),(R (R Z7517 u24 24) u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨Z1482,(R Z4851 u96 96),Z1482,Z1482⟩,⟨(R u102 Z2388 102),Z5834,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3208,Z6747,Z3208,Z3208⟩⟩,⟨⟨Z706,(R Z4272 u96 96),Z7726,Z706⟩,⟨Z1809,(R (R Z5146 u96 96) u124 124),Z1809,Z1809⟩,⟨(R u113 Z2568 113),Z6042,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R (R Z6932 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R Z7157 u104 104),(R u65 Z70 65)⟩,⟨Z973,(R Z4534 u96 96),Z973,Z973⟩,⟨Z2040,(R Z5356 u106 106),Z2040,Z2040⟩,⟨Z2806,(R (R Z6358 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3842,Z7345,(R u15 Z309 15)⟩,⟨Z1181,(R Z4722 u124 124),Z1181,Z1181⟩,⟨(R u36 Z2244 36),(R Z5689 u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u90 Z3009 90),(R Z6604 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4036,(R (R Z7536 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1510,(R Z4886 u106 106),Z1510,Z1510⟩,⟨Z2475,Z5853,Z2475,Z2475⟩,⟨(R u63 Z3233 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4312,(R Z7749 u104 104),(R u15 Z731 15)⟩,⟨(R u36 Z1829 36),Z5183,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2610 49),Z6091,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z6999,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z7186,Z141⟩,⟨Z1048,Z4630,Z1048,Z1048⟩,⟨Z2125,Z5405,Z2125,Z2125⟩,⟨(R u127 Z2850 127),(R (R Z6383 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3874,(R (R Z7400 u24 24) u88 88),(R Z376 u24 24)⟩,⟨(R u90 Z1320 90),(R (R Z4771 u84 84) u91 91),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2312,(R (R Z5733 u96 96) u106 106),Z2312,Z2312⟩,⟨(R Z3096 u28 28),Z6659,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4160,(R (R Z7557 u24 24) u88 88),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1546,(R (R Z5062 u84 84) u96 96),Z1546,Z1546⟩,⟨(R u49 Z2514 49),Z5883,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z6842,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4358,Z7767,(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R (R Z5206 u84 84) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u36 Z2661 36),Z6152,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3498,Z7074,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7101,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4460 u91 91),(R Z7799 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1970 102),(R (R (R Z5266 u84 84) u96 96) u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2733 113),Z6219,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3747,Z7244,(R u65 Z237 65)⟩,⟨Z1096,(R Z4662 u106 106),Z1096,Z1096⟩,⟨Z2151,Z5484,Z2151,Z2151⟩,⟨(R u49 Z2920 49),Z6515,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3951,(R (R Z7490 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R Z1363 u28 28),(R Z4806 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2360,(R Z5820 u106 106),Z2360,Z2360⟩,⟨Z3177,Z6722,Z3177,Z3177⟩⟩,⟨⟨Z688,(R Z4234 u84 84),(R Z7690 u104 104),Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5116 u91 91) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6000,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),Z6882,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z7143,(R u1 Z42 1)⟩,⟨Z924,Z4502,Z7834,Z924⟩,⟨Z2016,(R (R Z5308 u84 84) u124 124),Z2016,Z2016⟩,⟨(R Z2779 u38 38),Z6318,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3813,(R (R Z7309 u24 24) u88 88),(R u102 Z286 102)⟩,⟨(R Z1128 u88 88),Z4699,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2219,(R Z5628 u91 91),Z2219,Z2219⟩,⟨Z2966,Z6571,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z486 76),(R Z4006 u96 96),(R (R Z7522 u24 24) u88 88),(R u76 Z486 76)⟩,⟨Z1492,(R Z4855 u96 96),Z1492,Z1492⟩,⟨(R Z2397 u106 106),(R Z5839 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3216,(R (R Z6765 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z717,Z4290,Z7735,Z717⟩,⟨(R Z1815 u100 100),Z5167,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2572 113),Z6063,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R (R Z6946 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z7164,(R u1 Z92 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4539 u96 96),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2050,(R (R Z5366 u96 96) u106 106),Z2050,Z2050⟩,⟨(R u63 Z2820 63),(R (R Z6363 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3849,Z7356,(R u79 Z334 79)⟩,⟨(R Z1256 u26 26),(R Z4730 u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2250 36),Z5698,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3024 63),Z6615,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4048,(R (R Z7540 u24 24) u88 88),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1520,Z4890,Z1520,Z1520⟩,⟨Z2479,Z5857,Z2479,Z2479⟩,⟨(R u63 Z3238 63),(R Z6811 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4326 u96 96),(R Z7753 u104 104),(R u15 Z737 15)⟩,⟨(R u36 Z1833 36),(R Z5190 u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2624 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R (R Z7039 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3703,(R Z7195 u104 104),(R u36 Z160 36)⟩,⟨Z1064,Z4638,Z1064,Z1064⟩,⟨(R Z2134 u106 106),(R Z5413 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2871,(R (R Z6390 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z380,Z3879,(R (R Z7405 u24 24) u88 88),Z380⟩,⟨(R u90 Z1324 90),(R Z4778 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2321,(R (R Z5737 u96 96) u106 106),Z2321,Z2321⟩,⟨(R u63 Z3128 63),Z6675,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4168,(R (R Z7561 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5070 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z5935,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z6846,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4368,Z7775,(R u79 Z757 79)⟩,⟨Z1897,(R (R (R Z5236 u84 84) u91 91) u96 96),Z1897,Z1897⟩,⟨(R u36 Z2667 36),Z6168,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3510,(R (R Z7082 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R Z4438 u91 91),(R Z7780 u104 104),(R u15 Z767 15)⟩,⟨Z1911,(R (R Z5247 u84 84) u96 96),Z1911,Z1911⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6191,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z194,Z3719,(R (R Z7206 u24 24) u88 88),Z194⟩,⟨Z1075,Z4648,Z1075,Z1075⟩,⟨Z2140,(R (R Z5432 u91 91) u96 96),Z2140,Z2140⟩,⟨(R Z2884 u24 24),(R (R Z6398 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3884,(R (R Z7410 u24 24) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z4783 u84 84),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2343,(R Z5743 u96 96),Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z6688,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4178,(R (R Z7566 u24 24) u88 88),(R u79 Z646 79)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5077 u96 96),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2529 113),Z5960,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z6853,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,Z7129,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4472 u96 96),(R Z7819 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1975 102),(R (R Z5294 u84 84) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2745 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z250,Z3761,Z7256,Z250⟩,⟨Z1110,Z4676,Z1110,Z1110⟩,⟨Z2156,(R (R Z5492 u106 106) u124 124),Z2156,Z2156⟩,⟨(R u113 Z2940 113),Z6539,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3971,(R (R Z7497 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1464,(R Z4834 u91 91),Z1464,Z1464⟩,⟨(R Z2370 u38 38),(R Z5826 u124 124),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3197,Z6738,Z3197,Z3197⟩⟩,⟨⟨Z693,(R (R Z4248 u84 84) u124 124),(R Z7698 u104 104),Z693⟩,⟨(R u102 Z1757 102),Z5134,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2545 49),Z6012,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R Z6894 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7148,(R u65 Z63 65)⟩,⟨Z937,Z4512,Z7843,Z937⟩,⟨(R Z2028 u104 104),(R Z5320 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2792,Z6335,Z2792,Z2792⟩⟩,⟨⟨(R u102 Z292 102),Z3826,(R (R Z7315 u24 24) u88 88),(R u102 Z292 102)⟩,⟨(R Z1153 u24 24),Z4708,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,(R (R Z5648 u91 91) u124 124),Z2236,Z2236⟩,⟨Z2986,Z6583,Z2986,Z2986⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4022 u106 106),(R (R Z7528 u24 24) u88 88),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1499,Z4879,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5845 u106 106) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,(R (R Z6795 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z722,Z4302,Z7740,Z722⟩,⟨(R u36 Z1822 36),(R Z5173 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2577 113),(R Z6076 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3395,(R (R Z6955 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,Z7169,(R u65 Z118 65)⟩,⟨Z1027,(R (R Z4548 u96 96) u124 124),Z1027,Z1027⟩,⟨Z2095,Z5393,Z2095,Z2095⟩,⟨(R u127 Z2834 127),(R (R Z6372 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z7371,(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),Z4756,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u76 Z2275 76),(R Z5707 u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3056 127),(R Z6637 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4138 u91 91),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u90 Z1533 90),Z4898,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2502 u104 104),Z5865,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3247 63),(R Z6832 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4342 u106 106),Z7758,(R u79 Z744 79)⟩,⟨(R u36 Z1838 36),(R (R Z5197 u84 84) u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2636 113),Z6136,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R (R Z7054 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R (R Z7092 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),(R Z4446 u91 91),Z7786,(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),(R Z5257 u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2706 49),Z6200,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R (R Z7210 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1083,(R Z4654 u106 106),Z1083,Z1083⟩,⟨Z2144,Z5450,Z2144,Z2144⟩,⟨(R Z2906 u104 104),Z6412,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3907 u84 84),Z7442,(R u1 Z408 1)⟩,⟨(R u90 Z1333 90),(R Z4792 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2348,(R Z5749 u96 96),Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z6703,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4188,(R Z7590 u104 104),(R u79 Z657 79)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5083,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2533 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R Z6866 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7134,Z35⟩,⟨(R Z886 u26 26),(R Z4488 u106 106),(R Z7824 u104 104),(R Z886 u26 26)⟩,⟨Z1980,(R Z5299 u84 84),Z1980,Z1980⟩,⟨Z2768,Z6276,Z2768,Z2768⟩⟩,⟨⟨(R Z270 u38 38),Z3765,Z7284,(R Z270 u38 38)⟩,⟨Z1121,(R Z4688 u124 124),Z1121,Z1121⟩,⟨Z2205,(R (R Z5587 u91 91) u96 96),Z2205,Z2205⟩,⟨(R u113 Z2952 113),Z6551,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z477,Z3986,(R (R Z7513 u24 24) u88 88),Z477⟩,⟨Z1473,Z4845,Z1473,Z1473⟩,⟨(R u102 Z2382 102),Z5831,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,Z6742,Z3201,Z3201⟩⟩,⟨⟨Z697,(R Z4264 u91 91),Z7710,Z697⟩,⟨(R u36 Z1772 36),(R (R Z5141 u96 96) u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2549 49),Z6024,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z6907,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z7154 u104 104),(R u65 Z67 65)⟩,⟨(R (R Z965 u84 84) u91 91),(R (R Z4528 u96 96) u106 106),Z7850,(R (R Z965 u84 84) u91 91)⟩,⟨(R u36 Z2037 36),(R Z5349 u91 91),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u102 Z2796 102),Z6344,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3830,(R (R Z7319 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R Z4716 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,(R (R Z5661 u96 96) u124 124),Z2241,Z2241⟩,⟨(R Z2990 u26 26),Z6595,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4030,(R (R Z7533 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1504,(R Z4883 u106 106),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5849 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z728 15),Z4309,Z7745,(R u15 Z728 15)⟩,⟨(R u36 Z1826 36),(R Z5177 u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2598 49),Z6086,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z6985 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,Z7177,(R u65 Z129 65)⟩,⟨Z1038,(R Z4624 u106 106),Z1038,Z1038⟩,⟨Z2109,(R (R Z5401 u106 106) u124 124),Z2109,Z2109⟩,⟨(R u127 Z2846 127),(R (R Z6378 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,Z3866,Z7389,Z366⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4765,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2301,(R Z5729 u96 96),Z2301,Z2301⟩,⟨(R Z3093 u28 28),(R Z6652 u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4146 u96 96),(R (R Z7554 u24 24) u88 88),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u90 Z1543 90),(R Z4903 u124 124),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2510 49),Z5870,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z6839,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4352,Z7764,(R u79 Z748 79)⟩,⟨Z1871,(R Z5203 u84 84),Z1871,Z1871⟩,⟨Z2656,Z6147,Z2656,Z2656⟩,⟨Z3493,Z7067,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z7098,(R u65 Z22 65)⟩,⟨Z811,(R Z4454 u91 91),Z7793,Z811⟩,⟨(R u102 Z1967 102),(R (R Z5263 u84 84) u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2719 49),Z6212,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R (R Z7214 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1093,(R Z4659 u106 106),Z1093,Z1093⟩,⟨Z2148,(R (R Z5462 u96 96) u124 124),Z2148,Z2148⟩,⟨(R (R Z2910 u88 88) u104 104),Z6439,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3931 u96 96),(R Z7472 u104 104),(R u1 Z424 1)⟩,⟨Z1356,Z4798,Z1356,Z1356⟩,⟨Z2354,(R Z5817 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z6714,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,(R Z4206 u84 84),Z7629,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5087,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z5995,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),Z6873,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R Z7138 u104 104),(R u1 Z39 1)⟩,⟨(R Z913 u84 84),Z4496,(R Z7830 u104 104),(R Z913 u84 84)⟩,⟨Z2001,(R Z5304 u84 84),Z2001,Z2001⟩,⟨(R Z2776 u38 38),(R (R Z6296 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z275,Z3774,Z7299,Z275⟩,⟨(R Z1125 u88 88),Z4696,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2212,(R (R Z5604 u91 91) u96 96),Z2212,Z2212⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4000 u91 91),(R (R Z7518 u24 24) u88 88),(R (R Z483 u12 12) u26 26)⟩,⟨Z1483,(R (R Z4852 u96 96) u106 106),Z1483,Z1483⟩,⟨(R u102 Z2389 102),Z5836,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3209,(R (R Z6750 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z708,Z4282,Z7729,Z708⟩,⟨(R Z1812 u100 100),(R Z5147 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2569 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z6935,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7158,(R u65 Z71 65)⟩,⟨Z974,(R Z4536 u96 96),Z974,Z974⟩,⟨(R u36 Z2047 36),Z5360,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2811 63),(R (R Z6359 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3845,Z7349,(R u15 Z320 15)⟩,⟨Z1235,(R Z4724 u124 124),Z1235,Z1235⟩,⟨Z2245,(R Z5690 u106 106),Z2245,Z2245⟩,⟨(R (R Z3012 u106 106) u124 124),Z6607,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4038,(R (R Z7537 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1514,(R (R Z4887 u106 106) u124 124),Z1514,Z1514⟩,⟨Z2476,Z5854,Z2476,Z2476⟩,⟨(R u63 Z3234 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4318 u91 91),(R Z7750 u104 104),(R u15 Z732 15)⟩,⟨(R u36 Z1830 36),Z5186,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2621 113),Z6094,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R Z7019 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3692,(R (R Z7188 u24 24) u88 88),(R u36 Z148 36)⟩,⟨Z1051,Z4632,Z1051,Z1051⟩,⟨(R Z2130 u106 106),(R Z5406 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2852 127),(R (R Z6384 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3875,(R (R Z7401 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R u90 Z1321 90),(R (R Z4773 u84 84) u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2316,(R (R Z5734 u96 96) u106 106),Z2316,Z2316⟩,⟨(R Z3097 u28 28),Z6663,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4162 u106 106),(R (R Z7558 u24 24) u88 88),(R u76 Z613 76)⟩,⟨(R Z1550 u96 96),(R (R Z5066 u84 84) u106 106),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2516 49),Z5915,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3255 127),Z6843,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4362 u124 124),Z7768,(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),(R Z5207 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2664 36),Z6155,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3501,(R Z7075 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z7102,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4464 u91 91) u124 124),(R Z7800 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5267 u84 84) u96 96),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2738 113),Z6220,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3756,(R Z7250 u104 104),(R u65 Z238 65)⟩,⟨(R Z1100 u24 24),(R Z4663 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2152,(R Z5488 u106 106),Z2152,Z2152⟩,⟨(R u49 Z2921 49),Z6519,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3954,(R (R Z7491 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R Z1364 u28 28),(R Z4811 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2361,(R (R Z5821 u106 106) u124 124),Z2361,Z2361⟩,⟨Z3185,(R Z6724 u104 104),Z3185,Z3185⟩⟩,⟨⟨Z689,(R Z4238 u84 84),Z7693,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5119 u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z6004 u104 104),Z2541,Z2541⟩,⟨(R u127 Z3298 127),Z6884,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,Z7144,(R u1 Z43 1)⟩,⟨Z925,Z4504,Z7836,Z925⟩,⟨Z2022,(R Z5309 u84 84),Z2022,Z2022⟩,⟨Z2781,(R Z6322 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z287,Z3814,(R (R Z7310 u24 24) u88 88),Z287⟩,⟨Z1129,Z4700,Z1129,Z1129⟩,⟨Z2223,(R (R Z5634 u91 91) u106 106),Z2223,Z2223⟩,⟨Z2971,Z6572,Z2971,Z2971⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4007 u96 96),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1494,(R Z4856 u96 96),Z1494,Z1494⟩,⟨Z2401,(R Z5840 u106 106),Z2401,Z2401⟩,⟨Z3218,Z6769,Z3218,Z3218⟩⟩,⟨⟨Z718,Z4294,Z7736,Z718⟩,⟨Z1817,Z5168,Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z6064,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R (R Z6948 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,Z7165,(R u1 Z104 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4540 u96 96),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2054 u38 38),(R Z5369 u96 96),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2821 63),(R (R Z6364 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,Z7359,(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),(R Z4732 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2253 36),Z5699,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3025 63),Z6619,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4122 u84 84),(R (R Z7543 u24 24) u88 88),(R u92 (R u76 Z599 76) 92)⟩,⟨(R Z1522 u26 26),Z4893,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2492,(R Z5858 u124 124),Z2492,Z2492⟩,⟨(R u63 Z3239 63),Z6815,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4328 u96 96),Z7754,(R u15 Z739 15)⟩,⟨(R u36 Z1834 36),Z5191,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2632 113),Z6127,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7043,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3704,Z7198,(R Z162 u12 12)⟩,⟨Z1070,Z4640,Z1070,Z1070⟩,⟨Z2135,Z5414,Z2135,Z2135⟩,⟨Z2880,(R (R Z6392 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z390,Z3880,(R (R Z7406 u24 24) u88 88),Z390⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z4779 u84 84),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2326,(R Z5738 u96 96),Z2326,Z2326⟩,⟨(R u63 Z3136 63),Z6679,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4170,(R (R Z7562 u24 24) u88 88),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5071 u84 84) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z5939,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),Z6847,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4422 u91 91),(R Z7776 u104 104),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),(R (R Z5241 u84 84) u91 91),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2669,Z6172,Z2669,Z2669⟩,⟨Z3512,(R (R Z7084 u24 24) u88 88),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3522,(R (R Z7089 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R Z4440 u91 91),(R Z7781 u104 104),(R u15 Z768 15)⟩,⟨Z1923,(R Z5254 u84 84),Z1923,Z1923⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6195,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3721,(R (R Z7207 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1076,(R Z4649 u106 106),Z1076,Z1076⟩,⟨Z2141,(R (R Z5436 u91 91) u106 106),Z2141,Z2141⟩,⟨(R Z2885 u24 24),(R (R Z6399 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3885,Z7434,(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4786 u91 91),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2344,(R Z5744 u96 96),Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z6691,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4180,Z7582,(R u79 Z647 79)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5080,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2530 113),Z5963,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z6855,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R Z7130 u104 104),(R u65 Z31 65)⟩,⟨Z864,Z4482,(R Z7820 u104 104),Z864⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5295 u84 84) u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2753,Z6244,Z2753,Z2753⟩⟩,⟨⟨Z258,Z3762,(R Z7273 u104 104),Z258⟩,⟨Z1111,Z4680,Z1111,Z1111⟩,⟨Z2158,(R Z5493 u106 106),Z2158,Z2158⟩,⟨(R u113 Z2943 113),(R Z6544 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z3978,(R (R Z7498 u24 24) u88 88),Z455⟩,⟨Z1465,(R (R Z4836 u91 91) u124 124),Z1465,Z1465⟩,⟨(R u102 Z2376 102),Z5827,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3198,Z6739,Z3198,Z3198⟩⟩,⟨⟨Z694,(R Z4250 u84 84),Z7701,Z694⟩,⟨(R (R Z1762 u100 100) u106 106),Z5135,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2546 49),Z6015,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z6902,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,Z7149,(R u65 Z64 65)⟩,⟨Z940,(R Z4522 u96 96),Z7845,Z940⟩,⟨Z2029,(R (R Z5341 u91 91) u96 96),Z2029,Z2029⟩,⟨(R u102 Z2793 102),Z6338,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3827,(R (R Z7316 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R Z1154 u24 24),Z4710,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,(R Z5649 u91 91),Z2237,Z2237⟩,⟨(R Z2987 u26 26),Z6584,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z512,(R Z4024 u106 106),(R (R Z7529 u24 24) u88 88),Z512⟩,⟨Z1500,Z4880,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,(R (R Z6796 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨Z723,Z4304,(R Z7741 u104 104),Z723⟩,⟨(R u36 Z1823 36),(R Z5174 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2593,Z6078,Z2593,Z2593⟩,⟨Z3397,(R (R Z6956 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,Z7170,(R u65 Z126 65)⟩,⟨Z1031,(R Z4550 u96 96),Z1031,Z1031⟩,⟨Z2104,Z5394,Z2104,Z2104⟩,⟨(R u127 Z2837 127),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,Z7375,(R u79 Z346 79)⟩,⟨(R Z1287 u91 91),(R Z4757 u96 96),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z5725 u96 96) u106 106),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u127 Z3061 127),(R Z6642 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4140 u91 91),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1534,(R Z4899 u124 124),Z1534,Z1534⟩,⟨Z2503,(R Z5866 u124 124),Z2503,Z2503⟩,⟨(R u127 Z3248 127),Z6835,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4344 u106 106),Z7759,(R u79 Z745 79)⟩,⟨(R u36 Z1839 36),(R Z5200 u84 84),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2647,Z6139,Z2647,Z2647⟩,⟨Z3488,Z7055,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R (R Z7093 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4448 u91 91),Z7788,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1958 102),(R (R Z5260 u84 84) u96 96),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2707 49),Z6203,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R (R Z7211 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1084,(R Z4656 u106 106),Z1084,Z1084⟩,⟨Z2145,(R Z5452 u124 124),Z2145,Z2145⟩,⟨(R Z2907 u88 88),Z6416,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3915,(R Z7446 u104 104),(R u1 Z414 1)⟩,⟨(R u90 Z1334 90),Z4795,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2349,(R (R Z5750 u96 96) u124 124),Z2349,Z2349⟩,⟨(R u127 Z3162 127),Z6705,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4190 u84 84),Z7594,(R u79 Z658 79)⟩,⟨Z1659,Z5084,Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z6867 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,Z7135,(R u1 Z36 1)⟩,⟨Z887,Z4490,(R Z7825 u104 104),Z887⟩,⟨Z1989,(R Z5300 u84 84),Z1989,Z1989⟩,⟨Z2771,Z6283,Z2771,Z2771⟩⟩,⟨⟨(R Z271 u38 38),Z3769,Z7288,(R Z271 u38 38)⟩,⟨Z1122,Z4690,Z1122,Z1122⟩,⟨Z2209,(R (R Z5591 u91 91) u106 106),Z2209,Z2209⟩,⟨(R u113 Z2953 113),Z6552,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3990,(R (R (R Z7515 u24 24) u88 88) u104 104),(R (R Z480 u12 12) u26 26)⟩,⟨Z1478,(R Z4847 u124 124),Z1478,Z1478⟩,⟨(R u102 Z2383 102),Z5832,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3202,Z6745,Z3202,Z3202⟩⟩,⟨⟨Z702,Z4266,(R Z7715 u104 104),Z702⟩,⟨Z1791,(R Z5144 u96 96),Z1791,Z1791⟩,⟨(R u49 Z2550 49),Z6030,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,(R Z6910 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7155 u104 104),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4530 u96 96),Z7852,(R Z966 u84 84)⟩,⟨Z2038,(R (R Z5350 u91 91) u124 124),Z2038,Z2038⟩,⟨(R u102 Z2799 102),(R (R Z6350 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3831,Z7324,(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),Z4718,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2242,(R Z5662 u96 96),Z2242,Z2242⟩,⟨(R Z2991 u26 26),Z6596,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4032,(R (R Z7534 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1508,(R Z4884 u106 106),Z1508,Z1508⟩,⟨Z2454,(R (R Z5850 u106 106) u124 124),Z2454,Z2454⟩,⟨Z3229,(R (R Z6801 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z729 15),Z4310,Z7747,(R u15 Z729 15)⟩,⟨(R u36 Z1827 36),Z5178,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2608 49),Z6087,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3418,(R Z6994 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7180,(R u65 Z130 65)⟩,⟨Z1045,Z4626,Z1045,Z1045⟩,⟨Z2121,(R Z5402 u106 106),Z2121,Z2121⟩,⟨(R u127 Z2847 127),(R (R Z6380 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3868,Z7393,(R Z374 u24 24)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4767,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2303,(R (R Z5730 u96 96) u124 124),Z2303,Z2303⟩,⟨(R Z3094 u28 28),Z6655,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4148 u96 96),(R (R Z7555 u24 24) u88 88),(R u76 Z609 76)⟩,⟨(R u90 Z1544 90),(R Z5057 u84 84),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2511 49),(R Z5871 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z6840,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4354,Z7765,(R u79 Z749 79)⟩,⟨Z1885,(R Z5204 u84 84),Z1885,Z1885⟩,⟨(R u36 Z2657 36),Z6148,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3495,(R (R Z7068 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z7099,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4456 u91 91),Z7795,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1968 102),(R (R Z5264 u84 84) u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2727 113),Z6215,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3745,Z7238,(R u65 Z232 65)⟩,⟨Z1094,(R Z4660 u106 106),Z1094,Z1094⟩,⟨Z2149,(R Z5463 u96 96),Z2149,Z2149⟩,⟨(R (R Z2911 u88 88) u104 104),Z6495,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3946 u106 106),Z7484,(R u1 Z426 1)⟩,⟨Z1357,(R Z4800 u91 91),Z1357,Z1357⟩,⟨Z2355,(R Z5818 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,(R (R Z4210 u84 84) u96 96),Z7630,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5091 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z5996,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),Z6875,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,Z7139,(R u1 Z40 1)⟩,⟨Z917,Z4498,(R Z7831 u104 104),Z917⟩,⟨Z2002,(R (R Z5305 u84 84) u124 124),Z2002,Z2002⟩,⟨(R Z2777 u38 38),Z6311,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3794,Z7305,(R u102 Z277 102)⟩,⟨(R Z1126 u88 88),Z4697,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2214,(R (R (R Z5606 u91 91) u96 96) u124 124),Z2214,Z2214⟩,⟨Z2961,Z6566,Z2961,Z2961⟩⟩,⟨⟨(R Z484 u26 26),Z4002,(R (R Z7519 u24 24) u88 88),(R Z484 u26 26)⟩,⟨Z1490,(R Z4853 u96 96),Z1490,Z1490⟩,⟨Z2390,(R Z5837 u124 124),Z2390,Z2390⟩,⟨Z3214,Z6754,Z3214,Z3214⟩⟩,⟨⟨Z711,(R Z4286 u106 106),Z7733,Z711⟩,⟨(R Z1813 u100 100),(R Z5165 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2570 113),Z6050,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z6936,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,Z7160,(R u1 Z90 1)⟩,⟨Z980,(R Z4537 u96 96),Z980,Z980⟩,⟨(R u36 Z2048 36),(R Z5361 u124 124),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2814 63),(R (R Z6360 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,Z7351,(R u79 Z328 79)⟩,⟨Z1247,Z4726,Z1247,Z1247⟩,⟨(R u36 Z2247 36),Z5693,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3018,Z6611,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),(R Z4044 u124 124),(R (R Z7538 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1515,(R Z4888 u106 106),Z1515,Z1515⟩,⟨Z2477,(R Z5855 u124 124),Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4320 u91 91),(R Z7751 u104 104),(R u15 Z734 15)⟩,⟨(R u36 Z1831 36),Z5187,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2622 113),Z6103,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R Z7020 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z153,Z3697,Z7191,Z153⟩,⟨Z1052,Z4634,Z1052,Z1052⟩,⟨(R Z2131 u106 106),Z5409,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2855,(R (R Z6386 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z378 u24 24),Z3876,(R (R Z7402 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R u90 Z1322 90),(R Z4776 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2318,(R (R Z5735 u96 96) u106 106),Z2318,Z2318⟩,⟨Z3124,Z6667,Z3124,Z3124⟩⟩,⟨⟨Z618,(R Z4164 u106 106),(R (R Z7559 u24 24) u88 88),Z618⟩,⟨Z1553,(R Z5068 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z5922,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z6844,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4364 u124 124),(R Z7769 u104 104),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),(R (R Z5211 u84 84) u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2665,Z6159,Z2665,Z2665⟩,⟨Z3506,Z7078,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,Z7103,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4466 u91 91),(R Z7802 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5285 u84 84) u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2739 113),Z6223,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,Z7251,(R u65 Z239 65)⟩,⟨(R Z1102 u24 24),(R Z4664 u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2153,(R Z5489 u106 106),Z2153,Z2153⟩,⟨(R u49 Z2927 49),Z6523,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3955,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z447 65)⟩,⟨(R Z1366 u28 28),(R Z4826 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2364,(R Z5822 u106 106),Z2364,Z2364⟩,⟨Z3194,Z6731,Z3194,Z3194⟩⟩,⟨⟨Z690,(R Z4242 u84 84),Z7694,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5120 u91 91) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z6007,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z6887 u24 24) u88 88),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R Z7145 u104 104),(R u1 Z44 1)⟩,⟨Z926,(R Z4506 u124 124),Z7838,Z926⟩,⟨(R Z2024 u104 104),(R (R Z5310 u84 84) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2782 102),Z6326,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3816,(R (R Z7312 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1141,(R Z4702 u124 124),Z1141,Z1141⟩,⟨Z2224,(R (R Z5635 u91 91) u106 106),Z2224,Z2224⟩,⟨Z2976,(R Z6576 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u90 Z491 90),(R Z4008 u96 96),(R (R Z7525 u24 24) u88 88),(R u90 Z491 90)⟩,⟨Z1495,(R (R Z4857 u96 96) u124 124),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5841 u106 106) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3220,Z6774,Z3220,Z3220⟩⟩,⟨⟨Z719,Z4296,Z7737,Z719⟩,⟨(R u36 Z1819 36),(R Z5170 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2574 113),Z6067,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3392,(R (R Z6949 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,Z7166,(R u65 Z115 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4542 u96 96),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2083,(R Z5370 u96 96),Z2083,Z2083⟩,⟨(R u63 Z2823 63),(R (R Z6366 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,Z7360,(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),(R Z4751 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2254,(R Z5703 u124 124),Z2254,Z2254⟩,⟨(R u63 Z3031 63),Z6622,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4126,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u76 Z600 76)⟩,⟨(R Z1525 u26 26),Z4894,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2493,Z5859,Z2493,Z2493⟩,⟨(R u63 Z3241 63),Z6816,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4338,Z7755,(R u15 Z741 15)⟩,⟨(R u36 Z1835 36),(R Z5192 u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2633 113),Z6131,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R Z7046 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3706,(R (R Z7202 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1071,(R Z4642 u124 124),Z1071,Z1071⟩,⟨Z2137,(R Z5415 u124 124),Z2137,Z2137⟩,⟨(R Z2881 u24 24),(R (R Z6394 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z400 u88 88),Z3881,(R (R Z7407 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z4780 u84 84),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2328,(R Z5739 u96 96),Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z6680,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4172,(R (R Z7563 u24 24) u88 88),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5072 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z5947,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z6849 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4424 u91 91),(R Z7777 u104 104),(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),(R (R Z5243 u84 84) u91 91),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6175,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3514,(R (R Z7085 u24 24) u88 88),Z3514,Z3514⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34087 ok34087)
