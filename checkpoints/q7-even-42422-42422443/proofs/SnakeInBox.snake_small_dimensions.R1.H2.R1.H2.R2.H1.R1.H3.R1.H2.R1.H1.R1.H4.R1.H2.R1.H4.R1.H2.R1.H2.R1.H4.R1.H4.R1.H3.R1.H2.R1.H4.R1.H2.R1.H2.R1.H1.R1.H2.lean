import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s38975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599003) (lf 990907373118521426) (lf 57349)) (node (lf 778255) (lf 3187075) (lf 7231970451485188653106) (lf 778255)) (node (lf 1663171) (lf 900799095143497744) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517664) (lf 7600959377255090946100) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 13490004101) (lf 2023615) (lf 7969876220142187741192) (lf 13490004101)) (node (lf 90068884532266470469812234) (lf 1008913529384468508) (lf 8560262138778398425162) (lf 90068884532266470469812234)) (node (lf 12175328519692063694914) (lf 1116978477548273692) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 57731139051561) (lf 1117002666804314176) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1204243) (lf 3326247) (lf 118757188632596) (lf 1204243)) (node (lf 64325524332597) (lf 927837191689322542) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698602707) (lf 1008901980485435432) (lf 14698602707) (lf 14698602707)) (node (lf 16040943791) (lf 1826879) (lf 16040943791) (lf 16040943791))) (node (node (lf 12416458889) (lf 3539279) (lf 127555697705016) (lf 12416458889)) (node (lf 103916399648923) (lf 123158389325888) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043081) (lf 900818886352863276) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549861) (lf 14966882372) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335431) (lf 114852675792889672658419804) (lf 76974940848136) (lf 1335431)) (node (lf 8191210140627507527822) (lf 734172510832263184) (lf 8560235107285029503032) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 8264979093723850162192) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892581) (lf 9150593965840568942644) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 17249050873) (lf 9003056017858387312648) (lf 7453250302387237781643)) (node (lf 1351139265865949196) (lf 102265520603176) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 15906463885) (lf 7379535384781250838556) (lf 15906463885) (lf 15906463885)) (node (lf 1080992019110461640) (lf 1135043453861691456) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7748434236364146507923) (lf 3457327) (lf 7969885233938512265236) (lf 7748434236364146507923)) (node (lf 846777897163571348) (lf 98966985769012) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16443400341) (lf 1080963973643681832) (lf 16443400341) (lf 16443400341)) (node (lf 16175194345) (lf 1044909887320743944) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537361555) (lf 3490139) (lf 127556503011396) (lf 10537361555)) (node (lf 35738222026797) (lf 1080973874818842696) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608357357895706) (lf 1135009369000722476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 15570821224) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 139104664527037) (lf 93467615510536) (lf 10000343173)) (node (lf 1368227) (lf 927831143100301328) (lf 8117459208518689669180) (lf 1368227)) (node (lf 57729259987013) (lf 9150548910053085855760) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 8265069186607118663734) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140973575) (lf 3350935) (lf 129751768203276) (lf 1140973575)) (node (lf 1966254) (lf 136352529055784) (lf 1966254) (lf 1966254)) (node (lf 13893198023) (lf 9150485866255372320796) (lf 13893198023) (lf 13893198023)) (node (lf 16040943787) (lf 9150593976835685220424) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286293) (lf 3506491) (lf 129753513033766) (lf 1286293)) (node (lf 100617327796375) (lf 963877534855512118) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854576788) (lf 138546787123240) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8255332435) (lf 1062926485121916940) (lf 8255332435) (lf 8255332435))) (node (node (lf 51131384569869) (lf 3309923) (lf 129756465823826) (lf 51131384569869)) (node (lf 68723570810925) (lf 1080983770423492698) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567320846489067610) (lf 1008923970718318636) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 113643749955258445145505848) (lf 1099000916034355242) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13355786375) (lf 1007679) (lf 8560090965708674318344) (lf 13355786375)) (node (lf 819750800901554310) (lf 783715955829489692) (lf 9003056046445689634876) (lf 819750800901554310)) (node (lf 13490512009) (lf 981870486713860124) (lf 13490512009) (lf 13490512009)) (node (lf 7047274535) (lf 9298059835337991585850) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3227925) (lf 7969876222341210996748) (lf 9346855575561)) (node (lf 133603213615283) (lf 119857706909740) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843401) (lf 9298167905236374257692) (lf 1843401) (lf 1843401)) (node (lf 16980484331) (lf 8855419057754612645974) (lf 16980484331) (lf 16980484331))) (node (node (lf 14429642899) (lf 3162439) (lf 107764085456946) (lf 14429642899)) (node (lf 66524816023605) (lf 981886984287633466) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 1135024762163740712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329300533) (lf 1044916484390510612) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 121508719730837) (lf 3482023) (lf 8117414160427787976742) (lf 121508719730837)) (node (lf 516143) (lf 702640711002193936) (lf 516143) (lf 516143)) (node (lf 139103322218653) (lf 6863008549512073887796) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956054201) (lf 909835982755938374) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 90119) (lf 16846250203) (lf 1099000918718709842) (lf 90119)) (node (lf 1319055) (lf 3416479) (lf 8560262125584258891826) (lf 1319055)) (node (lf 1459205866317692932) (lf 1134986279256424464) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15101305049) (lf 8855337974269622157364) (lf 15101305049) (lf 15101305049))) (node (node (lf 2885787659) (lf 9445859000902036996286) (lf 9002893888271801679880) (lf 2885787659)) (node (lf 129204361715851) (lf 1134996726765027356) (lf 8560280160873489334360) (lf 129204361715851)) (node (lf 14698537163) (lf 810733699129049116) (lf 14698537163) (lf 14698537163)) (node (lf 66527500509225) (lf 1008919572671742016) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5570256915) (lf 3457321) (lf 134150351650836) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 981880387217866798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 900818886352863272) (lf 14698569875) (lf 14698569875)) (node (lf 8855513644349823500462) (lf 12818907144) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 828750302433935496) (lf 3277139) (lf 108864268189756) (lf 828750302433935496)) (node (lf 138001394393243) (lf 136352529055808) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843417) (lf 1080962874132037676) (lf 1843417) (lf 1843417)) (node (lf 9298276040563618513076) (lf 13557555274) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1597579) (lf 114852565098911132447113276) (lf 7231754255613330292744) (lf 1597579)) (node (lf 4362346513) (lf 89619861700624) (lf 8707908139066776682552) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 981863889644290064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 837769590544482358) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 17249018081) (lf 91268860657676) (lf 24740957921293)) (node (lf 11142112669538808283150) (lf 109964249595944) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1941725) (lf 9297996768450533867548) (lf 1941725) (lf 1941725)) (node (lf 1925227) (lf 9150512912042392404040) (lf 1925227) (lf 1925227))) (node (node (lf 1243022086335799314) (lf 3309875) (lf 8707908119275567382548) (lf 1243022086335799314)) (node (lf 1098981675520925844) (lf 927848737702264884) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16443449541) (lf 900822184887795752) (lf 16443449541) (lf 16443449541)) (node (lf 17248952557) (lf 666609717040283660) (lf 17248952557) (lf 17248952557))) (node (node (lf 12550627475) (lf 3342685) (lf 115462009143366) (lf 12550627475)) (node (lf 33539064504349) (lf 981897981551394894) (lf 33539064504349) (lf 33539064504349)) (node (lf 120410684874907) (lf 123151745286188) (lf 120410684874907) (lf 120410684874907)) (node (lf 9150697582724241866934) (lf 15838576735) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13221666949) (lf 9445872513900345131196) (lf 107761266884616) (lf 13221666949)) (node (lf 30239724216359) (lf 981874338628845584) (lf 7748542341442337062972) (lf 30239724216359)) (node (lf 57729259986953) (lf 8855446040869469945872) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 9150593966940080570422) (lf 7315693637) (lf 7315693637))) (node (node (lf 5301985295) (lf 3326217) (lf 6789203536828359393292) (lf 5301985295)) (node (lf 1466419) (lf 98966985670700) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 8265069172313467502620) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 8043744299713359953998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 3408193) (lf 103365502009386) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1008913531129298998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587159) (lf 1008916274136809512) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846332147) (lf 14966489108) (lf 16846332147) (lf 16846332147))) (node (node (lf 85837127663780156267462668) (lf 3260777) (lf 129756868477016) (lf 85837127663780156267462668)) (node (lf 139100906021045) (lf 1080987066810892384) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890977949) (lf 1117012562409111596) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905775554745) (lf 1004411580903374904) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13355901063) (lf 115457138689183988937637950) (lf 7969822176946659196936) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 878301993364799516) (lf 8707755023276515573828) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 1134992876326158364) (lf 14564270277) (lf 14564270277)) (node (lf 15638257863) (lf 8265105217603160948794) (lf 15638257863) (lf 15638257863))) (node (node (lf 1224996691971784716) (lf 3375389) (lf 8117540246923703418892) (lf 1224996691971784716)) (node (lf 8929061901273753084066) (lf 131954482479148) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843345) (lf 98959536521256) (lf 1843345) (lf 1843345)) (node (lf 1135039063399416036) (lf 9150593984532266614870) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10134659209) (lf 3457353) (lf 118759201898546) (lf 10134659209)) (node (lf 16711622839) (lf 1116999922454822970) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 1080987063388209192) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101522781798452) (lf 14966636582) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 8117414157133615939732) (lf 3195253) (lf 7305757423382114566186) (lf 8117414157133615939732)) (node (lf 11806208975238779568160) (lf 9297861653864642740240) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980353181) (lf 9150404814656219037748) (lf 16980353181) (lf 16980353181)) (node (lf 9445854497302812229816) (lf 990900776048754758) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 1062968266563772504) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 3539325) (lf 9002857885863061717048) (lf 1269903)) (node (lf 1646789) (lf 9150395787665754980368) (lf 1646789) (lf 1646789)) (node (lf 843877) (lf 8265069185507607035956) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 8658067553) (lf 8707754990291166740488) (lf 9597722763)) (node (lf 1053937981793255562) (lf 4496654376) (lf 9003074085033454960744) (lf 1053937981793255562)) (node (lf 15772246155) (lf 8264952078723155656732) (lf 15772246155) (lf 15772246155)) (node (lf 108807751456828358694338600) (lf 1117010363385823296) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403094675) (lf 3244331) (lf 8117396136133673811988) (lf 10403094675)) (node (lf 134702591025331) (lf 1080959579020197934) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564352197) (lf 1080962874132037672) (lf 14564352197) (lf 14564352197)) (node (lf 1657386792662171752) (lf 882780300131205128) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 972878685320429704) (lf 3424599) (lf 120958896275516) (lf 972878685320429704)) (node (lf 138001260044443) (lf 927851487487967304) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101272265) (lf 900819985864507436) (lf 15101272265) (lf 15101272265)) (node (lf 8121147447) (lf 14093639762) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1089541) (lf 139105067245757) (lf 81372987424776) (lf 1089541)) (node (lf 10805813393) (lf 819744752043212816) (lf 7969876248729490063420) (lf 10805813393)) (node (lf 118211393151111) (lf 7896107262643771342864) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892515) (lf 1008906378532094006) (lf 1892515) (lf 1892515))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 103363488743436) (lf 9887652997285959254020)) (node (lf 11745452175) (lf 119857706909736) (lf 11745452175) (lf 11745452175)) (node (lf 15906611341) (lf 1008892084880932892) (lf 15906611341) (lf 15906611341)) (node (lf 7315742763) (lf 8855401035659521736776) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537312403) (lf 3359031) (lf 103365233573926) (lf 10537312403)) (node (lf 65424633258023) (lf 1080971125033140276) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832672917) (lf 1116994970222805032) (lf 14832672917) (lf 14832672917)) (node (lf 1974505) (lf 14966423564) (lf 1974505) (lf 1974505))) (node (node (lf 14698373275) (lf 3440993) (lf 129755660517446) (lf 14698373275)) (node (lf 68723570860061) (lf 1117005970372755534) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675162) (lf 963880277192015916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077753) (lf 16376389748) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617319431) (lf 9445872510601273245884) (lf 120955406614536) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 1080971122617221136) (lf 9002956967253887303740) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 85764860084252) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 981886979388473402) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892722831) (lf 3326221) (lf 7969822179145682452492) (lf 13892722831)) (node (lf 63225878470707) (lf 10939269164) (lf 63225878470707) (lf 63225878470707)) (node (lf 1974479) (lf 8265105201110486532124) (lf 1974479) (lf 1974479)) (node (lf 68726792429613) (lf 9298122896727891165262) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3691175955) (lf 3522881) (lf 115460130095146) (lf 3691175955)) (node (lf 1515577) (lf 1135014320695902262) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 963883575726948392) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 1004403881905946644) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506572230797) (lf 3260781) (lf 134155183489116) (lf 121506572230797)) (node (lf 138551150198964) (lf 1117024662070427760) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353243) (lf 1135030259721961516) (lf 16980353243) (lf 16980353243)) (node (lf 141303956283625) (lf 891820484734795844) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 40133315338247) (lf 2105567) (lf 7231970428395444469768) (lf 40133315338247)) (node (lf 57728185999369) (lf 107212853215260) (lf 8707908145663846449220) (lf 57728185999369)) (node (lf 15638143177) (lf 837755296490553372) (lf 15638143177) (lf 15638143177)) (node (lf 16577781959) (lf 9150593969139103825978) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187983) (lf 3522845) (lf 93468420816916) (lf 1187983)) (node (lf 1482805) (lf 810743601377476654) (lf 1482805) (lf 1482805)) (node (lf 16175079569) (lf 109955994976296) (lf 16175079569) (lf 16175079569)) (node (lf 7449960527) (lf 8855446081551400173658) (lf 7449960527) (lf 7449960527))) (node (node (lf 14563860617) (lf 3244363) (lf 134152364916786) (lf 14563860617)) (node (lf 33539064487979) (lf 109964249595968) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691900407449987498056) (lf 1135043453861691432) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980549875) (lf 14966734898) (lf 16980549875) (lf 16980549875))) (node (node (lf 270363) (lf 3252619) (lf 8707709972986590625834) (lf 270363)) (node (lf 11806492703664705568800) (lf 79169132494864) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778327) (lf 9150422829054728552500) (lf 778327) (lf 778327)) (node (lf 2056315) (lf 945866978798223434) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 68727329366109) (lf 1062970465587028060) (lf 1335429)) (node (lf 1564823) (lf 3441023) (lf 8707746009480191049784) (lf 1564823)) (node (lf 15369543813) (lf 8264961079325340647440) (lf 15369543813) (lf 15369543813)) (node (lf 942183) (lf 8855401024664405458996) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 8658034753) (lf 8117540244724680163336) (lf 11476787339)) (node (lf 59927477723179) (lf 98966985670696) (lf 59927477723179) (lf 59927477723179)) (node (lf 1941707) (lf 7379517370382741323804) (lf 1941707) (lf 1941707)) (node (lf 136904835899593) (lf 1080987063388209216) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161207443) (lf 3506477) (lf 7969840197942238478356) (lf 14161207443)) (node (lf 103916265447573) (lf 1135002774548742190) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482323) (lf 100059853537320) (lf 16443482323) (lf 16443482323)) (node (lf 132507192107241) (lf 909801897895477256) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6107144219) (lf 3211609) (lf 108864805060676) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 1008916278633300040) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 900822184887795756) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 14967046232) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409392645) (lf 141304224719037) (lf 7969660047360073564168) (lf 1409392645)) (node (lf 15100813457) (lf 79169334018064) (lf 9002893916859104002108) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 9298059812248247402512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 8043681236124437119030) (lf 1990851) (lf 1990851))) (node (node (lf 10537246853) (lf 3260675) (lf 115458116829196) (lf 10537246853)) (node (lf 16040452239) (lf 123158389325864) (lf 16040452239) (lf 16040452239)) (node (lf 43435743043599) (lf 7896107269240841109532) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 8855419050058031251528) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537312403) (lf 3359035) (lf 115459861659686) (lf 10537312403)) (node (lf 101717107957927) (lf 100066497396790) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679371776148) (lf 117653516058664) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7852679251) (lf 945832893937762316) (lf 7852679251) (lf 7852679251))) (node (node (lf 51129237069837) (lf 3539297) (lf 127556905664586) (lf 51129237069837)) (node (lf 35738221912093) (lf 1117010368419266646) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725987057755) (lf 1135017065582231596) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943320) (lf 972868785353195558) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 79187223900077411688054791) (lf 1056863) (lf 8560036922513145774088) (lf 79187223900077411688054791)) (node (lf 100617059360903) (lf 1135014318145765392) (lf 8560280145480326545468) (lf 100617059360903)) (node (lf 128106595147973) (lf 85766202261532) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 7600959380553625829434) (lf 1892455) (lf 1892455))) (node (node (lf 13892706439) (lf 3490065) (lf 7969840193544191967244) (lf 13892706439)) (node (lf 92487031319406406267060242) (lf 113260637044780) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 13893181585) (lf 8855419025868775440412) (lf 13893181585) (lf 13893181585)) (node (lf 13429788191944845590572) (lf 8855446074954330406990) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237127) (lf 3227973) (lf 129753781469226) (lf 1237127)) (node (lf 35737953558569) (lf 900827140340645946) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415303) (lf 1135020364117164072) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 909808494965243924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506840682637) (lf 3375473) (lf 6936804525309719674918) (lf 121506840682637)) (node (lf 138551150149788) (lf 702640709391581200) (lf 138551150149788) (lf 138551150149788)) (node (lf 16980386013) (lf 7379535394676855488558) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 1004421477313478724) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9740205152082650513412) (lf 2056415) (lf 8560136001704948105224) (lf 9740205152082650513412)) (node (lf 32438747504683) (lf 963877533110681628) (lf 8560262136579375169606) (lf 32438747504683)) (node (lf 8560262138234951729288) (lf 963856087935975452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 963880277192015936) (lf 1908841) (lf 1908841))) (node (node (lf 1187981) (lf 3490079) (lf 107762072190996) (lf 1187981)) (node (lf 33538661834773) (lf 95668450885678) (lf 33538661834773) (lf 33538661834773)) (node (lf 12470512453668972421186) (lf 123151745122344) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16175194343) (lf 9298276025712291807322) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942549) (lf 3359055) (lf 111063023042616) (lf 14563942549)) (node (lf 94905178124558541550665770) (lf 119859854393408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 1135002771930857516) (lf 14564384969) (lf 14564384969)) (node (lf 16980582645) (lf 12819333180) (lf 16980582645) (lf 16980582645))) (node (node (lf 221207) (lf 3449251) (lf 7231952437086679138354) (lf 221207)) (node (lf 614467) (lf 1134986279256391696) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 981883680853590068) (lf 1827031) (lf 1827031)) (node (lf 8255266875) (lf 1044946171204460618) (lf 8255266875) (lf 8255266875)))))) (node (node (node (node (node (lf 90117) (lf 16980598971) (lf 1062964968028889170) (lf 90117)) (node (lf 86441664369572614215221262) (lf 3219847) (lf 8117414167024857743410) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 981863889644126224) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537184) (lf 7896107282434980642868) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 13490069641) (lf 1958111) (lf 8117450172732132589576) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 1080953531236483100) (lf 8707908148962381332554) (lf 90068884532267569981440010)) (node (lf 12175256455500754599946) (lf 1134992876326191132) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642313) (lf 1135017065582231616) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3422724115) (lf 3375401) (lf 120956211920916) (lf 3422724115)) (node (lf 64325255864341) (lf 927848737299611694) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 819754091852234792) (lf 16309215443) (lf 16309215443)) (node (lf 16040911055) (lf 122610042732607) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942537) (lf 3162451) (lf 129754720993336) (lf 14563942537)) (node (lf 138001394393267) (lf 131952334995520) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384969) (lf 927840484519739436) (lf 14564384969) (lf 14564384969)) (node (lf 139104664461493) (lf 13289119814) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597575) (lf 114852675792889672658419772) (lf 6124949611188743929864) (lf 1597575)) (node (lf 2214830097) (lf 878287698908119056) (lf 8117540271112959230008) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 9297996761853464100880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925349) (lf 9298167918430513791028) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 17249050865) (lf 81373255860236) (lf 1155085)) (node (lf 1433647) (lf 10939269160) (lf 1433647) (lf 1433647)) (node (lf 1810629) (lf 8043618171436002656284) (lf 1810629) (lf 1810629)) (node (lf 1117020816129425608) (lf 7896134315027861192776) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1220629) (lf 3162419) (lf 8560181044298291658772) (lf 1220629)) (node (lf 1098981675520925874) (lf 107214463828020) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832836805) (lf 1116992771199516712) (lf 14832836805) (lf 14832836805)) (node (lf 1974511) (lf 1062924286098661384) (lf 1974511) (lf 1974511))) (node (node (lf 10537361547) (lf 3178845) (lf 129755526299716) (lf 10537361547)) (node (lf 35738222026781) (lf 1117002671837872200) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139091) (lf 109955995140140) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 15570108511) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 139104664395965) (lf 97865662087176) (lf 13221568645)) (node (lf 1400995) (lf 927848735286345744) (lf 8560181066288524214332) (lf 1400995)) (node (lf 40136939708425) (lf 8265123208911926280208) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 8265105215404137693238) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154255887) (lf 3490055) (lf 134149814779916) (lf 3154255887)) (node (lf 16107552912) (lf 138549404860456) (lf 16107552912) (lf 16107552912)) (node (lf 16040714443) (lf 9298059818845317169180) (lf 16040714443) (lf 16040714443)) (node (lf 16846250187) (lf 9298167929425630068808) (lf 16846250187) (lf 16846250187))) (node (node (lf 12147925125) (lf 3522875) (lf 134151559610406) (lf 12147925125)) (node (lf 135801968418983) (lf 981884785264377910) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 927851479636181032) (lf 1761367) (lf 1761367)) (node (lf 8255332403) (lf 1099000914021089292) (lf 8255332403) (lf 8255332403))) (node (node (lf 85835946946058649289785356) (lf 3342691) (lf 134154512400466) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 1117012562409111587) (lf 68723570810909) (lf 68723570810909)) (node (lf 1567305453124927516) (lf 1117010363385823276) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 113643749955257345633878072) (lf 860290894866645042) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11208351879) (lf 974959) (lf 6936804508817045258248) (lf 11208351879)) (node (lf 1035927981531652258) (lf 878297595318222876) (lf 7969885260326791331908) (lf 1035927981531652258)) (node (lf 128107668906183) (lf 1008892084880736284) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 7896134307331279798330) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035172900632860393480) (lf 3277077) (lf 8560172032700990390284) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 123156241842220) (lf 102816619585683) (lf 102816619585683)) (node (lf 1974473) (lf 9150666010240467468316) (lf 1974473) (lf 1974473)) (node (lf 139104396091621) (lf 9150566962934502342742) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159239) (lf 3211591) (lf 108863597101106) (lf 12282159239)) (node (lf 66524279119913) (lf 1008908582051905594) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061472918) (lf 1008926169741606952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172250681444) (lf 1062930883168428052) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 121508719730829) (lf 3506545) (lf 7969885243834116915238) (lf 121508719730829)) (node (lf 1564859) (lf 7379400270195359711248) (lf 1564859) (lf 1564859)) (node (lf 2072797) (lf 819754092523339828) (lf 2072797) (lf 2072797)) (node (lf 136904835801273) (lf 1004413780866187334) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 155655) (lf 16846250171) (lf 990910671653404760) (lf 155655)) (node (lf 1564833) (lf 3441021) (lf 7231970454783723536440) (lf 1564833)) (node (lf 11953940559313576148996) (lf 6715425569931664982032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101304993) (lf 9150485879449511854132) (lf 15101304993) (lf 15101304993))) (node (node (lf 5033271307) (lf 2105473) (lf 7969885227341442498568) (lf 5033271307)) (node (lf 129205167022219) (lf 1135014318951071772) (lf 8707854113463434182744) (lf 129205167022219)) (node (lf 15772278987) (lf 7379508363183486566428) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820872) (lf 1117005965339246656) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5570453523) (lf 3506473) (lf 6789167512429386874900) (lf 5570453523)) (node (lf 11363716799950966136852) (lf 981891932828155950) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 133605361377491) (lf 927840484519739432) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 9127583752) (lf 1974385) (lf 1974385))) (node (node (lf 972865490509791368) (lf 3293523) (lf 111063291478076) (lf 972865490509791368)) (node (lf 102816351084699) (lf 138549404860480) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 1116991671687872556) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 13556768842) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 114852675792886373586534460) (lf 7305541231908302716936) (lf 1335443)) (node (lf 6509830161) (lf 107212047745040) (lf 9003056044246666379320) (lf 6509830161)) (node (lf 118211393167559) (lf 1008885487811166224) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 7379535399074901999670) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888517) (lf 17248952545) (lf 93467883945996) (lf 24740957888517)) (node (lf 11142328850567594852366) (lf 113262784528424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810573) (lf 900805692213428252) (lf 1810573) (lf 1810573)) (node (lf 7449976939) (lf 9298086864632337252424) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243022085866012676) (lf 3326259) (lf 93469628776486) (lf 1243022085866012676)) (node (lf 1499191) (lf 963877534721294388) (lf 1499191) (lf 1499191)) (node (lf 14564237461) (lf 981886979388424232) (lf 14564237461) (lf 14564237461)) (node (lf 17248952557) (lf 1004384090159480844) (lf 17248952557) (lf 17248952557))) (node (node (lf 14698111123) (lf 3318163) (lf 118760544075846) (lf 14698111123)) (node (lf 68723570860085) (lf 1008919577168183374) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003407790235) (lf 131948912050220) (lf 138003407790235) (lf 138003407790235)) (node (lf 2039929) (lf 15839518828) (lf 2039929) (lf 2039929)))) (node (node (node (lf 882786900221427845) (lf 9445872513900345000124) (lf 108860778528776) (lf 882786900221427845)) (node (lf 30239321546759) (lf 981891930814890000) (lf 9002920938456868274236) (lf 30239321546759)) (node (lf 57730333745221) (lf 9150593946049359642640) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 9298167919530025418806) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3457291) (lf 7969795157547918180364) (lf 9731956875)) (node (lf 32439284441139) (lf 107214463729708) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 9150512887853136592924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 8265105228598277226574) (lf 1941613) (lf 1941613))) (node (node (lf 10537312389) (lf 3440961) (lf 107763548586026) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 1080971125167358006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 1080973869248479272) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 747678908379611156) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663781805736230924) (lf 3309929) (lf 134154915053656) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 1080987068958376032) (lf 139100906021021) (lf 139100906021021)) (node (lf 1810651) (lf 1135026961187029036) (lf 1810651) (lf 1810651)) (node (lf 136905775456473) (lf 1004421476508172344) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13356032135) (lf 2105595) (lf 8117396129536604045320) (lf 13356032135)) (node (lf 31338833174537) (lf 837759151358033948) (lf 9002902928456405270596) (lf 31338833174537)) (node (lf 15638012101) (lf 783712100156801052) (lf 15638012101) (lf 15638012101)) (node (lf 15638257831) (lf 9150548933142830039098) (lf 15638257831) (lf 15638257831))) (node (node (lf 1224996691971784712) (lf 3391773) (lf 8560262104693537964044) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 136350381572140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1974417) (lf 100059182366760) (lf 1974417) (lf 1974417)) (node (lf 1957999) (lf 9298167937122211463254) (lf 1957999) (lf 1957999))) (node (node (lf 12416376981) (lf 3490121) (lf 120958225186866) (lf 12416376981)) (node (lf 16711622837) (lf 1135009371618508858) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 1117015860944044072) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936103172250566708) (lf 12819185706) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 8117414157133615939724) (lf 3228021) (lf 7453331375972059414570) (lf 8117414157133615939724)) (node (lf 11806492703664705601592) (lf 79167790317584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1826911) (lf 837768491032854580) (lf 1826911) (lf 1826911)) (node (lf 9187586568371679461560) (lf 1044943972181205062) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1106053) (lf 68727732084829) (lf 1062972122102333528) (lf 1106053)) (node (lf 1564827) (lf 3359103) (lf 7305793459875714990136) (lf 1564827)) (node (lf 13490495621) (lf 9297969740255699828752) (lf 13490495621) (lf 13490495621)) (node (lf 876645) (lf 9150512901047276126260) (lf 876645) (lf 876645))) (node (node (lf 10403029131) (lf 8658067521) (lf 9002902895471056437256) (lf 10403029131)) (node (lf 1053944578863022218) (lf 13086588968) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 9150395794262824747036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 1008926169741606976) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013707411) (lf 3309867) (lf 8560117993903508357140) (lf 12013707411)) (node (lf 103915996995733) (lf 1080971124630487086) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449555) (lf 1116991671687872552) (lf 16443449555) (lf 16443449555)) (node (lf 1657395039200723052) (lf 1004410478170505224) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 972878685320413320) (lf 3473751) (lf 127555966140476) (lf 972878685320413320)) (node (lf 7010609527555859234970) (lf 963880284506996808) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711950553) (lf 1008906378532012076) (lf 16711950553) (lf 16711950553)) (node (lf 7986798647) (lf 14966997074) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 139105067180221) (lf 6936642379230459625480) (lf 872488965)) (node (lf 15100813469) (lf 878301992559493136) (lf 8117450201319434911804) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 8043681215233716191248) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 1080963973643763766) (lf 1990891) (lf 1990891))) (node (node (lf 9731940491) (lf 3195139) (lf 107761535320076) (lf 9731940491)) (node (lf 16040452267) (lf 119859854393384) (lf 16040452267) (lf 16040452267)) (node (lf 1062970471896088716) (lf 1116978477548437532) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449960523) (lf 9150548940839411433544) (lf 7449960523) (lf 7449960523))) (node (node (lf 12147925139) (lf 3408183) (lf 107763280150566) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 1135014320561684532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443482261) (lf 1135009369000722472) (lf 16443482261) (lf 16443482261)) (node (lf 2105585) (lf 1004400582834143244) (lf 2105585) (lf 2105585))) (node (node (lf 8043618171440365453450) (lf 3473761) (lf 134153707094086) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 1135020368882270286) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956933029609626) (lf 981894675969933356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528305946681) (lf 1004400584578973734) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4764803079) (lf 1056891) (lf 127552476479496) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 1116982327450206224) (lf 8117540273311982485564) (lf 88859811084653856798556166)) (node (lf 12101532535098123534344) (lf 810733698323644444) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443613413) (lf 1008908577555349562) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 3375377) (lf 8560117989505461846028) (lf 11745222795)) (node (lf 63225878437907) (lf 13086752812) (lf 63225878437907) (lf 63225878437907)) (node (lf 1695889) (lf 9150548916650155622428) (lf 1695889) (lf 1695889)) (node (lf 13429788193594314408036) (lf 8265123242996786741326) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5838659603) (lf 3547567) (lf 118758665027626) (lf 5838659603)) (node (lf 35737953558581) (lf 102265520652346) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 981897974504865832) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315731) (lf 882786897200971796) (lf 16846315731) (lf 16846315731))) (node (node (lf 121508719730843) (lf 3309933) (lf 129757942218856) (lf 121508719730843)) (node (lf 1135011022429913244) (lf 1135039058432458864) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 14832853149) (lf 1135043453861691436) (lf 14832853149) (lf 14832853149)) (node (lf 141303956283609) (lf 1004411581708681284) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 40134925950981) (lf 2105535) (lf 7305757404690416893960) (lf 40134925950981)) (node (lf 10920940896786378440712) (lf 900827138327379996) (lf 9003056050843736145988) (lf 10920940896786378440712)) (node (lf 14564270217) (lf 85766202294300) (lf 14564270217) (lf 14564270217)) (node (lf 16577781927) (lf 9298167921729048674362) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417976457) (lf 3359007) (lf 97866467393556) (lf 88520417976457)) (node (lf 33538930286643) (lf 878300895061114926) (lf 33538930286643) (lf 33538930286643)) (node (lf 1080987069697294480) (lf 113254932512808) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7449927727) (lf 9150593986731289870426) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139159) (lf 3260747) (lf 103366441533496) (lf 14564139159)) (node (lf 32439015923739) (lf 113260637044800) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549291054346977352) (lf 837765192095219756) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104664576181) (lf 12819300408) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 270359) (lf 3375481) (lf 7305793452179133595690) (lf 270359)) (node (lf 1597507) (lf 900799095143464976) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 9297996781644673400884) (lf 778319) (lf 778319)) (node (lf 8389615707) (lf 972888576562495562) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1597573) (lf 68727329366077) (lf 1062977062656868447) (lf 1597573)) (node (lf 1826967) (lf 3506559) (lf 7969885253729721565240) (lf 1826967)) (node (lf 1630279) (lf 9150404794865009737744) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 9298122882434240004148) (lf 942187) (lf 942187))) (node (node (lf 11476885643) (lf 8657969249) (lf 8560262102494514708488) (lf 11476885643)) (node (lf 59926403964941) (lf 107214463729704) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663117) (lf 8264961085922410414108) (lf 1663117) (lf 1663117)) (node (lf 136905372803273) (lf 1117015860944044096) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013756563) (lf 3359023) (lf 7305793440084505690132) (lf 12013756563)) (node (lf 134702859493557) (lf 819754099167117364) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832787605) (lf 900819985864507432) (lf 14832787605) (lf 14832787605)) (node (lf 16175194349) (lf 1004413776705437704) (lf 16175194349) (lf 16175194349))) (node (node (lf 6107127827) (lf 3277145) (lf 115461874925636) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 1008916274136809539) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626206978123) (lf 927843783054671916) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130775) (lf 14765514844) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630618117) (lf 141304224653501) (lf 8117233999950018412552) (lf 4630618117)) (node (lf 319523) (lf 107212047908880) (lf 7453376421863937851452) (lf 319523)) (node (lf 8486466157489704943750) (lf 7896134284241535614992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 8265042165009354391606) (lf 1990819) (lf 1990819))) (node (node (lf 702640716170477700) (lf 3285391) (lf 118756651761676) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 131952334995496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423038629232654) (lf 8043681221830785957916) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846266603) (lf 9150566955237920948296) (lf 16846266603) (lf 16846266603))) (node (node (lf 12147925139) (lf 3391803) (lf 118758396592166) (lf 12147925139)) (node (lf 135802102669491) (lf 107214598045750) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854691476) (lf 123151745286184) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7852679219) (lf 1004418175020449804) (lf 7852679219) (lf 7852679219))) (node (node (lf 33537050976269) (lf 3162467) (lf 134153975529546) (lf 33537050976269)) (node (lf 68723839311917) (lf 1135024766928781398) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555816989) (lf 1008919572671741996) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950943288) (lf 1004421475300212774) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 9597689991) (lf 1007735) (lf 7231889363602151653384) (lf 9597689991)) (node (lf 127005875364007) (lf 89620666974236) (lf 8707854098070271393852) (lf 127005875364007)) (node (lf 110514274869385) (lf 900805692213231644) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 8043681238323460374586) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892968591) (lf 3522833) (lf 8560136003903971360780) (lf 13892968591)) (node (lf 102816619602099) (lf 113262784528428) (lf 102816619602099) (lf 102816619602099)) (node (lf 16175079631) (lf 9150566931048665137180) (lf 16175079631) (lf 16175079631)) (node (lf 13429788193594314358828) (lf 9150593980134220103758) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1499287) (lf 3260741) (lf 134151828045866) (lf 1499287)) (node (lf 66524816023607) (lf 927843788759089210) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 981902372551442472) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 1004418175557320724) (lf 2007157) (lf 2007157))) (node (node (lf 121508719763613) (lf 3408241) (lf 7305739406784581795878) (lf 121508719763613)) (node (lf 532543) (lf 702640709660016656) (lf 532543) (lf 532543)) (node (lf 15101304989) (lf 1008901980485582894) (lf 15101304989) (lf 15101304989)) (node (lf 136905641107641) (lf 990899676537126980) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 9731907719) (lf 2056383) (lf 8707709954294892953608) (lf 9731907719)) (node (lf 32438613270539) (lf 981874339434151964) (lf 8560280150977884684358) (lf 32438613270539)) (node (lf 1663051) (lf 981870486713892892) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 981894675969933376) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10805715081) (lf 3522847) (lf 108861583835156) (lf 10805715081)) (node (lf 64325524299827) (lf 107214061174830) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470404365078690807826) (lf 131948911886376) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175194319) (lf 9150666047623862812768) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416360585) (lf 3440975) (lf 115461069619256) (lf 12416360585)) (node (lf 94905178124558541550665754) (lf 123151745286179) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 819754091852234796) (lf 16711885015) (lf 16711885015)) (node (lf 139104933028021) (lf 14966816828) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 221199) (lf 3473785) (lf 7305739413381651562546) (lf 221199)) (node (lf 680003) (lf 810727101253910544) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 1008905279020466228) (lf 1827023) (lf 1827023)) (node (lf 8255135803) (lf 1062960569982378058) (lf 8255135803) (lf 8255135803)))))) (node (node (node (node (node (lf 155653) (lf 16846315739) (lf 1098993765584617535) (lf 155653)) (node (lf 1319067) (lf 3375485) (lf 8707709977384637136946) (lf 1319067)) (node (lf 1613893) (lf 1008885487811002384) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450695200) (lf 8043681235024925491252) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 900799099506311300) (lf 1958079) (lf 8560172030501967134728) (lf 900799099506311300)) (node (lf 102816082649227) (lf 1080971123422527516) (lf 8560262143176444936274) (lf 102816082649227)) (node (lf 12175328513094792527882) (lf 6715425576528734748700) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642281) (lf 963883575726948416) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570207763) (lf 3408169) (lf 127553281785876) (lf 5570207763)) (node (lf 64325524299797) (lf 963865988708352046) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134419) (lf 837768490630152232) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1004379691844468744) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139169) (lf 3195219) (lf 134152767569976) (lf 14564139169)) (node (lf 103916399583387) (lf 131954482479168) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 963869282075574316) (lf 16711885015) (lf 16711885015)) (node (lf 16980549813) (lf 13288333382) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1204363) (lf 114852675792889672658288700) (lf 6789032397843495747592) (lf 1204363)) (node (lf 4362346525) (lf 89619861667856) (lf 8560262128882793775160) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 900799095143661584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 9150666023434607001652) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582155) (lf 17249050849) (lf 6789068428839538032652) (lf 24740152582155)) (node (lf 25841409253391) (lf 13086752808) (lf 25841409253391) (lf 25841409253391)) (node (lf 1941701) (lf 8264979100320919928860) (lf 1941701) (lf 1941701)) (node (lf 1117024664621465800) (lf 8043708267617806041160) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10182836931262867980292) (lf 3195187) (lf 8117540251321749930004) (lf 10182836931262867980292)) (node (lf 1098979476296319124) (lf 900818892459933748) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16443482329) (lf 1135007169977434152) (lf 16443482329) (lf 16443482329)) (node (lf 16175177961) (lf 1062972116733624328) (lf 16175177961) (lf 16175177961))) (node (node (lf 12550643867) (lf 3244381) (lf 134153572876356) (lf 12550643867)) (node (lf 68723839311931) (lf 1135017065582231587) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733439131) (lf 113254932676652) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 15571083368) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 139104127525053) (lf 101164197019656) (lf 10000375941)) (node (lf 1466531) (lf 963859940119330832) (lf 8707755018878469062716) (lf 1466531)) (node (lf 57730333745223) (lf 9150566924451595370512) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 9150548930943806783542) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301739535) (lf 3211529) (lf 6789149493632830849036) (lf 5301739535)) (node (lf 16107552912) (lf 138551552344104) (lf 16107552912) (lf 16107552912)) (node (lf 16040714439) (lf 7896134290838605381660) (lf 16040714439) (lf 16040714439)) (node (lf 16846250155) (lf 9150666034429723279432) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220741) (lf 3350935) (lf 97867943788586) (lf 1220741)) (node (lf 135801968418967) (lf 981891933365026870) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587207) (lf 963880277192015912) (lf 48934106587207) (lf 48934106587207)) (node (lf 7718199347) (lf 12819005460) (lf 7718199347) (lf 7718199347))) (node (node (lf 85837127663781805736280084) (lf 3178857) (lf 120960775323736) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 1117012567442522202) (lf 68723570745373) (lf 68723570745373)) (node (lf 1567320846287716380) (lf 1135024762163740716) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 136905775554793) (lf 1004418177570586674) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355835527) (lf 909407) (lf 7231952413996934955016) (lf 13355835527)) (node (lf 1035923583015338118) (lf 878300893853155356) (lf 8117459212916736180292) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 1080949679992406044) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 8265069188806141919290) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035172900632860393480) (lf 3293461) (lf 7969885229540465754124) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 123158389325868) (lf 133603213631667) (lf 133603213631667)) (node (lf 1646737) (lf 9298239962830412316700) (lf 1646737) (lf 1646737)) (node (lf 16980517101) (lf 9298140915524447191126) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429642887) (lf 3227975) (lf 111062620389426) (lf 14429642887)) (node (lf 66524816023593) (lf 1008913531397734458) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 1117012562409111592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250681396) (lf 1099000914557960212) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6936696433977169445004) (lf 3539313) (lf 7453313361573549899818) (lf 6936696433977169445004)) (node (lf 1564855) (lf 8043483056850111528976) (lf 1564855) (lf 1564855)) (node (lf 1810589) (lf 7379517383576880857140) (lf 1810589) (lf 1810589)) (node (lf 9445854497302812360920) (lf 1004418178912763974) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 155659) (lf 16846119099) (lf 1004423677678944344) (lf 155659)) (node (lf 1826977) (lf 3473789) (lf 7969840217733447778360) (lf 1826977)) (node (lf 11953940559313576148996) (lf 810727102059282448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101272225) (lf 9298059832039456702516) (lf 15101272225) (lf 15101272225))) (node (node (lf 5033517067) (lf 8658067577) (lf 8117459179931387346952) (lf 5033517067)) (node (lf 837765199679471754) (lf 2953117731) (lf 9003002018643323879512) (lf 837765199679471754)) (node (lf 15772377291) (lf 7896017197248293535772) (lf 15772377291) (lf 15772377291)) (node (lf 108807751488355205487820840) (lf 1135020364117164096) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 82814444134824463330082835) (lf 3522857) (lf 7453313349478921994260) (lf 82814444134824463330082835)) (node (lf 103916265447603) (lf 1008901984982138926) (lf 103916265447603) (lf 103916265447603)) (node (lf 8929206034056095482002) (lf 963869282075574312) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 14966390792) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 972878685320429716) (lf 3342675) (lf 115461338054716) (lf 972878685320429716)) (node (lf 138001260109995) (lf 138551552344128) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 1135006070465789996) (lf 1777865) (lf 1777865)) (node (lf 8121147507) (lf 14966931530) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1597587) (lf 139105067245805) (lf 8117197971152999383048) (lf 1597587)) (node (lf 6510092321) (lf 783715955024183312) (lf 7305793462074738245692) (lf 6510092321)) (node (lf 127008023060679) (lf 1116971880478670864) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 900819985864589366) (lf 1990887) (lf 1990887))) (node (node (lf 9887580933094851559428) (lf 1157563659344281824) (lf 97865930522636) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 117658683621416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1941645) (lf 963856087936139292) (lf 1941645) (lf 1941645)) (node (lf 8255283307) (lf 8043744296414825070664) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182836931262867980292) (lf 3375413) (lf 97867675353126) (lf 10182836931262867980292)) (node (lf 31339772796967) (lf 981891933230809140) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449493) (lf 1008908577555300392) (lf 16443449493) (lf 16443449493)) (node (lf 1974509) (lf 12818939916) (lf 1974509) (lf 1974509))) (node (node (lf 12550627467) (lf 3375457) (lf 120959567364166) (lf 12550627467)) (node (lf 33539064438813) (lf 1008919579315667022) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675210) (lf 136347495432236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621122649) (lf 16376127604) (lf 70926621122649) (lf 70926621122649)))) (node (node (node (lf 1105927) (lf 9445872513899808129212) (lf 111059801817096) (lf 1105927)) (node (lf 56628540153895) (lf 1008895936393117712) (lf 8117513251714218213436) (lf 56628540153895)) (node (lf 48933166948361) (lf 9298167898639304491024) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 900822184887844922) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956871) (lf 3178765) (lf 7231952416195958210572) (lf 9731956871)) (node (lf 63225475784723) (lf 100066497314860) (lf 63225475784723) (lf 63225475784723)) (node (lf 1695945) (lf 9298086840443081441308) (lf 1695945) (lf 1695945)) (node (lf 68727060930661) (lf 8855401038958056620110) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12147990677) (lf 3473729) (lf 108863060230186) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 1116999922186387510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1117002666804314152) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 801722103908155412) (lf 16443662515) (lf 16443662515))) (node (node (lf 86322065875085) (lf 3178861) (lf 127558113624156) (lf 86322065875085)) (node (lf 139100905971869) (lf 1117015865977405536) (lf 139100905971869) (lf 139100905971869)) (node (lf 16980353243) (lf 1080987063388209196) (lf 16980353243) (lf 16980353243)) (node (lf 136905775456441) (lf 1099000916973879352) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7305658333200028598407) (lf 2105591) (lf 8560117987306438590472) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 878304192388087836) (lf 8560262135479863541828) (lf 57728185999399)) (node (lf 13490495625) (lf 810733698323677212) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 9150566947541339553850) (lf 16040911047) (lf 16040911047))) (node (node (lf 1224996691971768328) (lf 3473693) (lf 8707908114877520871436) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 136352529055788) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16175079625) (lf 102258474057768) (lf 16175079625) (lf 16175079625)) (node (lf 7584211023) (lf 9150666042126304673878) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563860629) (lf 3162443) (lf 127555295051826) (lf 14563860629)) (node (lf 136351858475188) (lf 1135014320964337722) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426882121) (lf 1135030259721961512) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028083) (lf 14966669354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8117414155484147122316) (lf 3277173) (lf 8117414162626811232298) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 810727101253877776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 794719) (lf 7379535397975390371892) (lf 794719) (lf 794719)) (node (lf 9445854497302006923448) (lf 1062958370959122502) (lf 9445854497302006923448) (lf 9445854497302006923448))))) (node (node (node (node (lf 1138821) (lf 70926889558109) (lf 1099000919121363032) (lf 1138821)) (node (lf 1826971) (lf 3383707) (lf 7969876246530466807864) (lf 1826971)) (node (lf 1876165) (lf 819734301314039824) (lf 1876165) (lf 1876165)) (node (lf 942181) (lf 9298086853637220974644) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 8658034801) (lf 8560199052099731406856) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 95668450738216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663173) (lf 9297969746852769595420) (lf 1663173) (lf 1663173)) (node (lf 136904835915977) (lf 1117012562409111616) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161191059) (lf 3326251) (lf 7305757411287486660628) (lf 14161191059)) (node (lf 134702859460787) (lf 1116988376039227438) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564352149) (lf 1135006070465789992) (lf 14564352149) (lf 14564352149)) (node (lf 1657395039200723048) (lf 891817738707189768) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1269787) (lf 3490135) (lf 129754989428796) (lf 1269787)) (node (lf 9224227824150620029098) (lf 981894683016511560) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 1116992771199516716) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 14497079384) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 139105067049149) (lf 7231790284410349322248) (lf 1409359877)) (node (lf 1319057) (lf 837759150552727568) (lf 8560172059089269456956) (lf 1319057)) (node (lf 7896134315035445444742) (lf 8265042144118633463824) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 1116992771199598646) (lf 1925315) (lf 1925315))) (node (node (lf 10537246859) (lf 3219847) (lf 108861046964236) (lf 10537246859)) (node (lf 11745419407) (lf 123156241842216) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 1134992876326354972) (lf 1695823) (lf 1695823)) (node (lf 8255266891) (lf 9298122893429356281928) (lf 8255266891) (lf 8255266891))) (node (node (lf 1220755) (lf 3424567) (lf 108862791794726) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 837769597188259894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443285653) (lf 109955995140136) (lf 16443285653) (lf 16443285653)) (node (lf 1990771) (lf 882782499154460684) (lf 1990771) (lf 1990771))) (node (node (lf 1286173) (lf 3490145) (lf 115462277578826) (lf 1286173)) (node (lf 35738221977629) (lf 981902379597906006) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956382669815962) (lf 1008916274136809516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621024345) (lf 882796792805621798) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 4764852231) (lf 1056887) (lf 129751499767816) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 1116999919636250640) (lf 8560262131081817030716) (lf 88859811120682653817520134)) (node (lf 12101532535098123517960) (lf 819740897712603164) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443547845) (lf 1116994970222854202) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892706443) (lf 3440913) (lf 7305757406889440149516) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 109962102112300) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101190345) (lf 9298122869240100470812) (lf 15101190345) (lf 15101190345)) (node (lf 13429734148749317144620) (lf 8855419053356566134862) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838921751) (lf 3178821) (lf 120957688315946) (lf 5838921751)) (node (lf 31339772813353) (lf 107214866481210) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215052822) (lf 1008919572671741992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315699) (lf 891794096455729172) (lf 16846315699) (lf 16846315699))) (node (node (lf 88521223348365) (lf 3342701) (lf 134155988795496) (lf 88521223348365)) (node (lf 138551150198940) (lf 1135039060579942512) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103053766813) (lf 6862999539014284247086) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956283577) (lf 909834883244310596) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 40134926016521) (lf 2056439) (lf 7969840191345168711688) (lf 40134926016521)) (node (lf 1333122668064743432) (lf 927831143905607708) (lf 9003074065242245660740) (lf 1333122668064743432)) (node (lf 15638012041) (lf 900805692213264412) (lf 15638012041) (lf 15638012041)) (node (lf 15503777959) (lf 9298276008120105762874) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940489) (lf 3408159) (lf 101165002326036) (lf 9731940489)) (node (lf 31339638579221) (lf 819750800632234030) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 117653515894824) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 9298167939321234718810) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805747849) (lf 3293515) (lf 107764488110136) (lf 10805747849)) (node (lf 67623924949035) (lf 113262784528448) (lf 67623924949035) (lf 67623924949035)) (node (lf 1549304248486510664) (lf 95661806960684) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16443662517) (lf 12348809272) (lf 16443662517) (lf 16443662517))) (node (node (lf 270351) (lf 3408249) (lf 8560172049193664806954) (lf 270351)) (node (lf 565315) (lf 1008885487810969616) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 900818886352961588) (lf 1843423) (lf 1843423)) (node (lf 8389615675) (lf 1004421477716131914) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1138823) (lf 68727329235005) (lf 1099008066416705644) (lf 1138823)) (node (lf 1564815) (lf 3539327) (lf 8117459206319666413624) (lf 1564815)) (node (lf 47834058006599) (lf 837748699823554576) (lf 47834058006599) (lf 47834058006599)) (node (lf 876579) (lf 8265123228703135580212) (lf 876579) (lf 876579))) (node (node (lf 13624369291) (lf 8657969217) (lf 8560280116893024223240) (lf 13624369291)) (node (lf 59927477723149) (lf 100066497314856) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906463941) (lf 9150404801462079504412) (lf 15906463941) (lf 15906463941)) (node (lf 9150666052579048063176) (lf 1135030259721961536) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161240211) (lf 3408175) (lf 7969876226739257507860) (lf 14161240211)) (node (lf 134702591025301) (lf 837768497676632116) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443400389) (lf 963870381587218472) (lf 16443400389) (lf 16443400389)) (node (lf 16175194349) (lf 1004418174752014344) (lf 16175194349) (lf 16175194349))) (node (node (lf 3959644171) (lf 3359067) (lf 118760409858116) (lf 3959644171)) (node (lf 1548349) (lf 1008916280780783688) (lf 1548349) (lf 1548349)) (node (lf 67626072629275) (lf 1008908577555300396) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130743) (lf 14764728412) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 141304224522429) (lf 8559955857719852957704) (lf 4630683653)) (node (lf 352291) (lf 900809545336029200) (lf 7748524327043827548220) (lf 352291)) (node (lf 1646665) (lf 8265069165716397735952) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 9150485880549023481910) (lf 1597603) (lf 1597603))) (node (node (lf 1171471) (lf 3293443) (lf 120955675049996) (lf 1171471)) (node (lf 16174669969) (lf 131954482479144) (lf 16174669969) (lf 16174669969)) (node (lf 12322920488879339945998) (lf 8265042150715703230492) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726059) (lf 9298140907827865796680) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537312389) (lf 3440955) (lf 120957419880486) (lf 10537312389)) (node (lf 101717107859607) (lf 900827140072210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098997070428668052) (lf 131948912050216) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986896979) (lf 1004421473555382284) (lf 7986896979) (lf 7986896979))) (node (node (lf 51129237020685) (lf 3228003) (lf 118761349382226) (lf 51129237020685)) (node (lf 68723839311901) (lf 1008926174237950042) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605853) (lf 1117005965339246636) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950812216) (lf 1062940778773078054) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 10134560903) (lf 1007727) (lf 7305676339897124077576) (lf 10134560903)) (node (lf 127005338427527) (lf 107212853018652) (lf 9003002003250161090620) (lf 127005338427527)) (node (lf 14564270279) (lf 927827290380107804) (lf 14564270279) (lf 14564270279)) (node (lf 7986815079) (lf 8265042167208377647162) (lf 7986815079) (lf 7986815079))) (node (node (lf 7600842263877932630150) (lf 3391763) (lf 9002857861673805905932) (lf 7600842263877932630150)) (node (lf 133602945179827) (lf 117658683621420) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101190289) (lf 9298140883638609985564) (lf 15101190289) (lf 15101190289)) (node (lf 139104396091627) (lf 9298167932724164952142) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1761431) (lf 3293509) (lf 101167015591986) (lf 1761431)) (node (lf 66524279136297) (lf 963872585778118714) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571270) (lf 1008923970718318632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867061) (lf 972858889748545556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 103914386137229) (lf 3441009) (lf 7231970444888118886438) (lf 103914386137229)) (node (lf 516155) (lf 6641530507245635469328) (lf 516155) (lf 516155)) (node (lf 16980386013) (lf 1116988373153087534) (lf 16980386013) (lf 16980386013)) (node (lf 141303956185305) (lf 1044942872669577284) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 13490004103) (lf 2023663) (lf 9002857859474782650376) (lf 13490004103)) (node (lf 58827831877675) (lf 981891931620196380) (lf 8707908146763358076998) (lf 58827831877675)) (node (lf 58829979639883) (lf 1008892084880769052) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 1008916274136809536) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187977) (lf 3162407) (lf 111060607123476) (lf 1187977)) (node (lf 64324987412501) (lf 900815593925050414) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 136347495268392) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194287) (lf 9298240000213807661152) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563844233) (lf 3457359) (lf 118759604551736) (lf 14563844233)) (node (lf 94905178124558541550600218) (lf 123156241842240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777879) (lf 837768490630152236) (lf 1777879) (lf 1777879)) (node (lf 16712114405) (lf 13154902084) (lf 16712114405) (lf 16712114405))) (node (node (lf 778267) (lf 3506553) (lf 7748461271151486107698) (lf 778267)) (node (lf 1614019) (lf 819734300642869264) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1116991671687970868) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 1099000918181838922) (lf 16980599027) (lf 16980599027)))))) (node (node (node (node (node (lf 286725) (lf 16846315707) (lf 1098993770618060882) (lf 286725)) (node (lf 1319063) (lf 3391869) (lf 7748515314347014651954) (lf 1319063)) (node (lf 1459221259681833026) (lf 1116971880478507024) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 12987084341976450662432) (lf 8265042163909842763828) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 1138699) (lf 1827007) (lf 8707745983091911983112) (lf 1138699)) (node (lf 129205167055019) (lf 1116999920441557020) (lf 9002984000946279481426) (lf 129205167055019)) (node (lf 12175328519691862294538) (lf 6862999529118679597084) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129453998121) (lf 981897974504865856) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5570224147) (lf 3424553) (lf 129752305074196) (lf 5570224147)) (node (lf 11363716799950966136882) (lf 963877534318641198) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16309248211) (lf 98960341893160) (lf 16309248211) (lf 16309248211)) (node (lf 16040714415) (lf 666607518017028104) (lf 16040714415) (lf 16040714415))) (node (node (lf 14564139145) (lf 3227987) (lf 107764756545596) (lf 14564139145)) (node (lf 138001394393259) (lf 136350381572160) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711950553) (lf 1008905279020367916) (lf 16711950553) (lf 16711950553)) (node (lf 16443547829) (lf 14966898758) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335435) (lf 114852675792889672121417788) (lf 6936606350433440595976) (lf 1335435)) (node (lf 6509830173) (lf 107212047712272) (lf 8560280143281303289912) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 963849490866372624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 9298276004821570879540) (lf 1876163) (lf 1876163))) (node (node (lf 24740152582149) (lf 17249018097) (lf 7969660049559096819724) (lf 24740152582149)) (node (lf 61026049810471) (lf 109962102112296) (lf 61026049810471) (lf 61026049810471)) (node (lf 1613965) (lf 9150422815860589019164) (lf 1613965) (lf 1613965)) (node (lf 1117024664621449416) (lf 8265069196502723313736) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1243008891726479364) (lf 3227955) (lf 8560262109091584475156) (lf 1243008891726479364)) (node (lf 1098981675319574676) (lf 900827139937992756) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832836757) (lf 102258876825640) (lf 14832836757) (lf 14832836757)) (node (lf 16175177961) (lf 1099000913752653832) (lf 16175177961) (lf 16175177961))) (node (node (lf 14698127515) (lf 3277149) (lf 111063962566726) (lf 14698127515)) (node (lf 33539064504365) (lf 1135017070347386952) (lf 33539064504365) (lf 33539064504365)) (node (lf 138003407855819) (lf 117653516058668) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577650871) (lf 15839256684) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 9445872513900345131228) (lf 103363220307976) (lf 13221601413)) (node (lf 1368103) (lf 963877532305375248) (lf 9002902924058358759484) (lf 1368103)) (node (lf 48933166964745) (lf 9298140877041540218896) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 8265123229802647207990) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154239495) (lf 3293449) (lf 8560036924712169029644) (lf 3154239495)) (node (lf 1966224) (lf 95668450738220) (lf 1966224) (lf 1966224)) (node (lf 13893165199) (lf 8043708243428550230044) (lf 13893165199) (lf 13893165199)) (node (lf 15772246187) (lf 9298276015816687157320) (lf 15772246187) (lf 15772246187))) (node (node (lf 1482901) (lf 3375425) (lf 101166478721066) (lf 1482901)) (node (lf 7010591510958326464662) (lf 1008906383028650038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254355) (lf 981894675969933352) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577896691) (lf 9932890132) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663781805736280076) (lf 3211625) (lf 127557845188696) (lf 85837127663781805736280076)) (node (lf 103916399665309) (lf 1135026965952036954) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101305051) (lf 1008926169741606956) (lf 15101305051) (lf 15101305051)) (node (lf 136905775554777) (lf 1099000916571226162) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 11208417415) (lf 909375) (lf 7305739390291907379208) (lf 11208417415)) (node (lf 1035927981061849222) (lf 819744752848519196) (lf 8560181070686570725444) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 1116978477548240924) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 9298086856935755857978) (lf 16577798375) (lf 16577798375))) (node (node (lf 1224988445433233416) (lf 3326229) (lf 8560181039900245147660) (lf 1224988445433233416)) (node (lf 6863008549520194945170) (lf 131952334995500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1974497) (lf 9298275991627431346204) (lf 1974497) (lf 1974497)) (node (lf 16980484325) (lf 8855446079352376918102) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429905047) (lf 3260743) (lf 115460666966066) (lf 14429905047)) (node (lf 12416639157) (lf 1080966176089964602) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1135026961187029032) (lf 1777753) (lf 1777753)) (node (lf 13724918087124272316468) (lf 12819152934) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 8117288054694580748428) (lf 3178869) (lf 7231970447087142141994) (lf 8117288054694580748428)) (node (lf 1564847) (lf 8264843985735028801552) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 8264961099116549947444) (lf 16980353181) (lf 16980353181)) (node (lf 9445854497302812360888) (lf 1004421477447696454) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 286739) (lf 9298289549712696230074) (lf 1044953867785855064) (lf 286739)) (node (lf 1269911) (lf 3506557) (lf 8560136028093227171896) (lf 1269911)) (node (lf 1459221259480481796) (lf 7896017190651223769104) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9445746397716005191840) (lf 7896134304032744914996) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 80396297311661228071944203) (lf 8658067569) (lf 8560181037701221892104) (lf 80396297311661228071944203)) (node (lf 1053944579064422562) (lf 10939105320) (lf 8707908158857985982556) (lf 1053944579064422562)) (node (lf 14698504331) (lf 8043591149838238384156) (lf 14698504331) (lf 14698504331)) (node (lf 108807456308923179341512744) (lf 1008923970718318656) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3162411) (lf 7748461254658811691028) (lf 10134659219)) (node (lf 101716973740181) (lf 1008913530592428078) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836819) (lf 1008905279020367912) (lf 14832836819) (lf 14832836819)) (node (lf 13577380161132323242088) (lf 747672311309844488) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 972878684649324680) (lf 3359063) (lf 118759872987196) (lf 972878684649324680)) (node (lf 138001260109979) (lf 927851485340483656) (lf 138001260109979) (lf 138001260109979)) (node (lf 2040025) (lf 100059853537324) (lf 2040025) (lf 2040025)) (node (lf 8121147479) (lf 14094426194) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 7158066364012550996100) (lf 139105067245789) (lf 8559919828922833928200) (lf 7158066364012550996100)) (node (lf 1319069) (lf 878300893047848976) (lf 7748515319844572790844) (lf 1319069)) (node (lf 118210990497927) (lf 1134986279256588304) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 927841584031465526) (lf 1892547) (lf 1892547))) (node (node (lf 9887652990688889487364) (lf 3162371) (lf 101164465455116) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 117660831105064) (lf 11745452199) (lf 11745452199)) (node (lf 15906414733) (lf 981870486714056732) (lf 15906414733) (lf 15906414733)) (node (lf 7315742795) (lf 8265105225299742343240) (lf 7315742795) (lf 7315742795))) (node (node (lf 1243022086335799300) (lf 3424565) (lf 101166210285606) (lf 1243022086335799300)) (node (lf 30239992635415) (lf 1008913530995081268) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443482309) (lf 1080966172666970152) (lf 16443482309) (lf 16443482309)) (node (lf 17248952553) (lf 9396019212) (lf 17248952553) (lf 17248952553))) (node (node (lf 14698111115) (lf 3408225) (lf 127556637229126) (lf 14698111115)) (node (lf 68723570860077) (lf 1080977173353726030) (lf 68723570860077) (lf 68723570860077)) (node (lf 8191345281055680184474) (lf 138546787123244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077785) (lf 16375513183) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1543577607) (lf 9335178535360133824700) (lf 118756383326216) (lf 1543577607)) (node (lf 56628540137479) (lf 1008913528579162128) (lf 8707809062073997606972) (lf 56628540137479)) (node (lf 57729259970569) (lf 9298275985030361579536) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 927843783054721082) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745239183) (lf 3260685) (lf 7305739392490930634764) (lf 11745239183)) (node (lf 32439284424723) (lf 102265520603180) (lf 32439284424723) (lf 32439284424723)) (node (lf 1843407) (lf 8043744272225569259548) (lf 1843407) (lf 1843407)) (node (lf 68727060930605) (lf 9150548944137946316878) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3506497) (lf 111062083518506) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1135007172595253302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 1135017065582231592) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 1004400583371014164) (lf 16577880275) (lf 16577880275))) (node (node (lf 103914386186381) (lf 3244397) (lf 129757136912476) (lf 103914386186381)) (node (lf 103916332548252) (lf 1135030264486920288) (lf 103916332548252) (lf 103916332548252)) (node (lf 14832853149) (lf 1117015860944044076) (lf 14832853149) (lf 14832853149)) (node (lf 136905775325369) (lf 891816085010505788) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1122313) (lf 2105583) (lf 8707691939896383438856) (lf 1122313)) (node (lf 57727112241161) (lf 89620667170844) (lf 8560280149878373056580) (lf 57727112241161)) (node (lf 128106595131529) (lf 819740897712635932) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 9298140900131284402234) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956873) (lf 3490077) (lf 91269397528596) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 138549404860460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101141137) (lf 4295327784) (lf 15101141137) (lf 15101141137)) (node (lf 7584210991) (lf 9298276023513268551766) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416376969) (lf 3195211) (lf 129754318340146) (lf 12416376969)) (node (lf 1531963) (lf 109962102112320) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 1117024657037197352) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114419) (lf 12819251250) (lf 16712114419) (lf 16712114419))) (node (node (lf 8117414157133615890572) (lf 3309941) (lf 8560136020396645777450) (lf 8117414157133615890572)) (node (lf 11806492703664705601568) (lf 819734300642836496) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778331) (lf 8264979113515059462196) (lf 778331) (lf 778331)) (node (lf 9445854496202495295672) (lf 1099000917913403462) (lf 9445854496202495295672) (lf 9445854496202495295672))))) (node (node (node (node (lf 1204357) (lf 70926889492573) (lf 1044956066809110620) (lf 1204357)) (node (lf 1237135) (lf 3408255) (lf 8560172056890246201400) (lf 1237135)) (node (lf 1613957) (lf 7379517363785671557136) (lf 1613957) (lf 1613957)) (node (lf 827459) (lf 8265105214304626065460) (lf 827459) (lf 827459))) (node (node (lf 13624254603) (lf 8658034785) (lf 8560235080896750436360) (lf 13624254603)) (node (lf 33538124898317) (lf 107214061027368) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810635) (lf 819740898383806492) (lf 1810635) (lf 1810635)) (node (lf 136905372803301) (lf 1135026961187029056) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013723795) (lf 3391789) (lf 7748479269057321205780) (lf 12013723795)) (node (lf 134702322573461) (lf 1116999921649516590) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832787653) (lf 837769590141796392) (lf 14832787653) (lf 14832787653)) (node (lf 1657395039200706664) (lf 1004411577682149384) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3959660571) (lf 3178841) (lf 134153036005436) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 1008916274136809507) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 102258876825644) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 14496292952) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630585349) (lf 141304224719085) (lf 7305577260705321746440) (lf 4630585349)) (node (lf 1843361) (lf 89619861864464) (lf 8707746011679214305340) (lf 1843361)) (node (lf 8486430125394151096454) (lf 9150485859658302554128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 1135007169977516086) (lf 1925283) (lf 1925283))) (node (node (lf 10537279629) (lf 3227907) (lf 111060070252556) (lf 10537279629)) (node (lf 16040452263) (lf 123151745310760) (lf 16040452263) (lf 16040452263)) (node (lf 61028197556295) (lf 7600959364060951412764) (lf 61028197556295) (lf 61028197556295)) (node (lf 7181262891) (lf 8265123239698251857992) (lf 7181262891) (lf 7181262891))) (node (node (lf 99516339626131) (lf 3506487) (lf 111061815083046) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 878304194132918326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269854691524) (lf 113254932676648) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986913395) (lf 909804096918732812) (lf 7986913395) (lf 7986913395))) (node (node (lf 33537051025421) (lf 3514795) (lf 118760812511306) (lf 33537051025421)) (node (lf 68723839311925) (lf 1008923977362178134) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 1117002666804314156) (lf 1810525) (lf 1810525)) (node (lf 66527500640313) (lf 909818390569893926) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 4765048839) (lf 1056879) (lf 134149546344456) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 1134996725959720976) (lf 9002983988851651575868) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 837755296490520604) (lf 13490512069) (lf 13490512069)) (node (lf 1099008067021611204) (lf 1135009369000771642) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 11745222791) (lf 3457297) (lf 7748479264659274694668) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 109964249595948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16174932169) (lf 8265123215508996046876) (lf 16174932169) (lf 16174932169)) (node (lf 13429788193594314407980) (lf 9298140911126400680014) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1237139) (lf 3195205) (lf 127554758180906) (lf 1237139)) (node (lf 66524279136309) (lf 900822190994817082) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 1117005965339246632) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 1004411578487455764) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914654638221) (lf 3285391) (lf 134156257230956) (lf 103914654638221)) (node (lf 1135011022429913244) (lf 1135043458626453624) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1843421) (lf 8264952088618760306734) (lf 1843421) (lf 1843421)) (node (lf 136905641238745) (lf 972885278027612228) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 9740205138888510980100) (lf 2056431) (lf 8117414143935113560072) (lf 9740205138888510980100)) (node (lf 1400875) (lf 927848736091652124) (lf 8117540278809540624454) (lf 1400875)) (node (lf 128107668906121) (lf 927827290380140572) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 927851479636181056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940489) (lf 3473695) (lf 103364025614356) (lf 9731940489)) (node (lf 64325255864371) (lf 837765199141748782) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033618214931) (lf 119852807585832) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 9298239996915272777818) (lf 16175194347) (lf 16175194347))) (node (node (lf 12416458901) (lf 3342667) (lf 108863999754296) (lf 12416458901)) (node (lf 94902964506261946789871642) (lf 117660831105088) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272279) (lf 1008901980485435436) (lf 15101272279) (lf 15101272279)) (node (lf 139104933028069) (lf 14966784056) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 778273) (lf 3424633) (lf 8560181056392919564330) (lf 778273)) (node (lf 581699) (lf 1116971880478474256) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 927840484519837748) (lf 1827035) (lf 1827035)) (node (lf 8255332411) (lf 990902975072010314) (lf 8255332411) (lf 8255332411))))) (node (node (node (node (lf 1204359) (lf 68726792364093) (lf 5460866824533992112136) (lf 1204359)) (node (lf 1826959) (lf 107214463729699) (lf 8560181064089500958776) (lf 1826959)) (node (lf 47834057990151) (lf 7379535378184181071888) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 9150566944242804670516) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 8657838145) (lf 8707908112678497615880) (lf 13624500363)) (node (lf 1351112876580225036) (lf 107214597963816) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 13624713357) (lf 837755296893321244) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465828) (lf 1117024657037197376) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161436819) (lf 3440943) (lf 8560172037099036901396) (lf 14161436819)) (node (lf 134702859460757) (lf 878304193998700596) (lf 134702859460757) (lf 134702859460757)) (node (lf 14161584277) (lf 1008906378532012072) (lf 14161584277) (lf 14161584277)) (node (lf 16175194345) (lf 972852292678778888) (lf 16175194345) (lf 16175194345))) (node (node (lf 6107389979) (lf 3391835) (lf 120959433146436) (lf 6107389979)) (node (lf 35738222026805) (lf 1080973872671359048) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357961242) (lf 1116994970222805036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 14967079004) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9463472261) (lf 139104664527069) (lf 91268592222216) (lf 9463472261)) (node (lf 417827) (lf 900827137522073616) (lf 7969885255928744820796) (lf 417827)) (node (lf 48933166964805) (lf 8265105194513416765456) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 9298059833138968330294) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140973579) (lf 3318163) (lf 127552744914956) (lf 1140973579)) (node (lf 1425552) (lf 136350381572136) (lf 1425552) (lf 1425552)) (node (lf 12322920488879339913230) (lf 8855337961075482624028) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943819) (lf 8855446071655795523656) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147990677) (lf 3473723) (lf 127554489745446) (lf 12147990677)) (node (lf 135802102669479) (lf 927848737836482614) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269451923604) (lf 136347495432232) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986896947) (lf 990868890211549196) (lf 7986896947) (lf 7986896947))) (node (node (lf 51131384569877) (lf 3260771) (lf 127557442535506) (lf 51131384569877)) (node (lf 33538661785629) (lf 1008926176385433690) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057693) (lf 1135020364117164076) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643491687329514818043960) (lf 990885382885965866) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 11208302727) (lf 1007711) (lf 8560054936911655288840) (lf 11208302727)) (node (lf 127005875298439) (lf 89620667007004) (lf 8707908141265799938108) (lf 127005875298439)) (node (lf 15638012103) (lf 963856087935942684) (lf 15638012103) (lf 15638012103)) (node (lf 7047274567) (lf 9150485882748046737466) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187857) (lf 3178773) (lf 7305793435686459179020) (lf 1187857)) (node (lf 102816485367955) (lf 117660831105068) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174932113) (lf 9150593952646429409308) (lf 16174932113) (lf 16174932113)) (node (lf 16175177963) (lf 8265123247394833252438) (lf 16175177963) (lf 16175177963))) (node (node (lf 12282159251) (lf 3342661) (lf 103366038880306) (lf 12282159251)) (node (lf 35737953542185) (lf 963877535123947578) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191327264458147414166) (lf 1117010363385823272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306044981) (lf 990873288258060308) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 121506572181645) (lf 3457393) (lf 7305757421183091310630) (lf 121506572181645)) (node (lf 516151) (lf 6862891436130552741904) (lf 516151) (lf 516151)) (node (lf 15101304989) (lf 8265105211006091182126) (lf 15101304989) (lf 15101304989)) (node (lf 141303956185273) (lf 1062957271447494724) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9731907717) (lf 2023647) (lf 7305793433487435923464) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 1008895937198424092) (lf 9003056051943247773766) (lf 90068884478223274941366282)) (node (lf 58829174300683) (lf 1080949679992438812) (lf 58829174300683) (lf 58829174300683)) (node (lf 66527500754985) (lf 1080973869248479296) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1319057) (lf 3211559) (lf 115458653700116) (lf 1319057)) (node (lf 33538930286613) (lf 900827139535339566) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512453668770955282) (lf 138546786959400) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16040943823) (lf 9298276029010826690656) (lf 16040943823) (lf 16040943823))) (node (node (lf 14564139157) (lf 3490127) (lf 120958627840056) (lf 14564139157)) (node (lf 103916399648939) (lf 123151745310784) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272279) (lf 98960341893164) (lf 15101272279) (lf 15101272279)) (node (lf 16712114357) (lf 13154115652) (lf 16712114357) (lf 16712114357))) (node (node (lf 188431) (lf 3539321) (lf 9002839868166017318962) (lf 188431)) (node (lf 1630403) (lf 79169132527632) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695256) (lf 1135006070465888308) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980599019) (lf 1004421478253002834) (lf 16980599019) (lf 16980599019)))))))
set_option maxRecDepth 524288 in
private def p38975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa56121829488770ffc21d443787fe10da219c3ff086510d61ff84348abb17e42ae455f8bf2157a307c5f50c1d16d62fb85b48b6317dc2d845af8bee16ba2d9c5f70b654ebe1ff93b4a7130da49d7536584864d9231ec63d27114b4e2fc92d283df09140f752e187ca4b829e7c141031523d647a8202a79b00f420653cba69210329e4c10527294f1e31687889247248c50089e70ecd241e4fc8906a72305749c8818a932b26dc4ca493593f224d29e2c06304414f0e3b3840d278325744f753bf82064e529dec2b101320a429ddc8e513dd4ee611b859103214ede36e86e30c7d4ed6035867508754ece06b80d3005d10361fa840ca76318bc0118264a75f0f943ce815b06954eb62f6889f0c054eae11283a32753065c0e253a7835e032c11053a5844e26e40e288f192a623c29c7c22d271d4e8e11a8188a743200c1ca539f850e0e52303c5ed0c0d4e7633586a2a7371be437b863ea0770f940ad8346a05b26c44fbc9f913ed409e83c902f037640f280fd027205a06fc0e0901ea05b40ec0dd902ca06719ac34f5027a066409c0de9076a7330adc39082c0a72f21b443a8846a72b0fd401e812b269210329c9c40307fa14f29bbd3771966329c1d08c80a72317e4953937d0f46158a9c7c5ed113e180c98a83eea71b1004363863ea6ef4ddc6d683a31b3d4e2e02287caa71318bc0118266872f0f8c1cb5387840a083c0c453858d62022430f827f138624564a28914a7074de49c0c22f041e07a29bfd37b26fb017c133537b8ce619bc44442d5847e0b529bcc22f03114dde1d683b91ca94dd64018396a6e71ac411e829925e54c264519308a6e3197c029869126df01e4463c9cb1356231a9b6c23503214b0e120866b04c5246e961891aa6d7030c156439987c60e629b4c3e310060e629b3c1a503d54d96363809f05254d8e446875d104923364668280a6c31914348535f8e0a1c0431f526d8a8a15d2140c23d01120a02931d35f24da112493148b1853622c29afc44f088649e29aecdc919b602a462244c38986124a466c9c711994d6e43a886b0fd94d664478824a6af05742b053558076103a9a9c205041e062a9a8c23d011a0a02207c649081d22c632486b107ea08f4044803b116125764d5895ca69f0814107819091cb26ac472472f8e5e1c84444534d8ca621043c4534b87ea06f496c93032693257c473c94511cd4d1e315862d101d4a9e33a92a6a68b1934335931ea68721ec43b887504b60d3c10b82baa68321ec43b825d05754cfe37783e101860aaa99ec6ef0d9e1c4a99dc89307d94ce62f6889b0c094cde323881b0db14cd60c988dea6674c7c4508888a6630ffc2fd85f908751f7e3e687df11114cbe046827e83272804491418f831e081c0c9532d823e143219ac3df0669102e01b840b00ee23164628956a6230f6c988532b806e102a994c947264f285448d5325935e4c8e50488eaa64305740c8531f8ffe1ff431f531d8d7e1c22132c24104c94a9e12092a6a63720042ea884ca6331bbc38a53178bda08b49888605262b253c4dac9b713694c4e1ef8359262308b41f8530f808a043c017530d8ff6067c1bd530b87c6202c984c6f711114c1e2fa85db0c1d4c162fb83e3101a22220f7c757023e0baa0f6c1ed040a07ba979c61f25e61b62981c2fd020604b2980c66300ae109a462ca0311894bfe07b847501094bf64aa840ca5f7037c16147ef900622223f5c7ef10da1faa97cc8a3108d4bde40c86d8a5eb25844aa440787ea101a979c9cd140226ea978c8190ed14bbe1fa840ea5db08bc0c652eb817607340ea8220a5d30e1411052e788161b64972c959139f27c44e740f383ae03cc05d52e390361da2487c22f079d22c6140890f1162255420752e18f4e059c1a552df81fa021296ec09325b925b64b68a0112a94b7604892db82ea05a411052d98c9600f420752d78eaa203417652d5820a04b2969c7a702ce1582968c2270406180c4798a1513594b3e1fd8739020a13fa471c9d711c54b36101899f141223d2965c7c50fa222223eec8010b611f2e04a80ba8db71f2c3ee88888daf1b6c30986d6a59305dc963c16b0441044604a82af0521043e088810f044127164918a0113cd23f64e288fc90a317ec38384ca909f213c4358850a543091418b92a09203056c1b381889183230448052b9a572243a962c8690e2a284c961ca1513b14b06500896c92c322c44b04007800e00043308252938b28044e252bf8d621abc8a749c79402243a4c4c15d044122ee45d8988916b22d44e352bd8d2218643b14963916a258a95dc97113e2261a489c8bf12254ae650089cc91ff280c47f52b78c9e19448d249758e621a8245fc8bf12e94ad650088fc922327c448852b38cc21a42958c9b311af278446b52af82c20594017416382c6057c01752ad82b2055c01752ab9002069c2d852a9818603aa953c06b04cd0fbe1ed83eea54b0c3c08982ea9a474a941b0835306be348a952d2a51c6a0d5469f52a586ae0d8c68c52a38872133421d52a182261d34175529f840e083c0f5529d845e056c0c8529b8c861ec43b152998482008c3178268a1171104227844b21154a5e94b92992536465a94bd29706020bcc8b8529b85ee457a94cd173252f461417d915c88130fd42045295a52a4a5c01990a2a52f40c494ac03500724082949c22d07d9) (ReplayFast.packedGroup 6 0x4ed4a0689b303f6235c07447938ad21074379c79502aa155213fc7f5032e0f742df8891044e17b44d689af12724c8c4e1837d06f607140e38827104a4c0c04486b10e76040c36a89cd138e064c47b827f05aa1e4c37988faa893056c1a554078dda501aa23c4e1099e382c70986ed288b031425f84490e29510e061944187de504c074543fa83250f69ff871291e323c4508543b833e1fec1be54398ee2211a9c2c4e3270950de03a9316a86b082410b818aa867056c1a6543180be09929edd3db0c0950be3358264a85b504c1f7542b91260fba9a5c8d911de4d2c07154298a0216b2a13c6ed0979509603a80eaa84719d421c54218fe61682a0fc4890b655036113940ca7f708bc0a081e6943b1fd450e86ef04f22764993893927f60aaaa0ec489283706c440685b28e2f21f42b147118e2e215c3885419844a505e44e83eea82b344c1ce8dfd282a388444f822d07de253c46c941718225064a0d93859c1601d49c2541b89c6506616394179bfa0e7468994151c4213ac6fe839d045a344c44f83ef129a275c71293f789ca134c9fb8e0aa82b138427484e7099e382c6088e251c2601d4114889d018a0fbc075941391b2253a955c5f90a024aaa9c2c0eb018a4e12a08c89f07dd503e3738781108d50369da940ba64a071a9e1c89f278550260c7815b06d9501e06284bca80b193c351540393ae1c52a00c6ed083a12fa9ffc95113c94ff69f8860688a7107422953fb83f60df29fcd3a701094fde709868727eb1bb438a53f38c0a4fc64da89e2a7df25e446953ed8b12183a9f5c6f505594fa6335937ca7cf03ac9b5d36b0e2923b607688d711d94f9645d895aa7c71fcc2cf53e1818a22f29efc70b058d4f7610b8190a7b7209c9ecc9c3135d4f5e9da93d5a56203aa9e1d3c307dd4f4e1f693c3929e26d43024915922a23ca9d3c05b00ba08829cfc01111b94e46326869ea70b1344709537f840626f29b8c0e90e264dae46d89e4a69707ec0e353458c964f0a99ec5b70a814cee05a802ea65f10ac2b1532b9c264c5e06280ea9287250c4dc531384ee0df2984c11f0eae0bb2981c8250c8e209a97ec64b25f94bae02292eaa5ff08f49c244c38802130a968c5ed25a14b9e1fa92e6a57b190c95e52f784824e42978c44926e14a8e120937e88170fd42055293806a04aa50ec88f2679286e32392f09433191c97b4a1787b64c5a50ac5f7274d284e1f3939e94131ffc9844a0787c24daa501c241268928061ed933a881f0fd420749f987ea4caa4f8c03d269527b635b932e93c3227c98940f3807e03ca4efc03d260526de01f92fe8223090c08843f187b60fc2155c3e105550a0e11e828284ff08f413f49ab84524aa2302c5ed0c0910861fb8420884f0fdc213433787be0cda12ac23b04a9094e11d825284a308ec12842578476095a156c3e105590aa61f082a8890b0fe4242433387be0cca1bcc3dd06f10b6611f82d885af08fc16b49a187b64a4a1f6c3db07d90fae1ed83ea87d30f6c1f4495387fe4a8a27ec03d08110fee1fd84fc88470fdc211442587ee1092214c3f7085113e61fd84f889f70fec27d45a18bde168225ec5f30979230e4a988c292a3254c4a8494392a6250a486c9531219236e4a988da840726dc1014059936e0162477c9b711dd25fe4db897e92d726dc4d048d9936e23624a2c9b712d523464a288d091932514464492b928a24aa008c9ab0021262e4d5898a811f278404749d793c2277a4bec9e112f925a64f0896892432784490490993c22422497c9f9125d26464fc8990821b282408649c39412281a4cfca09133d24ee504893a922f282448b48fb942a23ea45eca151179267650a899c931f28544c74979942a25e249cca15127124c650a89309383275c4f649a793ae269a4cdc9d7133526964f889a492e327c44b849999406266247bca0111ed22be50088ae930728044c14869943a21a24dfca1710d126f650d88689377286443448fb942621a230fc9bf0c3d23e64de861e91ef26ec30f48f39386187a46ec9c10c3d080e47c8202919723dc10148c391f6080a45ec8f30405043646e810c811f232c047405991860162008c8bd002122e645c8010916f22dc00848b391660042457c8af002123ae11385ed0c0a26bc50488eb032e071450387f5104a26b450a893905fa0dea9e8c4c109250dde1ee837686f70f741bd437d87ba0df22cfc5ef0b3d15562f88554897717cc25d44bf8be612fa241c3f90905121e1fc848689030fe424044ff87f613fa301c5ed0c0517fe2f685fe8c0317b430053bd84864ef29d6c22d27594e861f193a08fbb17dc3ee537d84824df29abc5f926ad4e36121938ca6eb0f8c9ba53b584564ce2988c89f26214d4635b9350a683035c9a0532d8eae4cb296cc3f525b14c1e1199306a5af091496b530d87ba4c32980c3f726014aae2ea92aa85770f9c15d44cb8bf6132a146c24305190a461218290851f090c14745ad8bee16b2249c40109254a9612292a486930f941a4434d87ca0d321a7c3e5069d0e6e1f1839a872b0f8c1ca439387c60e4a133c24104cd098e120826284d30904134429384860a4a173c24505cd0bae12282ea8a1b100c28642618482098221cc3ff087115962fc85648ac717e42b145618bf215821a3c3e5068d0d2e1f2834a85df091417742e9848a0ba2176c24505d9)) (q (ReplayFast.packedGroup 6 0x25414a5585811202baac1c6b111ed55eeabd8f66ab032394096557d8d6e1212949c10305fa55f49dd9292aafb190c17e957caaff22ec4b3557d8e7655a2134c3e507ce19d40358268aaf70f941f392c2aaf31a6c3f2557787ce1cb407c82c4aaeb37f40e255738cbe1082ab8c061087155be04686b7090d55b60f183d4aad7257497755698f5e1d9aab3c3b11b2d55961f183e52ac7047c3ab82eeaac320441ea555f87c60f9caa6555d82564eec3b3555b83ba0f3aaacc74d05d1555e1d18df2aaab0224058555386e20b5aaa8c44d0819553e6448c87074a3252aa6c0950519552e224865f00a6109aaa4c7e70a521fb2aa3c74502160feaaa2c14107a5550e39d8766aa834ac4a86553f86d654f60a3818caa770f941f3953980be0982a9bc3b7140154d61ee87f511f554ce44e9441845251023a8c7550ea154c63fa8826aa5f1dc43c0935eaa5b08dc0ae860f10da158aa94c78f0ada1ee2a50c679294211e2a59c5e5193e54a46f58785296552160649484aa5722ec30f55298bca327c1df8d96aa4f05740c554b39cae0f146cb547583f603aa2d0c9b512d618140f885a0932716e43f98891044e51d41e194b292fb02dc11881ea90af03144c9898f12fa26b425f88572a195496028803700f223142045523836220342d8552191421de43f4551f91521fa2a8ec5db11525442a8dc07f00f600baa8cd41307e1545e0cb87f506f554563d2834eaa2722442dc8604aa2308cc307550f913e54326f8c22b1be154361158606aa171e540aa8336a8df0f1413c946eaa1316fc0e35507926a24f2415d3d9105554163768712a61f0254121930ea817089c0cc85bb2816180aa81c6831ad1429e0df81c1214d372ea818dcb0b76320aa81c5b90b7e31ea9fac68527e95406a8095030ad63aec2dc8ec6aa0732e42df8eb4aa0315bc2b48ee30b723bbaa7fc1670ac953f63f993daa9f71e3c3de54f98342079208cc11d02320882a7bc4750d4953d60d283c703c953ce1f181a5044153c60d28398a9df1fd477c54ed834e12342d954ab82aa52aaa75c3a104f250eaa74c2f129724a5aa72c37d29ca0fbaa73c37d29cb24ec4a454e38d7a0a4270fc3cb1c3d50461169410a9c31fec0cf893906f9537e0d293749c170d4c60d46a791f6382a352c6a50c421a9aa6ec0c50446536ea3a94d9a56203a2a6bc135028a00ba709ce1301d1535601f80baa9a714042b048ed844623b40e154c7a98e06ac17354d18ca61e22a67c05104a9531e0f794c705d153363628292a997089ca3a54c98fe6209aa4dd49b0389531e3aa85b0a98b21d496b834aa98725f44d954c1868e1e8417654bf834204e40f354bd85964c32a5dc2cb06f552e608982e6a96f059c2b154b582ba158aa59d3d9104952c620b804aa95f143429f53db91224f6aa54d4a90a0221d42d854ad880610042d7549984f24cfca4c837ca8b306940f4533b8bca083c0ac815727f6516499d54ab8f2a0cd2a54c5010b5e158424792aea94f26b430254a5891e06bc2d95371911e088c36780a926e1511ea23897aa94706ac11054a180de03aaa4fc57d0ac5527647881c6a93723bc4a0549992762472a4bc045017523ae2df88eaa92b057499754938a024b4aa48c90704e5523e468895e916f25c445b548d916a255aa36c041274e00baa0fc3b91c415056400941ea7ef25ac0cc87f3040615242cf53e7a646071a9b3c15b0319389e4cf89ae9c4b504c9884e2187de071c6fec8ef129d37c606280e899270964171802e982330442758c1109d2324a689c1971a2537a648d87129b1706840d1802e99273884649822d1bf9324e6498e209a270ec4a364c939822389444d94151bd2324c11880b71a2637f46c593f71c4e27949b389511be20e84a084de99822389444d8d131bfa362c9fb83b913ca2544a084c119bd2139c6084e1391ae232a705c9d90e2530467128c11113a37f2608cc111c1608a46fe4e0b982237a42678e13018a389437684e11c16344c9c2c68700ea4f9a70fc1a526d137a61638c111c4208ac70f8dfd1a26227c9c288d71366253430389e107e2159c6f4835102b608bc0a0818c92db25b4206548b8a6a12caa40c6ef018626b44d9932711ae275c99f948101d1522643688751099275646889d49c4f16dc2f493c30776389aa43c79f1111521637a84bc8ea31d4444454838dea0aaaa40c29b0e2551fe9e884b2a8fb253c4da8606a8f700ec058547990160e62a15c5010b6221d42b0540d877a50aa13fc3b104fd4cae06180e89c3f30446498e1f265637f270fcc931a2630441118e21281a389c16387330e5a4e1470f88d71366181444f8dfca8ef21f415d540d844616fca3a89b311ae4e147128d8b078a5032a3ac5bf28e7224430253199366275c46b89ad264e030c3779319140e09bc075532b89ce3894111889d2656505c1dc8d8aa8e30ef4a264e1fa82a16dc2dd884d1002387aa37c19728db1fd41be49898bf22622a35c3ef104e51a64e18948a8cf04f4098802ea8cb09e41be54639376511e4c88554a65725344eb894f12fe23642679447265551860a0818ea8bf08b49e1545d845a0e749e153fda7fa1c4aa2dc6cb0965516605c814b03cd50fe44e943ea8af4ac43035455a64e234aa29c2170311514611b860ea89f032425f544d844a16fc9e1544b901a16d2a06c2270152) (q (ReplayFast.packedGroup 6 0x180aa11c06b2845554e1e49374a9ff229c3f647ef91461fba99ac1030e760bf4095933505ad533e32284f30e16101c803d48d0d1d3eb622586450f6e09b43484fa78c8655a27d0c36f05253e6e3b387ab0d450a5604582949f2b24ec1bd4f8fa0860bf48184f898c3613fa7bec669086d233e47188ce9ef318cc1494f6f86fe4d927b5c8010b593d163d7868a9e5b0a44737c62b04c938de0c28173044138861bf82ec9bc3022c6f044258cbe112402984249bc31abc2424dd58cc2533a651c8ff1165307e19c82ea92531e0c42449278f4e53fa488d3e525dd23b603089b690f722641f683710f7909ee13e827b049708ec125824d273d20fe1128e208c2f042c3a284fe89630e946bf437192a227fa18ec6171ede3df479684b112520c7441f8f451ef20be410e83e307ca0f9caaf8f6b06e237544768de0907f185c7be8f2d096224a47bc8f731ede21ec43983e512220bec7d6883f07560dc4165839f1ed638dc60f8533109920fe7bc82fb1f5a05fc43d83e310e6082c10985210a663e3c2d88f9b0c1e05047378927109a20fc72883b5194539be1f183b70786327a493ce6f1ce616ec654491187c624a47bc86171ede3df479684b1063a557c7b5837107ca378410e83e71baa23b61248d04863b3dbc7ca8f45063a3e82250c9c113a10c767b9831d1f5a1cec32582f11ef21284002810b1f1e23b440e851b1f3512861b8873b05ae249c0c9891113ce1da4408881b103a3e9c7cd81df200e4d442508f889f2b0bc47bc8f6f0416084c0918103007a0c9c7ca81b503d2049446f81930a32557c7c78f6b0e8a554aab5c8990f7a55964ff895107e1556e44c83f09f2b3de4aaf8f6b06e23e543c2900787c6401c65483bb193d401e1f183b9078a395a7cac3e318e2365c3c289eb877a368241fc83f09423e6c2cc8f889253185c7b78f7d09623dcc79683e3125227acaad8f4493d724a40818f9513de401c7d6873b05fa27aa803c03d02060f8c1e883cf200e06d4a59c95f2577239c0934f95807a0f8c472895d1f2a3eb41e890079082103c7d34f9587c6277c0da83ce92530f8c178831906363d147d68103007a1cec4f589ef11ca04b40da892907a927ae325803d07c61da440883d5036a232e465812c92533eb439d864b007a0bc440888ed8ed255ac4f744b19ede08741968f2d11da1854324864b1f4e3eb460f8f6b125227ac7a285211f1e042c2584c858b3213fa4f5c103007a04ac99a82d492530bd44948f4491db3dbc8038f2d1e8a23b4494c3e305e20bccaad8f7891db3d141a88873110223b40858f8f0a423eb428a8f950fd21ecc0a38c1091db3d1410e832d1e5a03e495d89eb1f1e00dc3a282d51252262c27f83e307ca051c6f08de3181605040cf8c85074623b24f5c21d065a4aec4f58f8ea577087419685211f5a1cec16a819313ce1d9c3d985151f29401e7b78103007a0bd478ac12b1197238c4ad92ee811f023c46549eb8e8a0b54ab589288c2f185c7be8f2d1e2a0bc44f58fad062e0c547a290072aee3d147bc955f1ed63e9c3588299007a0f8c977895f12b2239c4e7812d0db206fc1de83b129663e6a7d0d55f1ed527ae7be86171e5a3c544f595911e8a00f41f183e505de040417892d91f07257c72cc8e7025527aeab28f8f0e7218cc72c8f6b13d63e9c7c184b1896212847cd8f89011a1adc2cc84ff2576121a7c1c9eb1f4e55947c7873905e20014acb8f4506263de4977895b13821da440e84b11f3527ae3198e591ed61ac4ab28f8f0e720bc47c18f4506263de440d82990ed227ac4e793369f0755947c7873905e23e0c4f7876910220f8c40d88191ef255b47cd4f15aaca0f8c1f282e729720ba4080874d1e2a0f8c1e781e30a7d3c567d68f8f1efa3d1410582131ef20c147d08f151f4e12c47cd81e9103a06fc64a4fa190f621cc42484b110953c5601e83e3060a206c78a8df31bfe27bc1d195809f07257496c46178c2e192c7be4617aaca0f8c1f28f7d1f5a1d3417782e9062e04047c78f45007a191432486150c2e087411d83e307ca1d3417782e9003e0bc47d08f2d1f4e307c7b5812b11be260c1fd854309423e2404688af00a2015c7848f830cd2119c21c53298d621b52971d2ef25ca1b52803c101200d3d9e2f883fa9e2b1ce49714e5987c60f9cac34e2b8e621a726ecc7b10ecd307e1f183e70d7a561a50cc93511a90b4e3588a18852b1664243421d9ece54ec14a821d1e1200cc7964295ab260874acc84a71ef909a632f868e843b3c547be84a507c60f9c7b383e504c618ac130801d052a3c547b5804d2af63e841348f831efa54ec7848449094e3cb4044958b1ede08fc1fb8659110a08747d386410d620a6c24a84cb2b3e1c2c27184eb09ce1b5460f82d31399307e1f183e507ce307c6948e4d1c56376472e8e590dea281c99489e085a722bc16988f69e2b55ec7d083e71ece0f9413182610cb2013432282692a763c542068957116a3c24ace8f732b3e1c2c34587ab06da0bc4ac7559f87ce0b02acec95f119209c403c559b820a04aaaccc0371e11401e08283e307ca5594177874d200d565e08181051ede55947c7559592c225542064f158882113c78a5593aa763d9aac8c3e307ca044c177558fab163dbc0a393bf1e8956363198788ab170f8c1f283e704c2007c177862d04c556260298078ab0f) (ReplayFast.packedGroup 6 0x3da41fb85eb272a049c03b82f10446031478095f91ee208fc3a28617115e23dc36c847d0332023aac4c1871e19533e7b494cf1eee09c4786803f00be03d42c68084a99f4cb4220864526ba17d42fd852d1e9200f4206895f119203e4a6784732b123c327c4c5991f120a52b01c6af001d529e45e94a6ac03009400b80ba99a316f466855ff80021032a95d52b07f557f61578398abf7104465c55f986720db2afbc8410dd157d623095e4abe703d40ee94969f43064c11f88f705ae1aa47d055f1807e03d404255ef8a1a14f2af6c77907b157ae4e786d2abd31cb416155e783ba3f8aaf2c5f90bf65442ad3c5f90bee1edcac1c5451dc5523616984ad1e614b9e27282c69e9f3d6cac08f4e9dfb11142208fd89def1abc47b4ce592c24c0236cc23d0c82560a32dcef719c90b4e32d84991e923eac32d95bf1f4a3db424b8f9f0db23e0428f8f931dfa3e6416985351f610b4e32087af0e720b4c25090129dfb3e94adf8f6d092e3e7c36c852b1f011b66358829b011219041fa803b1dfa3ec49738f990a2a3e4c9aa88b112aa257c4ac836f130623444e7831701621b647b885bd0c2d4b9e77e8fb100761ac414d80890c82112c973840d116225544af836f1306234418b80b11ee216f430b93618a423e4a80ad48d26c1404e40c87629dfb0fd416992e526a93bde77b85bb1df93f36a46840c9f774bbca4780b08cb7196c7a4851b1f4a3f3480a8fab0c82569c7c686af2bca14c42938fb11f023eec7cc844b25ce206c8098f7aabcb196caf1c5331e915716ae28f86abbf113c4fc55d38a623e02ae1c95b133649b280acfcd1f563d2432d8531053a0a6c7d286410cb63d24ad38fa51ef63db4809c1e10a363e4c7c085330bc64bbc7d88fe312b6404c39c8f77138240543b355a78a6200ec7c0501585e20bdc1eb837f1ee1404e3d790098a4e3e627f1c31907b13f36254865a9f8f1af41494fbb8bf217ec7c08fb11f263e347b683f50c8a00ec39c92ef047a1adc4aa88f70cc2197c7e34f03845a227c1f893152759332ea47840c978702a46dd465b8cb63d22409ccc10b763b0232dd5d31f3e204c7f18fbb0a56147c7d2887110fe1f9432d851f17861664781841119953c0e22884451e3a57147f24bc38bea17e42fb8ef31dc610442b48cca8cb717ac2fb8f03202a3ffc2cc8bc32012196a7ddcf9f2ba6204c7f1851f1f4a14ac7e686430f5e3ffc39c8fa52b4e3eec3309012ab4f197c809c00f20131abc25290129f9b17d42fc85f7202a40242cc8fcd2b863b7aa31c4111d6d3f362fc85f70ad615bc2088eac9f973f343d887af1f953f3680a87b71f993f8e7d28ffd2b4e3f8c3d79462ab4f21c443f852b0fc93f8e7d28fe328c714ac7fa4fe38822332c22884451e3657147f14ccb8bea17dc75d8ec10b76050466048139996204c28a8f929027204c7c654578bf217ecad34813aba6204c7d848bf818a08ac40ad45701d5204e665817d1f3e332c7c08fa50b3217dc40a8f0d089e204c2c78eba902b163466548138f6219760bf8f76801f16641fc829512e622fc45d88dd001e13fa32dc5990e72190c1fc829512e622fc4e088bb11ba1d8c27c84ff0cb6197432f8813102a054ca3148b987f2575408588b899973e0443f95d310e21f947cf8fa51f62332c3d78f98999700ec32292ef12ae22d49ae8cca9f7717e42fd8fbb275e3f9aac5c17b08f14d76330865f265b17e42fd8fc79ed24ebc7c34ccb807619141fa80a30bf208542fb958b1ffa405422592ef12aa4b04aef853708064cb47e3823f11ee332c75d84e527f64d72665c5f50bf611f476d85bb0282332aaf0c5f90bee563aaefc5f90bee186c39a82952b1e4022ac5c03b0c8a4bbc4ad89c12b1614daaeec11305d9562e32285f90bee045428687350c6618943b18811103219147d58f990896562aaedc0fd09e5576635e86e8aba7574c7a455d78b1613caaeac5990c2d574e7cf8fa50a6a1484ae98f6d1f1a3e0435b864500764bbc4aa92c12ba90c5e3a68113062e0bb2aeac2951f25574e290853501463e9410682150bee3e047cf8f931f1a191401d92ef0b32022c4aa895f12b6260c46889a70c2e3dc43a68113062e0bb41bf81eb1ef6070405885c50782323aae8c29b2aaa523c20755cf8f7257364fb89baa777186c24352d58e8a0fea667c73927764b52663c599198e333c20e8cba917322ec45c55cb8ace14f2ae4d02d0f81571e3578987117625c44ad84870006103a998c061266157162fc85fb00c2116c21a55c3882215b475b556186de5582169c29b05a55706319850cab7f17dc2fd937f813e1b1c24945518e9a0bb225bc5530aa212e425b937eab7b007405d55bb93821d8aadcc72d0dd156de2fc85f72b0156d62fc85f70bf610cc21a862b003a124aad9c37f079d56c63c2884aab5f04ac9ddd3bb0ed156b60a681e8ab57086c10685310a460632a41c0c9290556a6ac0853eab4f1194a8855a5844e4fc430255a38ae626664cc8956ab43227437682292b3f565c1f8559d91364ed49f8d3f10e29566644e83eaab2f500c4a65593845a227c3f985b9076e54dca348824ab2315b42b78d5cab1f0454286558b8d16561e38586e8ab03100c996551180c210d22f0c8a50bc25442abdc083058d55de40681b1073151ae44987f328d555b635792e38c924b8aab4c7bd205a)))) (q (q (ReplayFast.packedGroup 6 0x44842209126ad77083c1a756b9859258c2b5bc3b32ced4f4e44f93d2ad6b270c4fa56b39136181a386c6830e195ac62c485d90c1d498e0ff84bea127498c849519fa39a113c8cf56af889e11248cc470d8ade226c3868606ad5b1e1c32b56ab8f0e105432b496992d21152b54c3b52cb95a9e3318428ad4b059c1a656a38bae4fb293ed09f24e2110c93e56a187962132072d2b101c95a0e08d9682940308941de8a00933f267c4a4569f8bca4feab4ec495094616caa4ec199293a5322b4dc7e30d49072e1bf8324839307240f881ca925321dc4378928ad331404a9156978b7e532c99281ca91d7224447556958bca12cab49c37f07a95a4660a83571819348669e835b1a41486603382669c430c54710506fa45241bc2279218a1e30bf4878568fa36643ec17e9162acf7024cb3d568d912e5952b45c5d1108d5a260d8839aad0f01ac132433d80ce0cf2b42c77707b13e3e7c79056a1430fb484dc3710f81424e84d908b2101422684990a108824222b41c38105d9596e6b4965b1a795a062e585010a6d59fe446875d0f7959f602f805d069d56f600995bcacd759ac6ca83531b5959ee0e780baacf34b94207433d867a099ab38d6712cf2412421f904aacf3111c2269198acef08b4b2d5675929624d4a8556738afe52d2b38d04f233a110c8d5566d99e659b4678496992d227eab37c385052559b620e8cf4a60f1624983566b86ae0d846c75669845a5952b33c2272ca9599620e8554acc708b42b7965aacc3044c175565f8892113c934565da75a4c544d0565b913e51f44d055d78b0e575ab2cc1190a19595e0a38328acab15bcae4d5c90c0d594e3c887c088cf119c0308f7c918b23144fc502da05a181aae6d5cd0f8159464fb89dc8e1b26cc4eb870c9b4359441db839f1b4159466cb83ab1b5d593e6778cff074a33b2b26cd41075e349ab25c061086d401e803840cac9335041e28c58ac8f040c770564599fe31441de8ceeac87007414852fd87ea4bf245cc23f1171324e1228c92a5ff0a6c97f44c38d7e130a6ecc6431bb1404e3239012aa7700f497754fd8b7253f2a84c2272a114cee103933a943b0ebc50e54438452510a475c3ab11d54a8ea9d92a2ac83192420356278cca589ab0fc11b2c3d3ffe2dd8ffeac7f03d4a6a55f78ca657da047c645011d1fbe1f187ee9f5b19847d6563d80764bbaa9fc58f2a7d503e2f1940ea78708ac9e1563b877250626eac26f1ba954b62bf952caa2f0ec4a8b54ed8ba653b2a06c225281950562e894149427202c509535587ea4d524f6c23d13d9268644f89a0aa3b161ca8e563987a20f64b1bc1a50735577e32295deaaa3192caa854b78f4e52dab1ac64f0fae11dc9ce56338cca199c44456318f220cd2942c605298612fa940d28125121664942562f834e16c29e7c22f279d58b61819056ac5701a421a5629841e081c0f356278d72193431f56258cda10dab11c065044112ee06284baac43440417c9168a78b4dec13381592789587e10a82132c3b1d441764ff58ad63fd22e2c5992baa1714b0dc9a5130d58661cf83a31921585e1658308a88b1bb4062894f129a23644bf89d7288a03aab0ac6ff0c7d507e113889f283d285e44f8a16ac271b3c4478712ac1b031437684beac17025414955fb90de21dc423551b91421f92a51c235142a546c2fb94a2ab4f1dfc3f5552b8dda56727ffc1991ffd4b5611381c4a01b08aca894fff844e071a7fac89729f53f164a893109e7b3ff4adf8fc09dc31cec16a4cc78bea17dc75b8cbb0b7e3af2642c2fd1ee1023e22093cc80ab4cb410682150cf2023c02a851d190a3b8479e8fff05a6048c29781e70cf20b4c80681bd0bf217dc2fd8411092a331c7fa4ee180aa14bc7cf932d088a321402a8ee10a8a16dc2fc820d042a3f14afd853503cd3f162a285f50bf217dc2088ead0b763aba770c0550a3a3e4a642c4a700a9309e0828c8480ab023c7cc867900aa0b4c7988c270cf201547a48521265a52347c0864526ba126c1fb8f711f263eac7c6823f0a8a1d1408586af2a55356e4c183fa984f19e402a82d31e6201547a48f6925420ce47bb932d0cf2023c02a8f490a423da4950833909363e6443f88710fda3e4c7c695a70b3221862998f9e80ab0154b06461786220baa02ac0551ed2582c02f8f81011e4cb477e8645007a10344ab88b512aa260c091935d043617d410685fb01fa13cc042818d0e16005c34596110f56185c4308f711f26151496a4861820a040c7e24055ac1601bc7c0808f265a3bf4322803d081a256c4cd895f11ce25544b080fd00aa15144308f93036a1464b08802529aa581a430c127020258447c947b58b3e218445e4055a65a4d742fc85f7084e15d42b9800b00aa1ed43db8127044e309c2dd84e31ab61a147704c278bf2285c30289b311ae03ac61356118bf217dcb07c74b0a1958360478f98ac17048c0479609841a086c0c555898e9a1e22047c08f0a523e02047d589011e4cb422086450a5a3d2401e8105081a257c4738525024e581e79881bd1f3d581632986bd2bed023e04795898a263e4a047c08f299f12b47d5540b912e502a047d4cf0a5a3d243ed80a3011e562230bc3112bf1154e09681bf9f3e06fc7bd447d9ee20be47bd408fa65a4d7401e84410c8a10344aa896100a6109c2a9842512be23244738983020a) (q (ReplayFast.packedGroup 6 0x5e1c63157d9af0e50fc69d57d7a0ae4124810903113e2410abead1d5234244144f8916cafa7408414b9040a73f015c9cf57d1a17e09bc85457cfa39a09bc89e57cda55a4e8abe5c1050c964e52be4c64b23a95f1e8dc826f226d5f168a0826f23a55f0e1b2835d1b1d40febe09053207e09b482257c1af8209c4135913eaf8344bc1379180af7f192432291d28cdf19bc13257bd86321502bddc03726895ee6029840aaf6f1cec3b457b5a08e464c1379130af673afcb3b8e7eaf6334d46a5943f18b524a6332864d0d411dce43b886f109224a43b9939aaf370e8cbcd4d219a4235bab92cd4d1a9215ac6a25591ab225c92bd7cd352cee3522387ce7d1d823afc65e82250d0a1c3abd6c77b2a355eae15b82c0a63b455c137912a8993132498e57a9a55a0642bd3c03d26895e96859844321695e7ebcf8cb0af4721dc437970f8f0a5c3abced79d1956368c1d68e4caf43226c9f85597913a565ca0c579f9ca60eb46d4579daf3a0ee41d18d98af3b31d41d08ca0af37065c41f5799844a5d9abcbc147270d5dde44c977707e15e56b59868327e15e4e3418714af2306642dd92d48eb321dc43e8758af1f22741f857358f1e5cd2bc6c791066544861e6887710de4482bc5d47d26215e2622190e6af0f226c9fe5785845a5e0e44f8607262a5042b68d6d1194a0e8463e578190de21f4b88c77b0fcd1c3e44e870f27fe505ab68c3b9074636729bad3a12e224dd2739c89d0e25344e68983a5077a3292689ce7307463382413c7f5032e5b444134943a996250c6894ca7af020e941de8ca6af03339c1d18e74aecb21f4bb256fb8f8615f4b7d48b3916a22ca816c8970ad640b47fa577f97be30babbec2eb0c724ab2bbdc20f042e02849565779ac6207e41bd53d9834e4fea9b1d3d926c55dde1b887beaeeb30bc1e18c0c84ab015c12a5773829a5c025efcbdf17c20ec460e4f959f2a24cabb8c579265d5dbe3b98326aedb0ea41d58cb4aebb2264bae4bdf874a0ef45ef576b8eba223411483612a6e53ee1b894faad4708dcb514e518fe63942b48c3612e3132be2dc8caeab9308b430340e581ca1812a4ac8970f1e15acae44e0b8b065252605cc0b2d2230b2605ce0b06c20d6c6054e0b9c163042bb4c13f26f15d9e3c8835b21415a9e02b96a6acd308acb464c13913259a25eecc13076e0ef45ee4c1397d20ed46095765898a59cabb1c2252ec557be2e595eeaec70ed48505761822a14dabafd309062e14e2a1cc87710de50e2baec88d1d39486e90d922508824852badc3a91c995d6644c83ecaeaf32c472983b11d395d561d28ca0887719b421d5753a20e0bf48b757518e9a0baaba7c89711323a62ba6c5bb1d29428644c90a0ae9703340364e059c1a381c2dc8e04ae935d24225845120e15d2691a844d20f15d1e1e18ea0a0eb4954918844f20e95d163368432847308e43074e97996a16ec74b5277a356413c22491c6a13349dc944844921315d0e1cf83b5076e32a2ba0d4ab0596394ab9ed73d2e775cecba0856b17255cf6b9e8bccae8315bcb9d573f86c238f2669c56919a55cf65dc856917455cee5db856d17395ce62b7856b1cf15cde4498efeae6b1e4472157338f0257eab98c3b5076e339a937d27b088649bab97cb7114e60ed459356d58126024411052e9910a220c14796d525d15cb608d838105cd5cae0328436a4c71e3c20e92630aa95ca63608290ae4f0b2ca5557259ad615a46af4eed81360882762c58329693ac67588eed0ad23b12758c56f0ad63ac2b8bd2ad2e2e00bab91c40307fa14dab90c5cb0b595c7e0a7834e91e31fcc2de819911e14b462dd819925a14c962df93252a110a3e360828e86ef089c0cb96b312860dda3acc7730eb155e656b8ad50c7d162e437887d0b1655e2a61c41d2986181ab8ec6650d41530ea61944eae37008421b56e3846e13b437c86fb10de21f42bf96732dc6183ab8cc225076a0fb2b8bc13303115bbe1b396eead530d84b54571593864d8a478c1c511e24d8a890c78522415c4eb898c6d074635f2b89c3b5073e31c2b88c1ad05215c3e2f18846ae0f5c1c1a7570d8a061582b85c6e5108d5c262088540ae0f083c1cd57058d721ba2b81c1a5078e0b6c1cb57018bca07b2b7fc87710de178c42556fd8cca1a7aa4dd5170762065ca4d56158e0658523e1c57d0f855bee576863eadf30f0c63956f782aa59920b2c5610aba059421b4aed88060ffc2ae4aeb95d62bb431f4ae595c62b9431f42dd85ba0d2ab7ac97f28015bce1ad9652ade3056c1b4936caddf0b74a2456ed860a472ab75c2fd22d15ba63fd819f0b3d370eb748dcf0ad2370ab74c56f0ada3702b73d1af08864682b72c6830d1233ea3e1c50326ad1efe3e188550f7d5b8e43e964b08664d5c28d9526adc30d7ca9b56df82ba16142b156dd834e079ab6dc22717c15b662e885b2a93f0574a4f56d782ba15f4a6956678f22225cb3356d581320a42a23c0c902aa511ab69c7f303322094b68c8f103895b3e1dd967686f31fd41bc5447883a1e54a2356cd926a0cd2b65c3bd18f911563448454ad93225c30356c7804a007c06e56c585b64b82b61c167069d5b06b5f968f08923e3a415c5bf29960f0c41553a5a74a1812992d3250c055afe88291d505fa45b2b5ec2050b61511ea2384bea24f16fc1de965ca243179c425511da23a) (ReplayFast.packedGroup 6 0x17c408284fab0ab120cc29d2c113456146029842285ab1d1416a584d80f64db2c25c6af090d5b9e2c29812922b08f448a53d3845a4f4a8fac3e50f3a22228f9c06b309943ae1e6884ea1cb1a5c349863ea0b747cc8fa844920b5438687090e5088243aa667c1bd199d5abec2596af2dcd613e0c3817f2d81613633a8436b097414c8248441209561263d18562ad1f3e3c223968ea99b0e1ca665847a1f20bf48b058458ea20ba2666c41d19991d3e3a9874f1111610e3cf88890ea615923a4c66b04cd1d1e3a48747111153ee114889929f60fc2c20c223078a02a40e3583f90060e6ac1ec229284b0eec1f7414b8452509209cc13902964ecac1dc22907420fbac1cc58f2a414fae06493eab06f0ef4bc8578b913e5e2ac1ac94f136a5432c19d32312920fa2c18c89d2f1708b4bc5582f8f321e5c31f582d8d7a582ac0fc229303d60ae1b586a4b0530da4a1958278f3615ec3f258258d3653fac0fd51901d51a5634a981eb04721d42c094e4b043226ca865565912e0d84ab28ff4b03f1a6498f581d9142211ac0dc4612fd960664318714b02f428c17e90aca1e343c48a258158eda546a18ec1e701460c72c09c79b0ac560466d183651b6d603e2199745301b19c4444580ba6a6079a007c739001d5fe62b697f8a8cf22a42c9860e827b04f409883e7276608840d19466b0131a0c688580784820aeac02d365057551dea3b834eb007139cc00c4e9058d583e2a0960f0a715ffe0328434923708a41f742ad8dde0ab448d9793912a5e4abfcc6ed112a1a0c38a89dd13c62644bfc57fdaa3203a2bfdc15b03115fe64bf9262adeb5bd44f157f78d061f02b8dc6312e355fd6bf98d811b460edc6dc57f3afe237d41dd8e0cafe30ecc1e08e82afdf1bb49ff56658f1e15b4b32542da85a03b256bc14103d12b5656a8ad7005d5df6310862b0dd15946b2887149afb09140ab815b2ef912c66be84b11b195fb60308084a137426c1f857eb8d761ba2bf4c5e7109d5e5644a9794afcf1e1442754e58ef2546aa3ec899045a4c442b7947ca82f1a5c349931e923b0e8413c889d0dde247415581f503f6539248ec91d264e24ec4a3837d03e2505aa1ec0551f4904be44e943d07d504a609780050251569644d95a4a40f0414081920698af0e9462b57e187fe5f82babcc591a820ec46934d139a265d5abf2ccb11d3a16f474957a39ada16f463157a19d8639f41de8cbcaebb225cbae570d8f3e5c32ba7c8952e9d0b763d082dcad6308dcb58544f8dea513aaa8c0372aa15bbe3d096ee8f871e7c3e156a58f4e5a92b43c6752d0d53b640494eca9bf0f2ca6f44b78be612da9fbc5ef27ed52a6a5694a8ae4b1c1c37d82c0ac4b5e84b594929af4624a41ae83651c593ae62f18785028e150271ed5912e4924a671e83591d01131626296248e331c644944cbf8d0a1a2475f8eb90b7632fabf1d1c704da44eabf0c66d0c7d5f7e136913cafbb42ac8ca514ba1660a6c8a557d984e6241c4a550abafb20a7414c90aaafb3448485857d7913e34fa337c05f0cdd5f5610785b0847303f411c49a5934a2562be7c09d0b5206ca672cce512a95f168548297225508e639182388e1f1c3c8e457bd8eb21c2280fd01f03825f42695c199032e34aabd2d7a52f670d641b28e48af633a3c2b68e9a93db5f3c82849158d6e24544f653f391364fcc38957a39a6a35341ad8d1aa3cb1abc35891e48eb31c343ac931c847308e4bd157ad9b46285c6da502f9a6a285c6a45023a05e09b481157ab828e063abcfccef19fa0d6c67556d1a30641541359140a2430a6c14e91488eb30a6cbe8470d8e1a4082387d153053642ea386c29b20811c26be29054847308e43ac430fa0c64764137920e84730c3c43e84e512521c3cbd6886f108a08e438697ab0e1208d4990903f2b211c2643e84e512521c3c38684a50d72424c1ff84c52e8a589438486e7004201a4b86935e8e1b0f341ce830f09ca24a436586eb2f625eac81f430f8e1e21bc18785d904710c3e43e84e512521c3cbd69121061d1c2633684c50e110c3e38784e512521c34bd9830f26ee5e7434491c70ade56c6b68979e861f56c4387887705820acc9d08399061e4d4a83ad74920e95ecead8870d09ca24a4bd597b4ab63129438797b28e1b12941a8870f09ca24a436586eb2f6656c4b7f9781233e5ef43868cfd18ce0ee469f57bd9a7a31941dc8cfaab631bacbd897492b615ece42288412f7956c637595b0af0334ec63183b919f11c3e387875990ee21bc3ac56ff9a6a33c41dc8c5a8e1f13a438753ffa7fe505ab2dd025089e4332387c3cd073a1394494870f2f025eac2b386cb2cb640fcb7f57a59d360d7471856ff8dd621f4b7f97d92866467cbc3cd3b1a3e0d6c6b5519f845a467ab7fd4331a41596e36584e51252159cbd5870f079a0e74375903f2b63596cad88d3b044a318aad8d677233f089c62c4759895256c2387c70f0f0a5bfa387c4e512521ae407c884510820c3418c86e705821c1438387590e1e12948cf97a4acb75f64b2d470f89ca159c1ce83cd09d20d4436597af06a20dacbd986eb0e1e5e1cb3b822719551d661ff9625086600842ab87590c7d40ae8158441205d5e96beb9050a33f5e948cf96af2fa949fe227844324fd5e1e37597870e1d4ffe9ff8e72aafb0234abe57dba2960a5c85957d9afb2))) (q (ReplayFast.packedGroup 6 0x64b6c9685bd0b7e2efac96ca810b7229f2c95c15d0abd2bb63cd8aecb2530ffc20187910f1e2cec4938b76b24f26cc46b8df0b24b053429f5923b2122de2c90c5e514e1647e14e8df0b22f100c2b78569171263745bb46cd8d9a644e2718b7100460ff400d83ff0e62644604296aeaf2b05343c452ff97122a962b797948b070ffc201815d0b06157a42bc23728cd1b36552990d16ea2e1451d9911171a1b3442b98031701250e2708b708e6f236407346cd947601d45b884e1147601d45b89911171a2e14c868b75018a0a8c1fe83ff170208ac3668b792a2616e42c689b32a56235ca5046cd84561bb41fe84010d9a642453894dd0b7e028ca2d93f28d9b100c200944b16aa1fd4115888f0dda17cc1f985b70ba618149f9952b14e226b44d786cd0cf653741d889432a6a270c97f873726b1644620084033222645c5bc5911b2222e1451d990d16ea0ff41ff991300ea2dc4c8e8b810b1a11e433c98bb2a5616dcc8d591d914a5ac2c89cb85321a2dd437680c5323a2e044529913284e260446d80eb04464c1c5385913970a189c31784030bba13845b886a10d0e42742cc9096b2232e1451d990d16ea1bb40628023003601bc0429913171a6444c8ec22b113603ac46b88d91366278cc1093b50e2a159c2db86851712646e3bc9722b23310042019917900217442d659158ba66422c89c06f170a6434c898b74b21b1c1cc86591390ae64462708b80b21f2d543f9944b16f1215e062822b01d6235c4d993b5201a532c2db8b79321229c23c9c41d0f2615a442b590d87fe100406d84cab2170ff420084b2a62b227ca879315307564260d394aca4cb112493254559be25154a41485181b62142ad6c22f2b59641e2a8930902361f72c82c36926cd072e0e58328b20708bca795743877a5db2aabd76d2e86555ab6ec22f2db96406c80910905f643cac80c2f9060a45c2c7fc34d2ae319c43d39570b1fb316c4758d28b1f7089c2dd93a4b1f315f49ab53db8b7e089c9ed58f7813a124ac7ac6710f3655c2c23d847234952a62e594a88d771ae435d8888b1e7449c5ec58f18f3a5482ac6c6232b195efe43e886f0fd9468ebdf91a30c8246823b6c76d0eee18fac77d1c70f62472a069c3e701a6027411058ed8c56124ac75c79b0ac163a617c916cb1cf19143309006b1cb46043d79184b1c72fc41ad8beeb1c342fc0de9104b1bf4c2497058dd82ba1e6c2c28560896f0f8425b944eb1b7089c2dd86049bc70d746f156c984565b22c6cc15b24314f2e9e58128ad871e9cb615015889e4054aef550787560b2ca5e95072955635e2ec88a50c1d63560ad937cb1a71304b1558d1898247cac30c09f0d8e0a424b3d86112cd633e39886a4821b043447a58cd803a005496f58cb91ca04a2c64c79d305150b611483b9015250b2c63c2db27115fde3c7856d2fed52762de949c9c4f089c2dd93391c4e167ac62c779108d5db6aa797432eda327a770c81107a1093e0c9823b0e76040c47b88af049e3b82c61c62d0c4a1a8aa43c5f9290d55763a882ee9cdf1ce4082955c835706ac28485ae83eb0ad4132411187020bba076c2af1cde0442073c0e703ea03b2c0cc895129625344fb89d730321f02c60c20b0432062ab21c20f072d54ce44981990b7a20faa73c0c52a6550661d19419032e539a42dc85b06f5098e13182610c56590a183c3ab060d3bb614680991dd962fe1b29310a903226ca40982085ab042c16a548fa91e02b2c5ec29d215d4a4632486450c964a42be4c6452f9162ee31786270d3d601e1219806b1731bf444458b786c20edc3ae8308b16b1e741a5514b8ca219a422c86a29947452c8d142539946094ac59c3e731630b0427582beb15f130423358ad807206ec05854058fae5012c55c15b07ca2224a19834f06ce0e3cb0f54478dea511ac43c77b310d55564ea9554a73f08ec9cf58a98bf217ec22c9894b14b17d42fd80f708ea6292c53d5e10a6d552e2a2954ab14b1cc427958a38c5a628627286a0b13f193439386e8aef31ce427f492d807a43ca183c35705961fd43ae9779125a0c1ac4ec8df024d5de649889392ef1626e3be876f0c7d62661f387051111625e18f831b031962563348432b11706bcc455893845e062abacc9a50b8530f628085ae97872f0c61e5469904a51a4bac58918a4a1582c47c1b1101a0e5ac46ca1112a20fba997c79b0b024cbac45c1ab005d62261b5818eb10f2284c42c36b0fd1620e402850b0c7e12342d6450b8a161e7c0b25721891a5c82c40c6fb2e39512e0d8944a900b2014404863eb0ff192cb1e53e58c964f92c3ec6670f3e18fac38c5f30bde61c2c3dc50f203125b601d896d30bd61e638e8888b0ef262c4f7442b8be617bc2f885ed1dbe10ac76958758be217b47348dc1075e3baa6ecc3031bb1614ec3198530b8161ce453879b0fc927264cd89c8b0df61bc20652fdaae6258497e587192ca25844b889550906000c206586f933215c2c2fc5f30bde617ac36c51b1e71077e0ef9496b0d70a8c16153e5881a4f94c34c7390bde17c427c561b8bde17c439c85c12c3613e22e0c5ef0bda1702c33c5ef0be21ce4c33840e8b8320642e05867a7ca13e2c32c99b12cd618e2f985ef0d5e1202ab9c5f30be255cac30c99b0ae5617e0458482b0bb4f94c2b585b837a615cb0d85c2b0b306f42e158578bde) (q (ReplayFast.packedGroup 6 0x46dc1fe919d0c72189c31a83f30a66210c88087890fb2471c5c086450cbe023c4aa895711ee22d4357868b2b0e472216ac403237a10048db8f9907fa467431c8627005218d4c5991c5167657544c395c70a6e25c48e4956f269a21048a987c90faa1ba4a7194cd3171095e014863507fa1004201832d04ae0bd4880919d236e46f48e5810b0e8a14cc8e28b3b2baa26344c395c7125625c48e4956f22a6538c14986cd06de0d4c16c42578c7a4b34bf182570616189c31782d50e4e11d435042d5945600a431a82910616008c4db870e84af18f496697e305920ffc20182a3321a1b341ac93d5169a2cfc5768b4123c646f48d582d500ae198c49288ff04ad478e18583ff23c6107423a8b3ca7ab0d4481d52cd85924ec415a82af004618bc133835114560c2c01498b331b2512443f92cd0e1e4c9607e92ff8e5a0b1a966c0f529aa4bac976463d86a20b24185862f259a44ec31e8ac131aa62d2966d2cd15814b4618f83d8865b0ff417b832d0c7a0cac968892323394b4620191bc9247192c39d8922865b0bdc39d83fd08064674325913b065a46f4491c92305a94b361a882c9048e0cb454f83498f3a0d2294cd2c112aa58f291fc1470a792e360d28392971348fc2209254970b10f41858023003602145c48b8501ee43425c4c30b07fa0ffc07b90e0970b0c2c21e817b0c4e0ff431784030d461f6429e4b81a35611048e34b79857a4ec2515ca2b087a0c2c07e830b0046006c0424ae9818a2ba4594990d15e52ddeba1955696eb4b5c2d64ae98186032451784d916512b6e32484a9239128ae1ff91ab005200b4011801b15aa0c2c03786390c4e18d43178401236e03f427184e1099a28ac5748ae515b608acc1084b927a92dc61fe919c96ab03f41854b3b8802100c8db859923792c8e448932491872abc20e8aaa8617230c31383fd0c5e0ffc18589752125178616d8349068e21d4b21430b9186189c317830b0c7a413c4ba91c715521766137913a8617413c1858367118645f455486270c5e09c44ba91c68617230c5938639005a100420191b7237a0c2c59e82eb22d20b2cc9f8599238a1784591918f05563c0c5ce85d90bb60f62591d16905f6588429991ca8bc30d4c19686cd253244ea185c8c3164e0c2c155835f15510c2e20183fd06161d6c29e8537055616dc2f08f03231e2e740f085d907b10c2e20191bd080246dc593830b05560e7c2f08599327d178659383b71e065cbc5d385e117390c2e8e5917d08062c9c31c862707fa463c155830b024614e442183690f110c2e185892f1646252c51f94112b322e742788ba096470ffc201892717260da4a7d8ba295f7077405d4ad391525142538c533096528ee37786ed1762643458b48c5918a01e24ddc87510d61fa249dca77281a2eca475c89b30421bb49f848c387fe0ff423c88218e624b9a25bc5992add09563318254855712dc5c699470d9a2bec49d8b7501921bd44618b81055629c411388eb322e17b441083e107fe100c0cc85bb0c0226b44bc944f117a10740a78b7709d615945c2879b25fd24ee26988208557208459184b7171a1b34155893b16a90aae3668afb01921bd425b8b8d11862e0441084eb328a2e14365889b15a609e46f482aa927700a431a82911c3d23ae41084e516e1230e27488218d9a644c162454f845603a225bc54f30062e0425b8a710b6e16e4c91454f896e29c42f2854f0d96600c5c088910d9a2becc8580a31042230c51d4821896e02dc538454fb0062e0444884b714e22cec3668afb07c223ac2a7990916f216e449d9929171264dc5bb89bb1042283c4da896b0c0a17fc0f885470b3d26ee2a784b714e20ff4201875b1287050429f493b912217b41fe8403137a23ec4da8a050bfe20842b3875b0a6d230e061858384565364302454fb24212de59d86cd15f60f842a78b89325222344758583170212dc46189bf127651bc56948c38be64b3225bc583170212dc5bb815d328112de25b81f325a2153c5c4888d11d61b3457d83e1167664a4201840116aa512c5bc85ef137626442c18b812cca250a25bd2d11676100c2008b5528962de42de81990a9e2e2444699290d9a2bec1f088eb0bde26f44b5859f284225fc4348583170265244619829096e2ddac14c14f32814b462c18b81259b133c5ba4b3b8802100c3fa990e8b0723ac2a78b89111a64a43668afb07c2100420185ed044e16fc2c18603135a26d44de9535321d23ae3668afb0dde1bd45c284d116e9160ec8b856b16e2160c5bb454fb2921b3457d83e132622e042f68891044e16fcc9b8b7711d62de40cc87f31676645c9fb8b71099a2dd437a89bd0a8e153c966859e967764dc5bb86cd15f60f84968815516761e749d89828b2931b3457d80c3019228ec591c4d316e923aec988b810802100ca2585cb295a0814107953f16aa23ac591593191525a8ac96d92d32622a2aca3d91916f11b36366862707fa18bc1ff82bd01fa13945b886a12d5d65161fe8401016e17a42595943867e099aca0c3ff080615fc2af593f8802100c5ac944b172964f65a48927176d64ee3679530b27364e45e6889b17a164e644a8897179564de2bd8aecb26b1c244f6881f2f695e5631c862707fa100c29c97950a6d64c6c988bceb26721ac2d659318b762f1a7b5c40108063daac97c7f527b509fea6588eb04fd) (ReplayFast.packedGroup 6 0x100c87f44ff8ad20ffc201892b01160b5401d840912aa256c96089831382121cc2586130c361acc35a84ff0952493a27fc2270be216dc2a2854709fe3f3c0828109038a4454474853311f6491c448876285ab0ff41ff840305a91ed62e58bbe85ab48bc2a2922c83370fb402c85b7133a0b545db8bad0556066c2688bcb044a643458783e1033222741f787b50186134c52742d587da16dc15582d511fe517a16ac05907da267415585b70ace0b54414945f07fa100c1da89c70ef214f4574990d028e2bca414c5b70ace0ff4201882915b60ed44e387790a7a2ba457680d1028e28ba576c3ff0802132c43e952106a2285a574c14716512b6e2db945e94170ffc20190d50a8a435a3dac5ef07fe100c4a7894704061ed42a4923c9053030c44f83db044e06642f78829117a26b4c6d48298a921534414492daaea246a16ac2270b6e5cf45d884d9321a295458b80c305aa0f6c9fb892c933b0fb402c85b70bc6267450582aa943f138cb9e4a11877a227c1138199274a181409189af2726270c3ad88b09417517c4e3c3bd076a2f5c59989b78efe051c1b58328933b0ffc5db8bcf05560f6c11283bd125624b49fb84b9231124b64a7940c833718e431386350c5e066a495c3ff0802100c91d8545249123fe1dc8ade87db159c14142d58bc62f5a0cdc3b915c901662b3828300b20bc42b386390c4e066c3d582d52726210c3c442d58336078416a8a790ad623fa16ac05903360bc40f08123073a16dc1558361113208941f6894b129e24bc47798b7124a26342b5892d0ec22f1a0cdc059073a16dc200840303360d4416a812303c20aac4958369150e26744a788ef275624945b4944b178926764d08a012e322f345eb888b2d6124ae17881e10556048c1a8839d0b6e24ac53c8225306626362008403275624945af944b176924ae155839d0b6e1004201892b295629a411283e9129e23bc9d58925166e512c5a2492b85560e742db8937126223bc4a389a1125a24ac4928a8b1267224c1f5492d873a16dc41e96b10b9a2a045df8925844a06640e242d583360d4402c82f10ace18e4313939310861e2416a9389124a24ae1ce82ab0ec22ed45e38b45295624c44a389a114022efc2ed8a7c924b01640cd856727261d6c42182f10c72189c3c482d527120d441ce82ab125624b45dd8925295524b62db95931162282c508893512a252ac5008bb70bb629e2495c5b716a2564c4588b491422176c4a88a0114d124962db89331262270c4a389a111622f3c2ed8a8b044a0fa2458c7f3112620923b0c4010806512c2e783d285ab0bc42b393930c72189c4218789005a0da4175419b80b20bc42b38639005a17940cd82eb05aa2ee4c7883d885ab18e4178802d05da0dfc1b782f105aa0ff41ff9199229a42d445891b1108a0f6216ac3fd080615148cd90b922a222c425491c083370b542f1856700b22ee40cd853327122d041fe83ff08062eec155835323fe47e486491fb23fa1d84b1e843f2b85248e07e934e83374e4c4218bbb0eb6066a27bc5e514f1066e2f285d70b9629e45db8993176901660cd805903c2159c2db84f7028e18f247fc5d7150118f61418b2a89ef0e742b38639005a00a400d840108060b541898a6505d60bb46be944b165a13dc2b6856918222cbc1b4879d2a3d13de47f81990be2048c59384f70c7a020c517822315d2071447487b5117a152441448ff87b60f843668af290530ffc20191a88f6b26742f885450a9a1ed231ec19927722cbc305c2ab113e63ea27bc56707fa0ffc0bd836908f23044c5d856b09da2cba16ac3ff05aa15148b1428387fe100cc95419b80b2159c9c940c7815220fa02cc639005a189c3ad88430a6623fc3c4863d05d60bb41bf83691666100c200944b165a1fcc1b7856715da2cac50f839d0b6e0fcc1ff819b0a8a152427b860b216a43ec8d3914d0076022c45886b72b3620a446f818f3192283c4e388af00de091c02c80c70505182e1fe83ff2331066e201840128962cb41ce83fd23362ccc3f9879d0b6e159c201860b164e60945989359141e42e487f896b007610242cf895f03363962305c56715da2cac2b48b2f0c16641247fc3150c7b0ff48b082d50c7a24b4879843f2b361d9e9a484088c7b0ffc8b142d58806459a12bc3fd233a18f48e48649080646f4085825705aa14cc880832d1e2918f625482d48b8b0af404242d9842a222212bc2d504ae1eac31c862705e2178c3c442d585b2095c3d58a2b061618e4014863522fa0b54178836105e60bd4366918f22020a449a695f30e1d0b5601486350802100c8db91bd238a042c3a2859909fe26344c3892b12e20b5cab7836f0526454a12bc25705aa45f416cc30b07fa100c0bd853885ab0b5411f830b00520fcc1fe862f07fe100420182d90b8a46748db91bd2356472c085864b12461d9c19589e726fa44ec33188f71f421adc8a945c58e8a1cec94342d985b2095c8be42d98b8a14cc880832d05b117161fe8adb23390cb61fe803d23390b6616a9101020616dc12b82d90636210c608839d05560f649c7951d165d0b661fe919d231e0b6485d81bb11950b660518b8527290b561648a2b0802100c8db91bd05aa463c1df83c105f658842e291cb0a66471216ac403237a1d1412b917d05e208fc18582d505b2472c17e817b22010b661ff91ab0802))))) (q (q (q (ReplayFast.packedGroup 6 0x2cb4b4b882b0146516a2cfc1230eb61004201944b295a16b418b81950fe24e2496a88e911de24e4507882516662db4a5d8b508b3b152402c856707fa10042018a790a6e14e43ad8123028e2cac2a58bb7044e16743bc8bbb0b7e22441e196d3176a512c5af831729364e241658b408b3b152453c854b176e089c201856700b20ff429c81471656048c29b86390c4e2ee43c488971ed62ed40cc85bb274a0efc56f454b8806159c02c83fd0a72051c29b86390c4e08dca3398d70f11152602c856707fa100c0a0853889ef0314a204487877a54ca02cc4ab00b10b5611781e5038b083c0c640d181a2132a0dbc893303d04361fe8403021901660e284e3036e0b542b481c50bae17c42a1805905925cf49c485e30bca172c59e8ba714e62e541ef81551122066411384d109d6636c5c8854b147d0b560e285d7036e150c02c82c905aa5cf49c485e30bca172c5a48bcf15022efc0aa81990a8e17c42db86390c4e18d431784d109d62eb45278223018a23d4991984115c90b5627181c58bae06dc02c863d05aa121c27b85470c3a17c42a182c90b6e5cf4b9d93890bc617942e58b49179e2a045df8795111e06643f989bd137e23bc4b589c30b3e071c0e282250555071e1de82aa838b223c98181c7038a4d6401c82fd1cdd13de2eb863d05aa121c27284cd149e2eb42ce85d709ee031430e86390c4e18d4317937115c9151e1ed83e10d9a2c3a243c5d7036e016416485b70ace0ff41ff8569090e11e427284cd00de151c11593b5136626e446b895101d6031406185db0bc6179449d86cc890f226c2b485f10a865cf49c485e30bca172c59e8ba714e62e541ef87952996089c3f989ad090e152447d463d8bae06dc2f8805905922f2c2b5856917a22e842f185e50b964e245ea8a8517822d2c0cc83df02aa089c27284cd299629445d7854ba7c226b227fc41d289d0b562eb867909fe152c35989db138612a431e85d7161e016416486390c4e00a431a862f15ca0a4435a97dd0ec22f3c16a9375075a2d923b0c3c5143a2a045c68b648d6b16dc2008403073a178c5e786cf299254c45df944b16c91ace30e87150c7b223c2cec5e3179d152e2eb84ff036e189c317854b3142293a2a5c6cd113a0f6cc868bad0c3a19e42f885670802100c06f82292b420314279871506a211d44f189d912fe5834a13934f0a96153496288bd0fe216742da8bbe8c3b1bb4377861b975a643458744ff8cf206dc02c82c90b6e13fc2a3822b276a26b4ace86ef2a5615a430d85db321a179453b461b8ad216dcad286ef0a92176cc8685cb1751176e58184cd15fd152637786eb10ce21742f885b70ace0ffc20081991c4e152445e80bd0996178c5d98b0314221b322a3c5690ad617c451f8a552712178c2f285cb146629645118a4b07be1e543f98487099a290a243c89b0dda121a27fc6270c5e62820dbc567050606da27bc5e51501121e24389bc87db4c8c4a49410836f16dc2b381b7073a178c5dd83ed177222342eb8bb709ee29e40f085cf27262ed43ad87f305562abc116836528d113de2e58bb70b6e13da1f6c3ed32622eda1f6c56700b206dc2f183fd08060434155822d17760e7416483fd08062cac3b08bb507da1d6c17b82fd0a7a54dc0f0894f14f223bcbc843ed976a2eecac9938906a62d020dbc2ab07da2ee40db8a790b6e159c2f18bbb077a175c2e58bb709ef13fc5da43ed836e29e402c85b70ace0aac1f685e317750fb616483ed165613dc9c48b4089ef224c1de840108060b2c1a98b5f1402512c4a78949176a23bc4e187f3124a0bf441243ed877a0ff4201877f0a7a0c8c0918351131a37f450041b78b6e159c2f385db0b9e2eec5db8bb50fe60fb40db8b2b05560edca2f43ed97762edc44885670c3501661f680590a8e13da30dcbb92e7a08bc0a081e52726083c9a981a50eb606340418b5f06a2291c155822b074a51a22a3c0590a8e17362f285e31515151e02c85d70ace151c2f28a81033615ac54345478b6e1794540945f05550b562f48a80836f05343bf939283370ff420182ab076e2994086c77f247d01662eb810d036e01642b587b5033215b43d585b707fe100c2f18bcf111a151c50582d5007610244af88e7033614cc0a38b2f0eba49442a2924683371fcc2b386390c4e4e4c0cd875b0f1220941788a0f025625ac082859e8a8f15ac31c86270c6a18bc1e28ae4836f04341f685b70ace175c5db85e30b962eec5da81b709ff2eec113889707fa100c27f853d0246051c478863c89ff2eec3f9875b104a283c243c9b531b5107e3668b06836f0f1456f410d8bae04320cdc3ff080644542a29116821b0fb42db85670802100c0cd810d176e2ed4113944b0b9a2d7c5dd87f52a2e22441d8949b1272048c50293930eb62092086c19b00b21ed40868403036e151485c41b787fe42d2086c4ff021a100420181b70a8a46d20dbc3ff0802469a086c1bb0ad20ffc0868545036e14cc87d41b78a8a0ff41ff919901160ffc01d840912aa256c96089c1090e184c30d91b3268a0f0c3b1410d87fe100c2a385332352022c0dd81b70ad2089c201854d021a0f0c20f803b0812470c4aa934525824eea20fc3fd0806466a086c3fd0806466c04585f107e6100c01d840912aa256c96089c1090e120c309861b0c3a107c25c8763115e401408645478376) (ReplayFast.packedGroup 6 0x1ef44fe89ff13f626544a889d70c162f2c30e97928c17226426f8bad2cca07cc1f8454b81a2016444b860b0d6a0aacae489b113ee152c3da8a650f1a1d6ca94868915351ed602c88972b9226e44a8822d06c20fc23c6c3fd080605043b0c5e70a7d152e02c88972b9226e44a899190a965a44596454b80b2225cae489ad12f226c44c885bb2d52152c579990d1652498c37684eb1661152e116889700b2152c0cd8b2909be2a9459846b58c1618f4c8c8059164e2e5435a8a730b765aa415546b58c7a182c59383fd080605042f3853f0eb60aac359c22d2ac918f602c858d01060c2a30dc059005a008c014801b164e0d84b5b8ad48c170ff420186038f0a051c2edc5e30a7d17362f383fd08061e14c9243099146200c372884c838f1b9425940d181a2071c5eb86390c4e1e24184459f84565202184cb3300b20ff420182ab06c2167c1858a2b0a7a0c241d9814107b248322cfc36111320a0c5dd878f0b1216345e78ba7045a59543448ac48a971bbc37a8b3109be2ca20e3c0d1038e0aac1db83bb15950c261fe8403030e05ec29e41c7838e0aaa12bc6270c5e1a8a0e3c0d10c72189c3c481c7005a100420182572896645417683d306124a5c2e583fd080614dc0bf853e861301645978a650b7e4e3a12bc6390c4e03443c483fd0806095c2db89433259095e02c938f179a2cbc5df859f06c21d7445896b52cfd071e1fe84030b12175c29b40d187fa100c0a380d10b12175c29c410d912260d4c1e40d1828e016401483fd0036100c068810d174e16341858a2b0a72020c52c85cd036a02a405d90ba821b03445eb810d04ad066e37a94c2821b2b14344828317761e3c44b8059021a1f041558fc513fd04362ed8ac481a3095c141814711220434c8a819b15822acc3f985b9038e03441848a92865b0d6ca3e40d195522abc3c7822f00b2034419689ad0bfd0cb65548aaf00b2008c00d8979131e134c55588c324c6513c3768a970b8a2af2068c5ed00b20ffc2008901153e17fc1ef89b1135a264447d96f70dd60344555430991220164513950d13722544c1e82aa83376454141814703362ee45e285b90612071c5d143099122016415593ad135a26cc4bc89d706122f44781843d045e008c00d835106b22d34bfd808509be2ec420e944f0b8a2c5a184c68714761c520cdc6270c5e066c21e86890d46176c0da8283028e0bc4155830906ce08b460994950f222d02184c22d0806488488981050252304ca4a88df0f1a356a0cdc5db033608b4155419b8506066c5c981c78b1a1794bca419bb22a22440a3805907fa100c3c7819b0b1a2e542dc8603136227dc7fa875b0611066e02c83fd08065e5429e85b70eb655a2086c257028e0bc402c83fd0806066c0e38a730b1a14e429e810d065a04a4471895b08122dc20e3ca5d150e0a0c53c82ab0d1208b41b294948337071c12b80590b7e066a229c365224d095e0a380590c4e0ff43178403179a2f3c2298a810a960c2c515853d078a095c305808315721a8c5ce868924120c5492a460b80b2095c5158a810052006c52780bb0152436418a90ca8a97114c1418bb7179e051c2c68b9d15022f3444686270c5e2ae4351860b1796152c52780fd046a22344808b4902aa0d74bfb89fd132a59942698bac8a971874111854b2709182e5ce8ab90d120ffc305861b149e01d4847841d09a22eb230dc059046a137c4808bad1692511c15e8b0e8c172e7455c86890046006c1ff8187010a137c5d6841d243e176e1b282aa850715f41414453979a051c1fe8403322a1794bca853f0afa16343ad8bb7173a114c2a3c6891571114e5e7888d177e17bc3f98547179608bc2cf80590f7227f44ca894509a22eb4b7b8b49120201bc22945478b3e151c02c861d0d06573a2cfc3ff08061e3c3c8993c8b3b0f1ca2c454b818a030c30d454987624ea2184c5e50a7d066e9c782aa821b01642928533220101662b3828300b2159c1fe84030a92066c1848ad3150214dc29c810d0bb61d6c0918b2f179e0f0c2a5992d177e16744778a0f11620aaa2cec9250555152e0cd856700b20c2456985db179e1524540810d165e0f0c20183fd0a72048c29b875b0c7200b4200944b16ca0bb49c48b490596545c49e892f2c2e0d5455c4309861201642b383fd0806051c29c430983360c242a58b2e86131674184878f033601642b383fd080614dc2a5875b15720d8c50f8bcb3272187434296510f750c260cd854b1799066e2ce854900b2159c31c86270c6a0ff431784030ad6066c54385370a72048c0a38c110f123dac5e28309077e2baa184c1990c15066e2a480590ace0ff4201859f0a6e14e408685db14ba1d6c0918a651516066c1558401080608b4b70835f1296564c4978a7d0612512c1648a6d27120b2c534459f8b3e071c15583b50bb6159c0868b328b3f16742b480590ace0ff4201859f0bb614dc29c875b024618f45d3859f00b2100c1fe85670a6e1d6c29c81230c7a16ec0cc92d5264626bc2ed82272672138c5ea463d8b76089c44896d28bb701642b3991a8b3f176c2cf889f0555176e02c85672e45167e2ed87790b3d176e2b3810c8b3f1d6c2ce80590ace0ff420084030a72048c2ed944b295a16b42cf8317032a1fc42df938916662db45a882cb02aa1e54562837b06aa5b3449e45db844e01641fe8401178e)) (q (ReplayFast.packedGroup 6 0x52f457a96c3160a134458898210ace15a457e84112c1d26565638af9016e28b40518b19112660f44a788d9132a2c346f88b01133b13441624995931e23d45638af909ce133c5888b010d9e5fba4c7caf9045a600c586498d96322c24563898d0d9e2c445848af911ea139c58685b928bd263657c8893014623d4a4e8a61016e51ac2dc8b0d09ce0b1249ec98d127a1b2c47a8af90e5a2c4426984e916022c34376822d27fd2636af4893d91ea2b1c57c82432fba028c4c6893d0589263647a8243158e03e4bee497581f202ea4a1c8f515f2224ca998b0908062bdcbcd84e90b7e2c3249eca2d09ce2c34a08894f11b237c42688b0091eb2b1c57c83a107760ecc57b8b1911ea2bc249dc0a32f3524be2718afc92572be4120836106a62c54c648af490b716f4458433590b60cd2492c88f3275247e0a3832491ff139c58644038362100a2a4c3bd0b7e089c2a4983725aa2bdc5848195080520ae2748b0d11462c444158a9491eb091412183c9274120ae4508b151056134c58048f1a8be2c32471c7010575231644c981e90571a1441545478a8e543a461c2e3073522f644b965290cf155ca11482b845a1bb41ff47d3855e0b02394c7c70fa6222238dc71b0e521d1a414cec3197a16f475b4825a8461f8eab894328d9b00f436647bd90fa21bc3f2478d8f3219da366d4b308191ad6703863d942e37d231cc043010918be44f981e8c4f16fc50b45dd8036201c40590e48b0f0f641c9454b8cc64e7a277c227044a088c6154403848a090c406839a88031404c6e43ff913a567a1f9c3f320e2112491a43f38886110483c430ba88a5e3a00dc78d00350c26325840c8037006c3858309058d0aae07e82c680b3164c2ee40298892484a011d0d30882433a00dc3ff09c60ffc1f9863900461b34014805900360aac2008085061620942c3440189be0af42788401104a2d22200c40304921002201c825161d10064128b0f09de00a42018bad27d6247c49a950b31ba2eda1ffc3f314a20aac07e802900b20c2c2c9882517950fce06f83f307fb138c16343f381be18f401186cd003602141f98b3d16960ff41ff8059061600a43de87e32d5d0fce31e83f30556016400d802301be021418580290d6a152a1f9c0590036008c06f8085061618f401483fd07fe189c3ed87e3211210041f9904a88030ff482443f38c7a0164185863900461b3431782670052110482c823b049a09241f9909f0e5a2c4cc8695d687e7100c84b8739080242543258059061600a43d583f30d5e23dc4aa89e725b2404c81e85272139189e31e801b0046037c042862f09de189c1fe83ff20ca419c220897520d918e655e88290c722ae441282aa9053138c55e463d80520164037863c904b13bc02c978a8f7b13bc1fe83ff20ca419c220873120d9161e2c38a4e8f77419c220906c8f73110c227921e8d9b00a43ce80590046006c1b498c90d9a1e34185982516f20212366c6cd0f7255ec5d047b980520da41ff84ef00b2189c1fe862f087a1e34350921a8f6b1e74c1c463980520164011801b09e218e23c6c58f005117762ee8ad289df13bc21e802300364b7c366c02900b218f235aca3f0452016444f86070c3626cc5c888d7321a26ac57f4639810a164c18544ef89de00a402c8023003618e4042863d8b1e0c2a31cc4e300b200a42ca957b061513be31e84ef15522cf41ac82aa89df0d4401486270c5e1e7431c88a909de13c42c986a10fd918e615580290f3a0d4402c86270c5e18f45548b9d271263241af822d27622c9c16d8b59057a1a8430e9783074a2e9a31ac3a12f05187645097108c37031440a460b8e6240fa301c70d20a9173643b884a8b3f113c8fb454b8b0e2e722a3d2b11355107e3ce834c87df00dc462430980b22d52141c8970bfd071e3c8835b0f79034643a884a805b420c8468441213900a615580290c72189c31a862f15d6016401480d1323a2f3444f95c91372254411683ef005203441d983b918221734543402980b200a40e3802d05060c242c6863d0616291c037822b2d922abc4d989b911ae254407598bf0186107a184c029038e00b41418b93155e0aac1b2947c84af1a241ae9668838f6474068402d80520a0c5db4029805a138c068991d00522e742a3802307fa006c1ff8257322100b62a382c6805300b421e88970a8e0344c8e991900b200a41fe801b0802180c2a5822b2a1a26cc46b85e3038e0c2405d84b30dca13ccc86859f01524cac5798b0b0b76182a2cfc059150a167c531430981a2178c0e38059112e00b42a5950d137225444d889f70c061e343ad95290d060aac98a87b528222c7c598839d0611182e115805901525aa41df932b0d9a502c585454b81a2178c2a380d1038e152c517460381a2178c0e38acb0a971ed415541c787fa100c3c281470a7d00b62a380d1005a008c014801b0a9628fc2f18ad500b25b244d988d704560ff4200860315fe4cac2cf80a3038e2e82301c0592d9226e44a888970d9a60eca08931116b20ee41ad880314e6186cb818b3c8a9716342a380d100520ff420084030bc614e40a0949725fe12ca2a3c63d01a264742a58b9d0a960344c8e860b07fa100c15585470c062cba2a3c3610f1e016454085472ec5182e2a5863d01a20ff420181410bce17343c685390eb616245978b9d05561e3c02c889906c2) (q (ReplayFast.packedGroup 6 0x4ffc2728b9e869302ac09f80cf300e21dc375824301f203f415e8abb151e2a8c4df889b045a2a8431a83a128224ffc4a6870d13ae1c542728451154d04fe09f8a2d027e289411585c52f062a8a09fc5c5027e0d2433c87312f0a171405581c3146e2dcc4758b828693171434f813f048a09041a4903f06a20dacb3b8b21146e186c0bf87db0b2a3e3c03a8b6e8c37171409f8241069240fc1a89677146e08ac05581c316e6289c5c1889b30421bb430d89b30bb2500a1a4c5c5027e02ac0e1802104820064037808508e65f8cb3b8a3716e608ac30d8a2711362e0a191d7e322f9077e135913a827f02ac34f85c5048a09040ef889f2b9226e44a8931106a20d7c09f8349145d077e055839d10b61a7c2e285ed038628dc5b98b53045603141ee81df1706226cc1086ed135a26cc9fe897911ae275cc8f867a83bf02ac1ce885b16a60914013872d0e622b4447a83a716421dec1918327109e05ec0ef882a8d3f171405581c30482090c34f898d145a28c451b8b73170e08ac44b96c91366235c568861b11e237c2518c98d145a1714055822d113e181c4dc895126220d941af813f182128b6055839d10b628b4551498d8d3e17141228241131a2a8c55f967706a20d6c81d8a9c8d3f18a431887310d3d26362e280ab038609044c6903f06a259dc51b8b73170e08ac44b96c90c3626cc03a89d716de4fd42718b82931b1714c0180ab03860084120801900de021423997e32cee28dc5b98b870456289cba7861a90570904121882a922b178cbf3482b90565f4c478c2972639171648a93df01560e7442d8567004209041218019131a23c437e84e30576171410b93ce827f0e741228351064204fc4c64a2f95320d6458d4a2d95420e845474a2b82ba5b9a48ac2c7122a159c513c241048602ac37e82bb042e0824568872d0e622a8c0138019144e1c240c597b515f61d62513c0210032288a50fc7790fd5287644d86ed26d637c2508d10705ea45ba48aca11058d1d0e33c87148e7f1044259467b81d6091412082430dda5834a8294270e2a0fdc33c86410cf609bc98e912d122a1cfc3a188fa942350444a788d9045a159c05581c30482090c37e872d0e620aec05e82171422287c51380eb143a138cb8d8aa7302615bc55f4a1d8482090c05586fd057602f450e4a278482090c05586fd057602f40108019144a28a450e893d1447138c0424a1f848a0904b61824301561bf415d8217017a227c0e180a32882138c5128a312e3628f41ac98132cc6294a508c241048602ac37e82bb017a227c50880a32882138c522856914792846055824104861bf415d80bd143e1cc43969411129e236411681c31422290456c80eb00de5ef2508c0ab0482090c37e82bb017a287c10b820904221cc43969411129e2364a2f85b7045a287498b8a1114522914bee856b14a654fc9fd83ce943f2ab42b484e3154d2876037863b0c5218dc120863104861c243ac8a2909c6052cabc4a118156091450849bf8806216c4df8ab1073a296c2dd945e9423100c42d8a49073a517c2dd85b91442537c52b4a0f879a56b2505d83f079d276e449983c938f0314c0f493b9706227c5e98b6715ce18a431b86e904860f5454197dd0b7e24ea4e1c14d03cd26fe12282432c6d265634383fe861708a444e830a931f1a0cacb498d873a216c4a18ad114de0eb45a949439286297c1d18ace92870e841dc8a6a927b090c301492f818a2312495c2292f1d23fe12282410486083c108947691eb2b445c583af16a523c65738b8307422d9a42dc24504860e4c1ca821110ee601a415c2410a935f4481044f7842e0aea1f6c3a51235070e06d8707300d02ae0e180ab14c223d45638af909d6139c2688a2d161a2c04054889f09ed070e2a483ed15fa02ac53081c3158e2be41218b11113a58ec4a689d725f620ac5168b010dda39cc38a845101fa1c32415d2fb09a628b22a4c549161a13a416288ff0a93263c47a978315f10fb60558a6111ea2b1c57c84e3162213942668a2d160202a4a7340ab8156263c49e88f515f20f34578892b07d2251c49c9803161a0fb4497893d079a2bc449588f515f259dc12294df15ee24f41e68af111ea09042b78569162a2c14c6492ab15ea52f458443edb0062c3449e80ab079a2bc44958af90c5218c458883ed15fa60c42b4856f160a2c5445087790d42609a1f6c4e5058902ae1f68b090156174c0d381c327f50fb60558b19158e18a431b863107da16e458684e72a3a138458886e9162a2bf434e86cf0d06474a1f6cb1915f223d44c78ac728d61b3c58884e711e1078e2f2814d2e1102ae58c893d14c20f5420180ab161a2b1c57c88f511262c240cc85bd018e13a451640ab94c22c6449e83d508062c241b78ac715f223d444981990b7a031c516898f048a090ca06894328d6253c4a4829b015623bc4e191450a924cd442d41c3931e24f40f181c3131a100c1ea41c38032009c0f180bb11ea2be42748b0d07da006401381e3017613a45868a61095a028c4c7893d11ea2be41228fff1612200420185d115ee0f3c0cb81c302461e14423832506a220aa0f1c0a311ea2be405b8a2d03c62c342738b11099e539c58041e395f202dc51688f5131e24f44ca83cd15e224ac1f489471272253c46c89b5048a537c57b81e3039e0774051802b048237c458094151612) (ReplayFast.packedGroup 6 0x2c92160c0ab057a1bbc34f8019048a090c09f93a107c2090405b84e90bd225f485597c516c6069c26984e50bda226c5b08b5b16ae1c4c06489e313b225fc99394852802520c5ae82972d8642b485e8b350b360cc435342bd8d3e03e415e8abb09d61a7a15ec69f0c5218c407e84eb15ce628441542a7827e228c00c86e526362b82152c4e715c5065e2ef8ace80330064c8e813e825f1e74a724019803204bc1228243027e4e844a18ad0825f00645718a5f044e0914121813f27422b3c0cb812f048a090c09f93a1159e457c1ba80ab048244c415282a7057a2b3456885ed01560f841228241113e50444a789470406216c47d42bd869202aa0e1d86b0155006609781c3015609e40138241003244c41538975048a090c09f93a114d642acbee86e516ce50fc5a941c3848a090c09f93a1015609e453583b916a504be0978245048604fc9d080ab05462b4457182bf0582250c44f867b128e4c9c478412f848a090c09f93a1015604bc5b18b531286070ca088947264e520c2698b5a825f0af41d6812e857b0af453f80ab0b8a0914121813f274202ac53789432822251c993948309bd0af6121813f0156009c00c80bb21560af453f8a2108062a0c3728817848645622efc6e52fb9100e377889b1bd24cfa15ec13f01560a8c12183ad2fba1b9416141c38032009c05d8245048604fc9d080ab0546250caf497dc827f02ac15182bf09d2177c201813f03860af405588eb11ea09e440b883e91eb29ac2df8b6291d729bc2df8b7c902f070c2ef813f11ea205c15e483f8bbe04fc47a81c3057a18a431b82430dd247c4367893b1791205e05588930cf6251c9938939290613445ad946f14e9177e31486372b72090c47a80ab057a177c13c840303860a8cbee91f1014602dc40b82c509c6134439884a72e3647bc8f391e908822dbca218a3c8bbf18a431b95b9057a02ac09f8b530386224c47a82432fba028c05b94431469100e09f88f503860af441f8b5308061b3c5b384e728be2d8a201c13f107e2d4c20188f5038618a431b85df2b72496a2efc5df0ba62d8c5b0822d28d520fe20188f5057a02ac121827923da20fc25491f0907f02ac15182bf04860af405b90aa8807100c47a91908807172c15e81c311ea04fc20180ab14de29ec53587f304f253ac48e893f12722a0c4908947290623ac26fc4df14e9100e09f88f5057a02ac1218403127a2d82201c13f11ea070c15e80ab0332100c5a9827928de250449f893911de24845029841124a28dc5c184df29062dca201c19911ea070c15e824311260894511883e827f23d40e182bd048a090c2018393027e06944df898d1686299c11285bd2a66288e890946a931b28b412282430726069420181c3131a13a451285bf1445263612282430726069451380a3015626fc0e18893032a23d4120883f131a296a513c2bd048623d43148637144d28b615e824504860e4c0d288f50c52009c31b80190176289eadc97dc944b29ec2dc8a7e944716f45de49bf827e2ce447a80ab04822a8c4c6c249226123d60e182bd048a090c1dd83c511ea2e3453741c3857a09141218b8b03860e841dc8b6b171a2a220e1c2bd0156090c56181c304922d3c09f8b6b127b09e48a448eb9126246ca068a208d3f02ac15182be89e3069c2e793fa857b13c415e80ab05462b445778a8f159e2b8c44983a52822251c9938635057e1a7c9f588ea8d3f4c9c055869f11e3520c475c4df15b11a7e12282410156092456696c315ba2b8c2f6863b0c5218dc31882a72a6a1e3c34f8aea90b71e2cb8f470d845e2b5a33dc24504820faca0883510cf62ad2278c0ab054618d427882be8d3f02ac120824931922b3231ac0ab0b8b0a8c16042bd95de09141218393034a297c15e83bd15a10af605582bd03860d261248a8e857b04fc56641c3848244c209fc2450482090c1ca839310ea5aea097c243229102aec01813f16fa0d24c0180ab038604fc5d580210482006409782bd0e62293455a80c50452171405180e909c6235c042894d207e0d441f445c58c6a600c09f8241015604bc15e8ab50e62171401082430032288c3ac4635b00604fc12080ab025e0af455a87310e5a008400c8a230e1104be2e28349300602ac0e1813f175609141208bc90dda0b1c07e80f9156a18d409783510cf70d6481d8b468c6b04fcc018ab50c520904318824331421d622e2d803027e2b8a1a4c13f300602ac1ce885b16c62df41d08ae2827f02ac09f80cf300e0d241ce885b0b8a2b445a988f5074e08e459045c58b8a0e841dd83b316d608e458e45c5959e0e941cf8aef04722b221a4c349015604fc06798070dd60af431d86290c6e18c42e28ae715a2226ca08894d13ae1c5434384e52af117162e297850b8a0d24055813f019e601c120824301f203f415e81c3048a18a431b863109ca5c6c3508b6f0eb240fcbda87092bee129437490930472613c59045c5869204fc05580cf300e03e407e82bd0b8a13942b386290c6e090431882430d422dbc3ac97b50ade1c24afb87bd170d17162b380ab027e033cc0386eb048603e407e82bd038608b42e2893d0e1a12949ff84e52e3659c45cf45c5815604fca08894d13ae227c1168349019e601c37580f901fa0af40e186290c62171438a84e52e361a845cf861b888e46ba2e2c6eb0482090c33c84510eb2)))) (q (q (ReplayFast.packedGroup 6 0x17e42fd86691315198e7d88fab10322acc323887110f216dc42395bf1eda198c7c3845f2b69198e0ee823b07ee198c9b992f31ef60a6caf38f3085af064c0918fb11ed23eac323823b1032077453c82d71f1a56fc7b68aad1f0e0fdc33188dd25e6257414d92d91e62127c7c04aad8b6e56d4231970885af3ec453c823b1f5629a416b4a798e721cec5548f9294d317e42fd86590cc63e1c4c5c45f08650b5e1fc81dd1f62191c46e88f71316279c6138a1b1f2656dc54141dd8d5e1ac47c695bf1ed9064e7b48aad04763e9453c935d1f62129c7c083f503263d2455982d703ba3dec40e84ad1f564dcc7b695bf1f1a1abc47b8955139a279c20386d30d061d8a16bcfa51ed22ab425381931e923e047d88a7906a20b5c0bd865d152e29a2559c7350e7257847c94ab182fe14da16bc811103a3f8c7bd41939f023ec453c85b7024614fc54f95b712aa257c4ad8f71150a064c47389c102061cec4ef82d70ed206d4ab081be955b3e942db887910e217d42fc820d042a21fc2fb8aab08223ec479882d3037a048c0f38aad152e12944238fab1032061c67087e52a023e62556c4110b6e21e443885f50bee2ab465d8cbd0b72330c557c4a5108d2ab67d885b710f221c42fb8aad1e1a11447cc8511094a125454788471f56206466e4aad8bf217ecae28c5d083a317a555c5b71f623e0479882d3024627c429f8aa9ab6e3dc2553cbe917ca16e45f34aa38d061a1c6334a7394e6330a550c58f06d92a7e322953a953b4b6401e8f829537113ca924a998bea17ec23a95da952f09bc7864a95ac0e3d222a6c9b5040615343034a939366235c2a74a8f9f1a16647c9465d9f3219747a44a8b843608343eb87d903192a2600e8084950f15acb3b4a859e922a0e6428fb09503629c2a04a7f8bf217dc2cc958294fb0144029932c94f7299c7114a798c863ec253bc5e30ef24e5a53ac34d069e0d9c1764a73aeaa32aa537c72b30f129b637086e713c91e7e0a3988882c31e7c0b0855e94d7193c3ec958894d31ebc225840712b6255c4e088b52579299e64885bd1c39299645596a294c702a4a6d4a6182b60d3a52ec58f0fd5296e3cd87e894b30a6c8eb492d845206644964a57845e4fec0a081c494ab226c38a4a538a02157a528d3233081293e21f90e6863b084c105831c949b205c0c54a4b8c9a1ba2034c0692c4529260549440948f23ac0f34a45846202dc2f28a43940a079a520d409279d28fe117938703c928f6123937b0cd650f251dd19705fa457a51bc0d9005d28d61b393668bab0f340d385d52b5928ce1dc945e9403178c427499f83324f8c4cf8a009463018431c4a2f84564f5a3cfc55d296e1e7c175412b8002002c09546318c6219ac334806d005d28b634b85dd100a06ca1c4c38907a528a643e886f0fcd289e2e385770c1e081ca694079806a01e23b6c66d3019006e00d876c944b006cc4d4a238036620a402c01b1009288600d987c940f006cc454139803604e2502c01b1b151a5600d86949407006ca0b49e5803660ba09ec01b027926fe00d90e4931b006cbd4497d80365f323b9c01b0ee5250e00d977a927f006cb8b493d8036585249dc01b294524ce00d9626924b006ca9749218036535a48ec01b261d23ee00d935e91eb006c99d48f18036324a475c01b28d9230e00d93b690b7006c9cd483f8036280a415c01b2665209e00d931e82c7006c0b1481780364ab23a9c01b255d00be00d802e8c7f006c31f43359296251c49a893906691bd6c0b90c28d4f1d4c2d1850c8d3f206436b4637a15218dc8a0469b8c92102a33dd0a90c6f0a6c89542bf8b76507a0e1c0ab0546070c15f4635803218ec015831906360a92314c8750735177e01d84088b031a6c3cd858129fd0b6610982d88b8b089c59143ed91260fb22cdc3bb1265095e3c882568acb2254bfb450b8c5a142a26fc8012d15052e062814a829f0acc0a744038352230a1bac89f2b91044608d811086932004b6c433182b26132197c79730290af604a94cc854f006c15180ab27650a96af7854083370ec44134197844e4e92072c22b01c9053e36092e8827f15a40cd40c991325bca013c6490da5006612180ab032e006413c80c90c6a1cc439691ef2fba028c07c84e709c61344253971b23ce47a42208a3d173251545c740198c6a065c0648019027e02ac1f08245048217a437282a7054a52242f7819f038628a4061822b004e028c15e8ad90dea37c470988d3029e4c9c49c834f140e4c341978acc857b134431a4027827e006431a88a30dca4c6c0138637057a0b062688492857b18d409f86e50661070e2758634832f0af40cb81c2857b04fc3968197048609149d08acf01925f742738b63014628d40558b53113e510a0cbc245048604fc9d08acf048a090c09f93a109d22d8c0cb8b67113602ac3778019016e0324855871313ca2544a088b52832f006405b80c9048a090c09f93a1032d032615e82c1048a090c09f93a1159e006434f85e912fa069c57087fb09d22b8c44d85ed016e07b494f80ab0dde0f8431d8629004e18dc31884d309ca2b64b8d84932af2032419886cb0e261a9c4f1878b12fe500456e85650a2a158a198c019027e17a40f6948b109d0b0616083a7015609e434f8019048602dc8558817094a5f6c26984e52e36006405b8243229a03f482084432ee6) (q (ReplayFast.packedGroup 6 0x299c3658847147a1b7c02b852b0822118c2db820d042a3e1c7c6849f03ce2a540c982d6947b28f440c8a6780ae12947d54a3d8dbe015c2948fb088ff4b044c18f8880af015c7c0412d94ce16fc2dc8c8e80af1b7c02b852d153604b42c6858f0d4a11fc51e84431e1907762968fb0825b1b7c0be8057953616dc0ee853f2b6e3e045568f4915063d247d8821b011a21fcadb834b27d21b7c23b83f70bf217dc32592d912b627045608fb300ae04b4080850d0c5a1cd43128f9a825b2b047d9823b25b2257c4738955007a22bc0968087036a06f4b1f8f329583040c54e4aad84360234106818883bb07747c0803d1e9107767c08aad15821b7c3eb864f011a0bc47bb8f4905ea3dc4ac4881110823eac32481dd081e25644e786d30e162b0e23886a4958302345568f771e920bfc7bd4aad8dbe1f5c2898aad12be239c557cf932b363d22556c6df0b1a103c7d587250d492a6e36f84631f0d2a3e01e8f8309f92a0617b8fb08dbf1b7c23a8a7f811a086c1068190910f151455a957f2a8d1b7e046887f10e23e6444389df14fe633c36f87e894ff221c046887f147a5484c674a3d82820b5a4efcabd1f0d221e046821b103b08340c646df887e14d47c0447f8b6e21e4438970a837f19ac35041938bf217ec6668cd4811b06fc0c98f811f6212947d5881914fe06fc0c98f81011a3e64547847f0b6e104443c821b10e20834423953f155911fe7a48fb10b6e21e4438820d042a129425388471f56079cb0388191929064e0df8a7f011a064c12385b7080a150454087351f624cb47cc864b087e101c4ad89c10ed220747bd831913bd06fe53f8193048e16dc443887910e228f4a1e864f0fb21a8c21e841108fe3e0429096110dbe3d24080831b037e1d9a53fc193048e221c43c887114fe2a6c3ad8a3d287a4adc3ec8f8108221a8a54dca7f011a16dc7c08a8f0a7613d455c4a8f811a3e640c98247265a104428f817b1f263c342a28447151d29fe17889df8326091c20285b7011a1b7c5408625265a3e6421f8fb10c96101c4ad89c10c661cd44ef8a7f1f4a1ebc3b1901310221ba47d54a7f8326091c20285b7011a2a04312932d1f3210fc7d8864b080e256c4e086330e6a2a6c81949df8326091c20285b7011a1b7c540932d1f3210fc7d8864b080e255c45a895b138218cc39a870b13be3e9453f8a9b8f561d8c8098811313e3eaa53fc4e33185277e9ae8f448dbf101423f808d0326091c120888710f221c451e943d0a421d2c32787d91e924cb47cc863f0f1240cc21f84fd0d521b7c408870b12b23eac4e7802688ff02340c982470b6e221c43c88710a6e28f4a1e864f0fb21a8c2719032884b5704249408d811a087e27283fc81db1c9c9c8408d830e064c1238a7f1f4a4cb410f808d0a5614440768449094e16dc43c8871041a08540f38aaf05ad03b69ae8f271e3a190c39c84a71e0a129424a8f252c063c6a046c19314fe3e94123932d15363e047868a7f0326087c046817f1e9102362db81230a7e56dc7b88fa50326091c9968645080e25544b08425006e014c1fb935d0bf217dc11f8103115e277c23f88f70e6a143400f808d1ffa3cf4044849b1e850236046808b1f8203b47a1447f810e17dc2fd86a908fe124c7fe49df880e256c4e0895f11ce0bf439d89df0ed206d440882d6953711242208f1294ff1cc4b4d421f848e221c43c8871147a5014a1e41939536061c7b4821f1536064c7cc8a7f1f022b047d286cdabca3e1c21f8645080e25544b08ab51f26584401281010a423d242db86cd036a58fcb034ac1843e2a6c7cc8a7f03261f645604a7f843e2a6caf28f87032614747c98545151e11147d284950fb229fc7c64a8f8bf217dc7568495151d2a6e0c9821b041a2a6c5618f810a6a062a561ca9b1f323c347b4821f0326086c1068037089a10244aa896115863e9455e8f8703162ad49b04ac3889a2a5ca924a9b9e1a3da410f81930a521f6c7c098cf1f4a2a5c54d4ac18b6e17e42fb817b0d4a583c00b801f09d6021255ec5f90bf6625255dc7d9319d29fe2fa85f90bee15142cc8a7f0ade3b7a558cefd0bf217ec7ec8fd308a2544478948838b7231822a9c03d2795087e2a9858d09c6139420885b71106087c10d820d2af60b140c593cf0576048cadf938b291a12ca2a9c4710aa51d9e01e87670259154e208843d032616dc2fc85f71562583c0808f491f0200f427e895f11ce2aec178831b0aa52aee43f821b0b6e104455885392b6e0d3c0c987d906d92ac655884ad03261484208843d1ed23eac7c08f931f321924203895512c2262e55a898b1f0d2ad62a293009563064c2908411087a117c5588f691f563e1c7c08f311f263e649aa854519c92ac62728727058d0b5e2fa85f71052331c2dd85b91985064e16b8193157a2ad455d85b715621c9c32698a32bc12af616382d70e4e064a55acabb0b6e064c2a082d70b1a2ad255dc4a505ad2ae62fb85f9150a56047c94ab58e4e5a6a559d84b001a5de2231c5f90bf6118cc4a4aad8cc617d42fc8ec71dde15a477f46638bf2198c534c56f0ad63ad2331c5f50bf23bac2b68ec285af0b5c43888790b6e211c0c983510bf217dc7d88f691f563d243238ab3047620640ee86631f1a29a41fc88dd12ba262c7c38aad1f02147c2958f93151e3e642a28ee4955b101c21f865c9317) (ReplayFast.packedGroup 6 0x17d443f8ec1310a381a0c9c07700de015c0628a2e80ef015c7cf81931e9214cc0c98f4903c23c347cc81dd00ee041c02b8f9f1f6229e43d9853110390b5e53c97a683c3015c7cf81930a4e3d220c9c07706a2086c106819280ef015c7cf807703c23c3403b82d71f4a118c7c3844310c23d2408380571f3e149428786df9f625f2c7c942d790c23d2420282d68d9b015c24b8f9e85af041c02b8f9f1f02191422793c91f261464adb8fb105ae3dc203bcf991e1a01dc02b8f9f043608340c585331f610fee0cc98fa80ef015c7cf821b041a062c2988f770dbe1b3408383fb18221ebc7d2821b041a062c02b8f9f0a36048c43c80771f010fee0a38a7913161d6c29e81071e923e4c01a8105155e237c472898313de0fec7d385451f0e62a47d2498b80ae3e7c28d851703ba2aa47a482d71f01255e2fc85f71e9d21e602b8f9f1f26146c7a4481daf763e02366c7ab0d9a1f640ee81071f6229e440e8f492f76255c7c0481d94f2077408397a708d63e02366c1dd10e221fc3f280571f3e14647d281070a5e3e047c986cd0c8a4f2236fc1dd00ae3e7c10d8871041a21fc40e86df0fca14cc0c5481d9eee277c33c81dd020e015c7cf86df103a1cc42f285e310f20dac7048c8b11931bb4ad2487980ae17d42fc85f71d5e3adc65e8ec30a8a267c73e481d820e17ec1b58e008f5b037c16346df820e086c2fa85f9041a062c0a38e030d23381c2b58c1083bb015c7cf84470946077216bc64b0dbd085602b84ab1f3d07862918f8083bb10f40ee8fa5157a3c5c2268fd28213015c2518f9e820f041c17880571f3e178c08441dd887a112c55841098bca0f62083c10703ba0b5c7cc8109287a299c7c98fa500ae3e7c2978f8108961914366803d081a25544b08ab514790776786810700ae3e7c0ee85251f3107760848fa508a2041ca1e826f14fa015c7cf85330a5e3d2403c88c912be577c7c04109820e07740f082f100ae3e7c4e48f70820f3ec47bd8a6b0e7207741828f4914fe3e0432581071f4a1a440bd87af1e1a5234aa88fab12b6206cadd410794fe3e041828f4903c23dc40ee81090f5a25544b082151ed219ac19c937d020d1eb60ee955102f63c322f5c03b08190856182810914d629fc7c085fb020e119c7c3843f156904263488f48820f3c345358a7f1f020c147a481e11ee2077417880571f3e21e410a85271f3255444aa8961020e3da419c92c32bfa52e2083cf0d089a262a03bcf0d2aa2256c4cd895f119225544c18961089a00dc4c58f010e72015c2f5932d103a014c93683fb084615cc03b87ad020e0424062822b294d29fe18289571e9129ae7c98a6780ae3e7c27a85190a362ae24e4c5e314d511f6012829283bb07747bb41e183c20bec17c86cd1f61078616481e108fa07747bb81e102460b2402b8f9f13923e9454285250a3250f47cc8f93110e28f47868a9700a2114403c88c912be577c2978f80947b57d47c34887888a221a4e4c12305920bc402b8f9f150a210c3ec864f0f12272423a98c29393015c7cf8525024658220f0cf7b03c23d224abc0570a623e7a0f0c1dd1eee015c7cf81e10bc63f8a348c05720123e7a16bc0570a4a3e7a0eec2d700ae3e7c2928351043608340c681dd05af21fc1a8887100ae3e7c34885270fd23e6428d82d706c60d7c10d85f91a463a441a68247103b3e4c2a2932c85af015c7cf881d0d22149c40e869100ae3e7c7d882d7265a146c7c9835110e217e443f8f990fd215143d98d5e90c3015c2938f9e903b015c7cf852506a2086c10686cd02460632366c0572bc63e7a16bc2d706a2086c40e80571f3e1494348cfb106063d2216bc0571f3e149c7cc835103ba015c7cf851b05ae3e4c7d887b32ba6086c10685fb0322119c7c3843f0cbb2ad4c32926c85af077454082f11f4a1edc02b8f9f0a360d4443f821b048e0d341068f931ee2044c17581912b5618b47c0933108963eb47c389c924d9077602b8860811b37e46fd85b91bfd015e0ee80571f4a02347bb8f8105ae3ec42538a791e620b4c0de8dd90606632c4f742d7811a086c10685350a5206320eec2d700ae3e94322865d007a3c3434881dd2bca3e1c2208407278228f20eec0571f4a191421e81dc8d23015c7a48fa50c8a50f42968f9908961b340eec1dd080d197602b8fa50c8a0b5c04692ef12b6255c4e088b50cba3c347bb95e51f0e110451e943d0d223eb42968f98947b02347bb80571f4a21c42fa887f0bee1f9c7d887b114f23aec76085b925351b7e17e93be8cbb10f402b8fa50c8a4bbc20281dd02461a44a1e865d15551a460468f7705ae3c3402b8fa50c8a4bbc4ab88b512be239c4aa92b526ba09b47d686911f321ec4a2b8fb11f0e144c12a8357155d07760468f77087a255c45a80571f4a19149ae8f4905a63cc432e826d1f5a1a447cc87b103b919760468f7712b6270402b8fa5287a3ec43d88a792026533a16bc2d7147a159c32e805705ae3d2451e852b1f4a4d7413886df0f6240547c046df85ae3d2436f8fb0947b01bc53f46df80de023410d820d0a5a064216bc20d043601bc04681938246062202bc6df00ae14447c98a3d14ce064c36f80570a5221c443c85b70d96211c295841108c602342fc85f70bf6166476b8ebd1dca10747e48fef1eae0c0c39c8c2730ee286a0c9c6df00ae14a443888790b6e))) (q (ReplayFast.packedGroup 6 0x632594c9e50fcd2c4e0548caa82f305b40bc820c87e70fcc589922c964f596c8694b25a422483c3d7920c964730741d78c2e964319dc4134b1f812602ea58ec67332852bfe57f90da963722844244b19842208240f44b0d96322c346554b1987760ee466141d983b207441064b17ac920ee41dd8c68962b19848ef4b13a486113c8394b11845e26222bac9e50ae92c3e3a3863e961b0f147414b0b8c8a401a584d193089e411a583c18102de21c2582c18102de0832581c17103060832580c303232d2bfe3d890dc95fb42fc3d890c295f728141064af9a182190485f48cd919a561257bc231034a079a57ac211042e0482579c827108d2bc6376959695df1dfcaf64aed902e4bb2575cc17186e0d6c6124ae986ae38c2573d66b1af635fc1ad8c1095cb0f64b49832495c7281c2d84ae1a96a2ab256fc8050b592b763a9855e95b761942b84ad9933615c2439c88110e61fa20b2c79b02c907860f08c1095af1b7c17546a3a866632433386a293870f444e183d4945b388c1de8dfa8043007c010801d0d2628b22d5c5ab15ab1b0c2494ad3903e1b5a54cca9917f52b461c88292956729dc2ba48cfafb20fc234fcd0d1a16340c6848d0f0f262fb2237c46f094603f4398869f09e502c604581bd007202c446781288b6720142d94a9b9536360234fc4e710ae1a92250c64710321a7c250876a8bbb0f8c2ee821a91f34c24a0d95808c3f191c35783f90b321ce447c861f12e222ec55941e1959a0782567cd8d18da35fc6c3845319d12b362b7856d1c2d2b2e503848f01412b26077820c958f05045224ac581fa18e2560d0af22fe06f487a4abd891e16ba55cd0b523620a6c8a64ab5a2aa42f414d91ce95635eccbd84aaf892a250a556cdc31b6e36c42b58db4955716fc2dc8cba955306b454ec1a9005d2a6e6c385691b090366328846f3102010c24a84d3099603640424a999b0e35ec12b8d80952f0e84bc24a958412514a545c3e502b608323dac3690f692a1611886cc826704cc0a182a6950708d4067820c947728ec87b4a8186ce5da253fc5012e41169628085cb2a45168e14295768ab70dfc98444c58ab6168c2d2821b00aa131253ec57d292529e647d8a6f854e0aea535c2af30c1219e22e886680cf019c031820c8eaf047c3ab8c1e94cf190c9594a558e620aaa523c2fd2c8d28f60e6820c945f026c1064a09818a08ac46b89d729422952034cd231a0630441ad8d0680ab0154034476d80aa1db24f7c055148d277e02a8a6e8e37015438d472980aa1ca24e4c0553089034e02a80d28d77015435d499f80aa640a36dc0550db5262e02a8e3692af0154776491d80aa5572475c0553131222602a98aa90ff0154c21487980aa587209ec055027921c602a96d48e9f01543a7474780aa1d1a430c055301d20ae02a93f8903b01548fa47ef80aa4b6a3efc05527891d4602a96328e5f0154397472580aa1fba36fc0550ea11b3602a94f28d23015448e411980aa0462331c05511d518f602a93a68c0b015497545fb80aa28222fcc05526f517de02a92a28beb01543ef457580aa20aa25cc0552595109e02a930a85af015496e42d380aa4b22110c055258d043e02a810e84370154444420d80aa08820eec22f2c5206320c9c0550e9e5962084c84125a1041e02a8069086d020e02a8241105a20dc370937b0c7d01de01c90f480af1914206405583260424041843d1f4a17ec2fc80772a2211040ee8f4900aa041c02b8f9f0a4a143c7f78fe5020a2a720eec86100a9064e041843d00ee17d42fd87312bb5015602a8083087a042420285fb0bf201dca888fe71dfa3e943988a9882571d34710408380aa3e6403b817d00ae3e7c292850f1e92042408386de80ab04ac03b887f0ace21c402b8f9f0212020c21f80550a8a083428c819304361fa41a887ab08ea041c40e863d03b9086e08480571f3e146403b8475020e17e42fb94f731861c942868101272a1924325901c8327042402b8f9f041a146428d819300ee11d408385f51e563d944ab803b0e764d142b587b31c0e3d4410ac7313055083603b8475041a3d6c2b3807700ae3e7c438887f0a6608540bd87e8842b041c2fa81470d21083603b8123041a2a2c39894f6841b042420281232b95064ec5280768257085404180550a8a015c7cf812b1e920b4c28d8f3a82570424041843f00aa15140958fa5020e3ec43d782d68257015c7cf85191f25020e51e807680ab042421f808300aa1b347c640e580be50ba041c567020e015c43885f50bf221fc2fd8e0f1d963a8c041877f0fd20d4450b8e84810717e42fd85f51d9601dc02b8ecf112e020c61d8d51045618144dc8e8512a262fa02ac4b90326042421f80e50ace01dc10d85f50bf2083402a8ee91d5e020c61f953d00ee01bc2fa85f906a224bc7474055821210fc072856700ae3e7c10d85f9041a015475981470bca178c331818d19720d4473c83bd27a50156084843f0836159c2028077020e11d47d2935d0c8a101c4aa895f12b62584473899b2602109c2ba805502563f2c3d7958b1ec9039603b806f020e015c7cf85f50bf230447018e17112e020c60785e501ca32340548d848327042421f8077020e17d42fc881d1c06385c0418c0f0326138c70c481d84360834a9f410982123e02231c62d0c4a1a820f0ce070ad6380a0eec10710e2) (q (ReplayFast.packedGroup 6 0x3db46bf44b19b4212c247ec3c9100623f26cfcdd3074a367a7a4cf492df236ba7d2c9e529c93cc67988d869f43636411a8067150609927cfc8a310993d467a88da89f3736d4bc58da29f335d2c4904f93864a0f241774f8d93ca2eec416821a9f130d8c7b98dac9f0f0e0c1744a8587b22a141e84f838b7e374a7c0c6e52fcd3dee63a83b51b013dde299818e91fb1e1447e4f7386be0d946084f7199020ef46e949eb874627aa461c32f0ef2539443a8799118623f27b6c3bd18d93dae07e818a9ed362cc25c4f65900623f27add78b1b9d3d5e43b884c9ea35b2c6e84dc598f20ef46e245d9a09e17648e34f4f9b720ef463a4f49876e0ed46414f45a08e09ac8984f43a2e6464c13890469e7b45cc898826d23253cee44c83ea8277050c09d4acf959e3042799d079088a41ca798cd7f1b1a449c6364f098ace4c845564ae18ace2b82505ca0b07b1087610e8f7304d63c226cad7c31b5a0d646ca4f2bad0e63fa554ca0515513c9eb998f268bf308742fc4f27a872216a792cd872f1635fa78ecda32cee36d278dc76d17253c5e18d85409e2b0274017458b8df2162a789d23520e209bc8ee482990522aac66185bb1d793c366a78d490b7e316a0f5c01903d607b40208a049e0b42f414b915482c7083c05081629e0300eca4785de9dfb305c64483bb19293bb61d68c88990f5f4c98e82972fa10e3e1c7811b05dd2ca61d083b9190d1cae37186dd0e561c9c4f28b29105a277a772d18f21760a5c8a94ed7864e53d41774eb38c8a3f343454e7385d658e2737c7e7030e546a72cc3d907aa2e1616d8b849c33159c9908e3c971b0f641ea8b8d1c312ac6558856f0ad239141ac8e909c6f21fcc24863e96632cc48574e2d807a428a691c26d226519be37e866e80d3348c0344e278ef26072710cc6718aa0d6c62c4e1985b60e6a70bc3950365384e58681a504d1383ebe3904c9c070c54ac44e01afba430414b91589bf30a748c44aa995520f5234dc0530d3537a604e8a0709252f365e6898c9bc734ec1dc8c629bb30f641ea830d175d32d664297dc821f205c017810f031932166308c85193e0ebc65a467b995e180c135867b2da1152e1fb854a9b171b1410d4371a6220dc445e4d5b9a6a5e146a44d519a6a5e2c6a44d299a6a352454b8d289a37342469a83531a35335645387e511023352692c09b005d342e1388d03a3a642fc14d915699cb35b4bc28d4099ab229c3f2987319a9337691b907b089e497a66ccb810b3e0a6c5964cd590ea2182666d6c323e652da663d1c704e2413a034c06918220d946f14cbb9a4a35041ad8d70995f460c857829b228d32a62be952699275ed4384829d0a91323e630976c8d4f1a9c29e4c8d84b200ba642c3a1077632a2630c3b9078a0eb472b426984d23a0c1d78e4c91fb228c424426987760e84730425584d223f412a4c3b8e8e1b7c1934c1787660efc1e08cb498273b0471d97991979035e104821701ae06440c680410109303e04d966e97cb15f43d48b6d8e8e2db25ebc6c90c7d2f56105821903112ee61ec8bb907a92f4e3a886a097a3026c1494bcf9a5a1fd46b64bcd808a063a5e5c8950f8124fe0a1893e97931d1c3a7853c978f0a1c1ea4bc585b60f52090c30d0632048232dc65b0b7e16e466c4bc190fa21bc3f44bbf8cd261225d9c3e30436201e21388069437220410c8562827704ec01749c5938a286a59ec8751765255e59e8956977727943f24bb9861a0e6a5dbc5bf195d2ed635d86e897671b245b04bb1aac614fa5d7c80d2d112eb63d8915a9753198432f91da974f194cac686e897471b9c3708b6097434e1c1cd458b8dee28942c54b9f9bf61d7474d4b9d9d0637d43ae8e809733156443045798af215025cad8df25a52e4e02a8438846308c40f3483d90ea0e0c1a74835906a20f25c8c6fd054602ac1f386dd11461b8c4198b8f96c2086a5c6c87507060d2a5c5d18522ba0bf487a4b81970240ac2279788970f074c2594b8586ce51225c1c5f904cd2dbe5b790b29703437c871844920512df619f821a82c307bc0b04807900e18fa5bcd4870f4618fa574cae91d352bae6128aeb2cee30d25b9d1012dd6472a527ca4f21be11148714a4f8896293a5b8cb71233211148d04b71889610fc8d74b6fa16a110485f44d789ae4eba5b6c74f0a7d28a600d8a289017202c31f4b55852618ac5aa483d907a086a5b5c5e309652da68f9909296cf1db421b4b6596ca447c81e844322452d965b2844f088240da5b2d0350892446a5b1c3cf07b220ec56b983e96c31e943d0863e96bf0a8c05583e7050a0e1440b820c96bb0a4c31982ee8e030a8c05587050e022d6e51287bc96b31b0c10d4b5786360f625aac6330f512d4e44a88971d7d2d463e487d504352d3e8ba9181088245da5a6d1c7233a11048d54b4ba09e471c5a4c44f23392d1ea1196c0968b611c7c7844f2d7d2d0e3d4821a96830e141e74b3f870a026c7e34b3d870a083259dc2a301560f9c41d86e10dce1d3c31f47e1906620ec10d47cf8f9e1f8410d4b3989a247ca59bce2d06ae3a0259ac3e7102e2a0a099c209042e04cc0c44b25964a2cd493087b324a92cd63d887b724ad2cce11781e4966300ec5854b2f965e48d4222922c965f10fc2259242965b49f4b2f9087088242422cfd05b165a167c82e4b2d8882110c82f4b2b8b12) (ReplayFast.packedGroup 6 0xb368a98cc7241a087c0c78123254e05041668f091b2a2ab45708207046a425c8788fa7028e21d41638db718ea36d46d18c010a42146c6d98d8125f25d742dd83b512590b360c79153316248340a082af059a03e468542cdb162483415791531a164a9c10f818f2b7a525c1338087004a18b432c8673296a051c8d18cc700d207841759183208a425c8ba89f9230245dc8ae914707ea00dc4aa86d900a608fc16688aea41b454c81f4581862656ca26bc7eb0b0214d426b51ff8cd63e848714f899ee63e246bf4575879e0f641438574a3fb47e465751fb8d22459a8fcc14700d147de67c978b19dd47d6383885101b660128f8d05d22cd40d63198497091a40d28a9c73122a5077e0ef917ca3df5a94219962b0ce20d328e1c707238547b627595bd09a210da663ccc722f92da625384d116d144ae89591c8a3d3413c22491aaa387036c15d50c798b62fcc6a48d4f29ba350a811cc35015232f2135d1c3204609c413590c689af135c23c4d0b9a1632ba8f3c2af3161435e14390d68f671ecc3db91d484c70abc13151e384361db43d451df803a06cc03351dd8526459a8edd6d11e8a0a74810826b2151456e26980ff020d29668618a5922b50a6614c9146a39f19143249228a387434c812826f218945568aa9182a3833d0c85791b1852e451a8cecfff05dd466e1c581b2a2cf0b1c8b398b0a333178c3c28540a2cf03c415d4ad992b61ebc56c51618bc615028aad8bd22e5454e97386a4a2a3252c3b5c90704e91d963b586150ec945362668dbaa2934d6cbdf87ed103a1e644f29219050e238a8a2c4d3058d44ee04a913385665ca2895d1530532463a685cd0b0c05449e9539219302544962de8c42a2431cc4a7f5117a9fe0b1a88ac5e307b143c696992a70aba157c3399218a1d31e6ca7f47c58f3a53fa10ec21d0c9e1f443e2971d0d42086c33590952da11c463678710a1cf343cbc28d0683bf077c82750e59ffe0bb2871c731058d2a761ca8397050a2a72867d0cf1caa0ec475050dfa1be3a0c1e18caa901f1f543a3880e8c4b18cc3124e7f9d021a1473f50df876e0ed466150dd9d0639f42dc8e7aa1b73abc75a85b91d5942ae8e490ab2175435e15388e29e2b1b941634b21abf62c82201c39b08063c52855c29d231d38068558e00901f203c5a85091804a424410650d5a34a0bec8b04a3bb20228ea867cca71965432e41b882d171d10eeb92843a83b7076c0e9820ca193091450241d783ae073c1064b3d90fa2cf2850c621278d3ffe08b8ffe96e31be433b4b4d96e22d32118c1a704614136878915a9f0f3e1c82642318b9e08c284fccf12cda33f4b729278a12f416490d50958ca61aec41686e88b4f169c2595091869e06b42a850879a0e5e2c68750839c0e5e2c6fa482f905e200483dcad5096541ce4508750a0e3506c9844e09982241c468486851c1141c6344980896b31afc5ac48cd8d622332833d8e92325417e4188f8ca0bb20745c1505b878a0ee46ff4e378d8a1b045a847178e2e38da82cd059242e10fc90f5059888a112c9094f878d123e1c74f504d9f0e34f27a7cf4f1b45212e450884a971f0f945c75041a1d206ec892503d8f4a50c281bc62b0c461a825e2c329178a0c927f2c6c5299a3f941494e2d807638b25dcc87704722ee27c6c87510d61f92283c50715bd338e1de8e4c98cb22847c646258c4a1ba2551caa319c61a2463250358a1a14da7c3c6870d0634fa7a4c2390fc1305e44989c68dcf440401c90ba8cb717f432d45dd914e1772041c6e7010529261dc8a4894eb056c53a413d845e04f255ecabd2e252ca660b8f48957b0ecc59441c79132071a34ac69530452a0e01d95d095031d547c34a7f901229fa06cc0d908dd185e3a68616835f06bc55e43e787ce2a0a518c15b15011b8e22d8a30871f1d541c746dd8dc61b740e1863e8bf3091c2fc42538476094a819c89527e9031e1dc80c6a01308bcc05477380321dca6e2cf711b59369e6e28da697af070c5eb50078132026c3f74a89802e20aa088c32502220ca200ac01515112b3e6088acf1b0e15bc6c04c91a00e40241db83bd192140ae17d916aa05334e420e8d369fb33f641da83c32e723a8280ed75d11223a82516ca2d19210086453871f0042086a80ad747196540266fd83c31961401e6708e9d076a388a5cfd0751ff92cde5cf8e9c90e72cdc1a9973e8e9f1d3c2b045758aea006c439500580361fa27ffc11b04193ff67868d4927a634d22a5c73b0a953f3e62d8d4f077a34d23f3c8a70fcd325e659835d192d315e7e78c569a2f349c68b835b1a61304e6098e7c994b32947fe8dfb0752394a7fed619076a37ba652ccb12c3232927fac2252ece42843c78d1c9f9f5d5c1de83a31a65315e6348c5718b137f67e78cc0839337f40e44fefac42463a7f3c78110b52ec65d883269fcb0e341934fd99fb215bcb988cb29fb332e42b58cc09fa71d4c2b04e61874639825ebc85b17ad3f3e6508cc3060e32627e6cddd049238d27e5c5390232583a353c6a70a813f266458df5077a38327e2c9931cf52dde5bb97569f83368c6db83611b013ece6db8da306b636427d8c7a7293d3eb6b338c729f5728ac0ae858508ce06427bdc3b719fd2b26220922681f703ec5644f1d9b463dec78e4b7996f2086a798cf491e61280e50185f49f4f159c5294f6d9b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc4950935b072e19ecbdf98b1300e065c2c044d9812e0b1a26bc45120fd0e6e04b8083058e4db40ad815d073633e467e8cfb19de33ac67a835b0ad660c21cdc097058e4db40ad818f073603e48fe439bb162025c1638235031e0e6c33d8b6288772d7c1e7439b812e45141cd80970092020c163833126da08d40ae843b09ca3864895909e88774ebc21d91668737006404b8083031e065c1cd82c726da13640ad8690873700640cb80970092020c0c7839b058e4db411a815b02ba58ac70c85b5213d0e6e04b92e6832f19ec0c78605012a08d45e6409789a2025c27580490106063c9a781970fd65efc9ad88a729fe20743cd92a10aea0e6c26b872b1c020c7c53b954489af0124bdf867b031e135c15d98b08aeb063c0a08197009253fc3cc97bf114e4d6c40e87eb012e070c0c7934f31621d2418f96850ae91d263f592a126b60e5c2c0d365070f14d45384197831e0504c5886fd0cf60e1c15d80970106138c8f98581073a065c390ccf919fa33bc678856f2f09065e3878caf032e38f4a5b89288b03025c0248083031e38043488cf1296e370c93b438789c61cccc5882af0dfa070c024820b0106063c390858120761d241c38e3c8e930e748be80692f0e0c7cbc298ef1a7d0e1e0a383cf07b20a1c1c3940f16f11c8604b80490106063c34896a523de38f4855927719e11a462da832d99f233f46778ceb065a33c22dad1f922a9025e268818f0cf613ac30280490b6a5184a7f87990fd613aca4b80970efa1c9a2dac18f0282063c33d84eb0c0a012404195bd0e46138cc5882bb23e6086471e8b69095f5bfc6ad421982ba52dcc24826681af55046f8404980921cc48a9820b0c9a086416396f106621d2427280d68433090c35e95d93162279445082b30fd2425410d4049a1c60cc48a996f10e92012439888210e41065e3878603088e2ae2024c18f02824d3c10590e3046a086441086d90e62454c257867b0662063c121804910a6132a024c0490ca24d3c10590e3046a086441086d90e6219ec198818f0d2219e404185b5118612cc2db96710f25012687184d304861cc4410903722a62794c5890e30cf608d4198820b031e1a44b7882190cf2020c9a785b51186065c02484a3166a0a140a395210a6a270ca748ce91a1a34242b490aa9187090c429c09f1241065e04186790e62438c33d82350662082c0c786910b6a2084121903722a62794c5884af0966065c41a83d907aa050c5af45b599f235a46318d3b1bc62bc46aa41978e622084231818f21c619ec11a833104161a44259851b0b6e090c81b915313ca62c49b681572de209dc0418123269e3ddc4dd87e90b6a22840a3814505d62a7494b8b77032e314a3c9cd431a96232462d41979a564b540cb88e910a6226c49c837d1a5d0866398815d26da0b1a105c20b04320642395ccf919d633d45f58cf10f2633ca393c8750f2e2f5a302c243008a0254aaf88170c0919ee10493dc843b638c5fb41df9a1a30442b58d0e8107020c10f98b3031e4d3cc5881df0fd65efc9ad903f055e518433d81091e860e64bce821d058e0cc47d0905d11425df210ecf4303861cac642821c8cf762c40ef818f01061fac81f82af198e4d6cbdf821f31664d3c33d82c72de20cc49b692a120ba05741cd88a107aa3d0c642979d2b6215a46d3467bb162077c0c780830fd640fc157824726b65efc0e1821f31664d3c27588a729fe207482e879b254256f41cd8d0b0cf6087418f83ce843b53fc3cd8cc71e8656c42b488c31b4d077e041821f3166077c365864d0e4e087481b86a1137641ccc4f41dfb1664d3c8ff81de8cf7368c6da8d911b620d64b3a89e083bf063c041821f01ae05040ef98b105622a5c11a818f2f562b3a0efc67b010663240c781df043e035c871892d09d64db4231815d02ae051c29a82eb252e2a6a06bc0d709d61c86257916681af62c416380d70e4124b633d818f3166087c04189f903be62c40e1934f21c60cc49b6823502ba1b644968a9b2ce2368c63a835f076a45ca496c18f127e0a1404f84b30b6e59c4bce8f452f5919eec59821f031e020c4fc892d0cf62a5c11a98b105622d8e0a38acf879e05145af4a97b1620acc0c7808303860b1c34b8693028e15d24fcd8b1008a27e42758331046a033c25791fa93f362c416380d70f961c8639082ba925b476c8aa46d98cd22e4a257cbc10c9e5c72166ce5f1d022a5c7604083b162483415781c322a6087c0c78cc7059a020c02484af028e050428f849d21e2250c0f0936d1e2a24b2041c2cd0106056c9b692fe81070b348a98cc73162483415b82af043e62cc0c7934f254e05040418d95155a425c8788147026a360429081ef16c64a5a041d34f031e62cc8a998b1241a331c0a082cd056e0abc36c89f909d63e8431686732efa1f8404193691e8647043d9937693f34bfc16646d9895a0b368a98cc731624834157821f031e0b344fc86d91a1527e6556851f21e11b6625382cda2a6331cc58920d056e087c0c782cd02b64a749b682c70db22ab497087a70f86051caee8725159e24b61ec8b291e851b66166815b26da0b1cc58920d04b6454c15782b5043e62cc0c78d0b0c0a025c94e8d0b0e16331c0c781470db222bc8f68b4c915f3dcc74083631be91b668d19183208a47948ba8037089a4bbc4ac89cf0da620441ec97f31e85) (ReplayFast.packedGroup 6 0x212c41f951a9a976374969836c9a5f05742b08a7990da34ba16fc2df14f134be43a887d16f134ae95282eb02ae062a5f7cbef2321338608e97ce998f415c8ea826f228532ee82b82fb2085329e89b91652372469c44391b48bd75f242f54c9d924a432a551c1bb1545325e2b18a5310ea385a5fcc08b23d52fbe81591d09733463c8e582fb22d12e4e43a887d11022de25b4d19121ee06f48584b278f7a2b5c51d4b1f82824de2474cf8917f1230e6df8da5074a366a422c8e90da91b5e13891cc8d1f422493f926b089249ca2e2c09b15a111f6362838d08fa2472135c26b0b47163c024432d854e62c2187c141147d09ae5b4826a85032c7c710426b8e5a1a3c135843d0b8a228c40888c30e62070c38584d10b4612cc18794330f4a025c43a87a1272e2cb45c0940f0b6a5c3c9c686a9079e33642cf836f0dae4ae4140430f8b8a168c46184b30d1e0c3c19680688d1f0c3c2e288a3118613442d184b329122134a19880100d24dfc5c945a38bc61712187c73104d613442e288c3061e168c3478723005210f445198b30bc612cc19683cf10062e64392432d87924d945c9430f8e6209ac014906f11862c9c21e870b09ce134404b830f053a40fc196430f861e21125f0c58d009109ae13584e709c61cc481f80490736159c5f0467b80a2198433d426b91861cc481f84eb0e1609ac271819697db3f3c7fe4b1f992e0d941ac8c9c94e329c47a848c997ee2fbc1ab8bec84d709ac464460b8b1201222e2c4e70c16138c26885c5163d29c65388e9d078a32c2538c3bb077233822e2ca710e62171404b96ae963f13ac58f4a638456298a647caf128be408a2e2c43d09d60124710821d065a32ec2b383c50152171258fc197218d29c630580490ace230c39884eb0e16139c4648a7109c613442578029012e0cb458b80a919ca3164b678c62832f065c67848c9964e2322461c4eb11860114a4b8b1f01220124c59817891872a54632818f0ace1cc446184e309ce182c2578bd52d5e13ac26884e3114656f48f68b670c56200cb0548c3952a230c632d8b10e460aea461c60b09d6063c2b384e309ce13440868bd52b7a028c398870b0e66230c58b8ce518ca171481d80972d260fca2e2ce21043a5e1c2778a6303f61712632c84500520af45b3410d9a6a353c6a48bf3021a33c25c9d8b10e462e4a574cae9182237ec1ad8de697f333bc67e836119d12f864948cf11a520b6c81d4bdd98e65e2c63e4ae995d20d4c1b08e4896d308bc0e18b6897b32d84a194bcd8de634e25bbd6790dad21ce4398b76945f02645174b7796ee30425c9c13305752dde6f2835b1be92db605c80b5102d2da60a088f503112c3643894968f77044c43c426984d2368c6cc83a51b711ee65868f4e805300a43dc87ba96c71e1497c457b8af610d2591cc8f096128a65148724962b14940f64a2983861bdc37c8a28904320846748f7b19dd2c4e0f484ab03c92c2e45f8da495e32c4c6124acf8cbe2c5254dcdaf2f163742393c7990e4d2116907920b20c6113c4224a978af62db4a574027804e103a543cbf12cee2fd2538cbf117ea63cc5fc4a2197ba5dd45f049f9a1be3f224e1cbf117b20ef45fc49a1aabe362cb0548c99192434a49fcbff2f163012014d21700524192496c03b25c51ac635892e291df618425948e9a5ca10320b1c21702c5232681290cd006e23248624139841204e40f348c98cc223223a4cce90e923452464d0d316164332410c8211a820ecc68a48c399f22fac6798c5129ba33fa457c803079d214e59183bb10a5220e33b8bb290a730bc1d08c2290930ebc1dd8e4e908b483c831920b23b200dcc73482187820eec683479399de5e1467c4027a5ca009a3bbc5bd1de51d3e293852506511d261e28c528e5716fc441471b8a4a212214cd183053245ca35ec56700911a467c983288d1f4894834844f242919ee9b7868e8b6b1dc43c0863e8b47168c90b845120c9168e225844d20d916066a48d3518b6351c2dd8a168aeb2efc31f8a210e9d13660f08fd919210e6e4578d351a120d846a64331994e433a105c01f23bd066e6ca979e832f2fcc0548c5a8213352c3678d4e80930124c0084e70091025e8f991ee81073ffc1754049831e012404b8083032e04243f54197832e0cc427580970092020c3f5865326b65efc10580190336319445086bd23e1066e0cb84eb012e012404187eb0ca65efc105934f2efa57647d091668213050408440838336020ca30839b073a314467e8cef19f2025c0c78123028e33a41ec83cf06c221144d0894f11de5e4467b95230a022a1c67a439b8336020c67e8cef031e31440a38ce9076a0d848b94197832e0b1a0cdc18f028e066c9b6815b00d2057404184e51c7a45f20e4c25b2865066e163819b0dca025a0cdc18f028e05140a080970d960124041812307b22c5c1cd8b251ad6319c6088d3f1ae207248cf85bf252e227ca35936d033662c46be8d650b4634c21cdc18f028e025c1058ba70e3653420e4cb171ad6319c5fb8d3f1ae202a42df81c92821065e3968097a8c201241cd97bf0fd619ec0c784d926da62c4c038097063e0f3c1ec88a10eee452204bc04907365efc26c818f0fd65bc4950833126b6025c1058083269e0e5c0cb916720ba228462b80f91c0233e46288cef289a33fa0cbc4d9269e063c024839b0fd6)) (q (ReplayFast.packedGroup 6 0x90c5a1824305e208d40c58157286a4d4c5459527035e13ac94a98b104c617642748417094a12542518b5f149a1c2429d89ed07aa021c6638e0f10220d2432383f90d5e143440987351df61da48b6913f220a084c4f34a7b86a203f434e836b082213acc158a7a9687011c04a8a4c94f708d40c581592a4e13a42698e3d086a49dc6a84993a3aa441499a916c92d347a4228844520951f7e67e8cf519f215ac3c9476f8f5e1d8a34ec1af01fa1dbc11a943526a62a2cc6084eb06da0f641e788a110061f7c235869c8edf08d407e818b02b250d49a98a8b318206bc275836d07b20f3c450880317061a743288bd28d3b62c415180ab0f7a546c8b38b5f050e10644f245b19c7a47122c3c3e7316106be2948535035e03f40c741af8a5214bc29a81af20de06bc2978535046a01ec03f80b70386290a130cdcb1ff906be07e85290a6a08d40c5815904c21dbc3bf83691a5614bc42b851d31ba1f543ec8f6b0822105c2c385b10032293426981af086a3fbc59491911052196e4b491928b6309843bf8f6b07b1161e11a835109d6070c52681af07b202348c885871041023653d88291eee023432d85693061098627480fd04c11276b82977d168509867b584eb0d3a22b418d8019082260ac1b383110a5214bc28e85350caa08d4c60952726a6062c8348159132638f424e8cd113da63643ef8261268e0abc1c9449d89d622b400c95230b5e16c424e98d310ea21dc8038261055e32d455649938a5214bc8e285290a6a1a7418d801920d20bc425284952156338a4b4c4511e651a767b586550f121f0c20885290a5e14d4274869c9277056c0c5469d89d61954850869d0f1218ecac6958906a21d6c202823506da2e241f2815b1f42062c108806f127625a40f08e3d19a2473477d8eb10d0e1a147638ebb13263302668c8290eee54042b68eeb19a23b7a4b4d1c510521ddc4b491c7197e540a4b4c9690cb541be05b9008a0d308d402380b38166293277dce3d1df61a147564f6b8ef208d429487850a6a0db40ad8f6a9df73afc773856d1df5419665f8ead8d0e3b02669c4950b59204e669881292d31a0c4b487be99a715bc2b58eac90273aec40985bb19a53aee75d85691dc5418eba68cb29d5b32e42dd8eac8b0f50d411a93531516062c0ab861702b263040e189ed149a63643ef8261268e0a142c34d1d8c0e52544d88d1d13ee22f25d9c5bd0b7e358a3ddcbb30f75416e683945f1a1d41462e781ec9fa729bcc584e979122181a614cc29185616e46174d3387420eec6994cf799ee33e42dc8cfe976f2edc74b44f78c56096ca8a829309ed3bf6246863e9df300942828fd282c352dc0b04ef38c8a101a656d0d5230d325682d8efc98132ca477c4ad79de62b5a601ccb3196215ac6564bdf980630142dc8c0891d71e9447541c193da1524bda8bdf025a070464a4c9d93da1524bda8bdf0382553a5d3cba70dc23272765c5ed0be217cc765504380fa2932815c2292a32038a803c21b0cee2012443d253240649349209259110e4782782d00712411b5e36b905095eb0aec57a8a6e860345fc8c8830123a136866d08f05252e0f8c36f5025860a577494b502397265bea6d0d4e906090f061e08da09b171cc46c54be5912650922d5c09d0b5528264368be48a9b1bb4504424f8bda1532109c2fd049d00861098020a03f5e94bc34e6f914239ba5a1c6252fd622b45a150159aca16ec6b54ffd9ba2371c2de8c7c99b7506c40094a51f8d1dde3bb8cdf19ce16e466d4f05860a598494b42e19e0a464216fc2e105bd327e1df8abd074e327a798cd8d18da16fc6c34ef99e623ff477e4e57a266086a1e0c3b3074e0f0472b47778eee16fc2dd8ef89ffb416c7984fd99fb20efc1da8da89fb331f41d98cb0975b46c48b9429795fa2eb414b8f89232d2eb65d691569f93363cbc58d929daf53e476b411b85d60ba408d93689ddb2af46f58eed1afd0ae615c82c496033becbc58e9e860b0c147e48b0121ed3f2618082ff22110c168b99185060a43d27d3c07d005d2e4e4368b929f2708acb6d4f898f62464a7bdc87d14dd0d761b2835d1829308ec0c83f097f33ffc1734be9a31e5bb48804bdf97f25ed21d1d77f17be308c1d18be8997732ec6084f77825a386a7a8c05f0c713d3eb4181e699c744048db80b12175164611b85910315097e56f85af04be281a544d72d15120b9a5c4cce306d92cbe5978b8924613d169209259088248ca78ad7c9234a190c8d04f0986760e0c10d4ef387c60b9a1c4c3d307c608341c4821a9cbf14dc72f850c9ddf239c0944e61aa263bba72fd7610a81393e6a798fd1a9137b67068e07191664bc6f647778eee3bfa710c2270c0d378e6b88d6b0b7e319a5d8cbb12836378a17dd16d23260bec8ea4a93952617fa70cc25906d9385e2eb85409afb37b46fa83a31915338e5b08a6094e7084410481e4876329cc6be8ce306de0ec45394de78836583265dd73120292fe666382fb197644b4137916c8bd7464c8c787af232d02be8589187007642c48c385eb12be2344057958517f1379695081ef0a7128de51d90828ddf1bbc4de40d581aa28da1cfc39f1941173643785cc9bc756a419340d190da03426dfc94303152986530836c9b4f4a9c4f647558eaa53c26cdd01f13d9365683b9233089e49626c5c4712d3535f67308e82907f) (q (ReplayFast.packedGroup 6 0x105c0d784eb064a01ec00c92971402084c3528e0904c6464c81f874880f70c9411a8a95270e62c421d8a0a808f137403f804700f618c236cd8b3041918c60e18ac689bb03e426e461ba0b62dcc7c7902f2d1e114436c96be89bb011c0a081af046a10442f2841709a65c04b4f900915ee58a4a5f8495094a15f42c7851109ba0c3486482ed2bf218b42a5c4332e9513760a097012d3e1794804858f0afa159c6c581a3042208d4a5f962915ee600c269835109d613740e1808d31622914b5f91cd0a9601b43e982591a060db48758a9b23aa20648949283016243b22a5c06b08665d14315829315e913761ce83512f5e13740e1802e89bb13ac1ce854b09ba5d2a2a5c3510fa61f7c3ca8d032cee3e1a26ec4eb00d610ccba2862b23b90bee321876e8443077c8e9864723a9077e321864123ad06fe4b4861b20a504b60ef9086808f104402340b39df60bea023c4e9035e011c2988145094a137442780f901e2051c28f817b026a05ac0bf823509d662cc110854b025a18c43f88a7b1c0206fc059876909a623fa059c0b3239906fe32881bf2e3a459a059c3510cf202ccc6e87bd1652459cbd694230cb502ce33c80b3155a43c44f64a7b8136466a096c89d1c0204b404d8aae913b0d447988d87142e35fa096d8b31c02026c89981b30722285444e812d14f6089468a489d913a473250ac5f50d49227633c8e0906d23254112905a8c6306bc023814702fe051409a85310a3e03e426e854b01e208d4c598221094a213c00c817b02d62fbc44e8a15155e380420a8495160218c456f4b01882a125456f85ad0c563e346978aac955f548c9b28293101216b244ec0f901e2134c44e88ff84c229ec00c8e0111fe349253dc36925a6334247fce0104c601b46a58b29312a464a44ec82908a22ca4823454b894a213c855854b1732471413087f1a5ae334a3b4ccf71052372c3438dcc8a97213c6c68f3125164a3440d925289bb03c40238145094a051c29881af046a097ec5998b11fc60f3c1108803035a097cc0e836c87ff3cc44f6425f91fe0f641e795fb16be06a464682ba811b0ffcbc5854a808f1da4c58804709ba2a841f28173046a03c410681c309d616342c786a50a22061c2c4857d0a46159c1a881af082a105c25284950fe2213c60497b52322508c19c825f011a5b0441447f187b20f3cafd8b5f035206b464691668d0b5ebc34287959ad634ec6b48f3b0d0660623b4c4eb008e1634b4d80f901e213740c381730b1e16242be85230ace06bc1a8823509d662cc106836d210e12bcc58876914760ce419d84a5109e208445687df11120acc7004769879e0e041c28b4728ed1a168cf96770d09137627580470b1a60ac1b3818702e6163c2c4857d0a460d440d7823509ba159c25384eb0d3a0c9c07898b3316208341c787110ed20adc252884f115a30ec2fc87a905b11da625299351b36213c1128c828e231c44b3b854b23251c461ff91928d3b09042579781233e5e2c342cd391a7e3e1ca4a44dd894e011c0c3858f0b1216342be8567252a13741ce84eb30560d9c1a88241094a134c34e96770a96340c7e486851b591a761ff8d03182637046e68dbb2ff2373a342cfad1b45152e7c38e7e87ff0ffc7568b0087ff1a243428ebe848312bc1ff82412e9e5f5a26ec5110b1e16242c6857d0a4606bc26e80cf316113760b98235029e090c186839d09d660ac1b381870ace0d44c598263041a12941c28c0f01360f549b286a90c56188c3ff939715be086c0d9888b0202007c21c83ff0a921c244f68cc71c1e191c045854b197e1374b3b90628a9745b48d7854b227d13768328cbf16010ffe2578241233e59dc7c38d1d1a7d09066b58c631a7635a43418ff4808f03e4023408787660efc6014083853a42fa023c411048208d407e9435008e4d4c5459527318206bc27583ff094a021c33c86512e3a118c35285f501061fc451d8d891b0a35ec6bf85f10f2a0f7c44e92c50dda134c6c140878482021c11a80fd031650d4023801926a62a2c0d784e91402128c109853b04c607bc64e988f03810ffe1208087046a03f4a1a804726a62a2ca9398c1035e13ac1ff8463094a020c8558a3b09d228042518c952322465c8ca88191c46386c2b48e0c87ff1294112424188220dac043823501fa062ca1a804700324d4c545952709d660ac252822509d2084c55682630bb1089670082631925021e11a80fd286a011c9a98a8b2a4e63041a881af09d6021c33c846b0ca25c7423181bf30561a9425285f522ce020c3f882771476341c6748d111a1a314c684963b044a50648558569129a0ffc6828d0f13ae1bb440184dd0e223852043c411010e03f402381af286a08d40c5815726a62a2ca9398c106da1a7425282408d3b33a467a8cf1164e2fa42b488a919f10906a1a935315160db47c6818b02b2055ca9398c106a242ac1208b27147622844548d2b162e2fb431684390cb509066838d0d18a634241dc85690cb6343c4548f1a810f104411a80fd008e0daca93835109d61294120808719fa33d46288cfb19de33c444c82250ada308a120c4eb010e02ce67e96e519e1021e85584e91c79011e34e830d06d608d407e935309d61044c158a7b010e2ee43b4804722ce0904059476981fa1a741b5830d082213acc158a7b010e08d40c581c30427105c5574087846a) (ReplayFast.packedGroup 6 0x33c1f3817f1a96148412f85010a3608d427585cd01a253941b683952bf20f948b3439580da05fc0a3814500f6352c28d852102d60274c5880cf07ce097c06894e5296a2984170c06b0cea1394269843684bf0a8c05583d9035220ecc13836c81a7365c1d48c72813b011c036814700f605ac0bf809d3162352c1f3851b0a0213ac27284d3096640dcc7b409d808e01b40a38145026a01ec0b5817f046a13acc588d4b0546033c1f385210a361404055825f109e034c3e980af013629ec0e0802f104210bc04e40d380da05ac0bf8047028e051409a807b2e1a62c415180ab1a96148432b88fb046a033c28d825f09d6459c60f83e7008e08d427284d3096647cc0698c9684bb31d46db8db51b662d4c1fd40b7a09211448d040afb1620a8c05583e709d602ba03dc4e500f502ce53b94e480f713ac05b806d02d6070cc5883e7015e01b405b807b09d61a940bf81c3316262cc05987d90f9a40dc09a814504ba1c642548a4b107e29ba12ec06d00f613ac352804702fe62c40b583e70fb209742e581b10966338429b425d80da02dc03d84eb0d4a011c0bf81c3316262cc0598e0108c61f641a88e5f0b6e59c4bd640b382d60f9c0a383d9079e200c0d685f512420adcba5407b816e01b40b584eb038662c41f3807b015f1f4c04d8f9880f713ac023806d028e05fc0b58145016e08d40e180f131620f9c2d498b3026a037c26980b306d201ec36584a909320b847c6884b0a6e09740f781b1140e01340578f15023241d46f68cad0816411a170c6530ef21f543e48bb484bb3e3472f884b0c4901ee09a814502fe1c045378e01072a0b842e58a070966097403d848d144a14da1cac36902fe051c1a892a1071e07bc58d8537113a16dc59490752f590b86700813502d605fc0a382e10366034c5b58387015f2c8c83a80ae85c3284c0d6839509260e1c7c640b389d6070c07898b10b5262cc1a8836d0a9612a430d95f904b2096c50380b3155a424c78e40b39dca0b840f08cd110261b842da80b28c375d2c15d9477005e281c43e9581212214da2a5ce01155a152a2d4c3d9079e06a4b968b41175e0db4577832f0bc6397a2a5d0930e1e3c7205bc06d02d613ac07898b131660f9c11c82b3013602dc81b8ad1142902de036814702d662c41f380f104722d0415180ab284605fc02384eb016e152c26984328a9718843158fa50dd202745948c95113902de036814702d662c41f380f104720a8c055809b12420db426980b6884b41d4bda85808513136460440b7886602dc316838b2bb908e6a1182bb23865d120abc3f302ad0566352808d0d0a35445c08aa316c9055e92f923520f21a6c921411d9c9e3422084cb8116ca00e466c859f17022334596409daf6a41d46788109232901b611a806d0316549c023804b09d6139426984e92c5602741b5982b0c6a293408e809f06a262c48f38289050a05640ab84a90a821e143c386e882af2dac25985b702ae1ee46428dc32125056618d916107a9055e1f997b5205d027611a806d0316056ca1a98c12a4e011c02584eb013a0064526811d013e055c25485411f96194c66d95d882af011c11a806d00964d4c0c5815702b6027400c8a4d023a027c25985cb0b6e2dac27484e5286a6304a93835109d60db4c5887d305120acc142880f17f22c8c353861b142a5ed208eca4d031605640ab94352a4e36fc56584972c1d02761ec916115de0db2036c1c309d60d442c7858d0b120274c58856706ce15f434e808d02e60f9cc59982b008e134c036811d0a4a1e143c38711093a29c4112978b153647342df8c72823b0c9c1c7811d095212645d8411d8ace0234c598403140208942db88ad2f5a2a6c8c988610d1e206c596406d89a613ac1a8858f0b1a162411a809d3162033c2b383670afa1a74046817307ce62ccc159295008e012c18d830d084a12a459f853f023a01b415b8239115a37640c942399e9219cc59d406d819e29bcba2823900da2aa2212c4030bc60f541b78992880714fc2598381823a01ea0d4c3cf070a06a40d68381191a51da04ec4eb0b1a163c352809d0a4a134c0b985890afa159c1a88047046a62cc55098b107ce100c3298ba68807033c02584b301a616ac20184250e9a3ffc87288f10362435cc7b4425809602dc54e843526ca3804b578f1c880716ac1e78385070202dc201418990ea21ac84a4119993e3bb204ec0f109d616342c786a502e616242be856706a202742f18a8518121c44342409d846a62cc4c584eb0b1a163c35284d302e616242be856706a2011c29f811900f612cc55088f93162027451d9083016e10d4b5740b784b254542a5409d879e0f64419883b167e2e8c16c82b72e0d01ee04e85a90849011e03d80b7046a011c03d80fd028206240c785232c5116f640b8921031913769cb83d887cb0f945458fff14f50906034824080f703f403d4191aa22592c3d198f880f703e40238be100f506260c8852b031106fe0df927686ef340c301821388922ae203dc04700f601220d7ce4b193616f4723407b894a13a402381af046a159c2be858f0a564e8cbfd807b048a0ddc109443b9ee20eec1dc8ce686ef13ac3528263207e0ddc1828a01065238243a4919286ef09dc16484eb073a0dfc34e901f050234841bb8d1680ff489c8358449243901ee023852b274608d4bfd858f094a)))) (q (q (ReplayFast.packedGroup 6 0x199434c8715143a278c051897f097a11ec28389330e7d0b0e2ca80470e020b0a330cc510b2a31f444d804717b608ac37593392b3a4c6433c870118d519360238c7d25fe19322b2c6fb0e0e4bec2728bda855b31dc3838c6b01860ab43308c7c89ab15acb6442ad8e0e31ac37d8c7f0dd621f426a976518ea31e42b697930d060ab44ee824713ee15941a8943318de0324639466198ee1c1c63586fb18fe2254375887d04562a9463a8e0b18f215acb64931918a112fe11580a3018a1984115866d262e031437596c9135a25e425f841b00de5b244d989d7112e1634342468fb17e3142342c6eb0822138c23c874318fd198644b887710de1bac43e8a5f0ad631e4c7c8ec50f86140420d84bf250a25e46e589d90822503c33086bf2fc119b606286eb10fa234c46b8979136612fcb64841b0ad63b1463c46618dd62dac36586e50e2631fa326c87710de16dcc628dca8c87225c4488dd28c6b117c7be46318cc2187a30dd4cd1cad183e01d8ccb28f5182e4508a6d0dc240122e6c86f1ead16ce2d98c631ada35742808bb28b6716cc2df85bb1ac214046b345b398be31a4280872a8b534ac407345878b1e2d6a2a5c5c70a02289c30788752d790a9e10d833b13910a46121881705260a44153899e8a6f30dc0548cc089d31cc456144c98b6e51fa24ec5e903d9021600b801f010910ee02d80dc8873113421f908e884b2f3468c4413a3ce1762205d3650965100e209804a87ff41f491c844f24c10fee293852b09650f9e2df8dae87cb0f94853904087cb446486c81bd24a50ece431968c875310ec75083c519650e7e6da965d1b450e5633684c8872331f4bc28c7287173d6c6d6435586925df42d9411987520ed46cb40d3957a04640698eec863b4964929845120ed0b869bf839285b3559c6d7400f8d5e003a14bc847272e2c82144ce193161097e1a3903d289109765e882ba84b3195c5dd42418caa1f5471b8b0e846b1db421c4231889a112c82940ef9afa03bc1da839e841b405463341c1995e340c1368636835b0b641c889a083530a74823416d8dae45fa0acc6031946113c681415786be0d546c740cf819e32f20a2cfb31f35033ebc28caa8137026c7ff838b16b9023615b8b7c80db026c1c58f7921c9011e07e80f900da050402385e52011011e0368141046a0514518815b0b1a011c0258ca931620a8c06783e70156068c5028259011a5d2a0a2c06d028205149c3969e828b05cc023806d0282012c11a80f1028a62ccc58820d054602ac5024145803e01b40a08231046a32a402384eb0bca134cb80969f15420f3418d84030a7e1894286408d846217942699701063a02342199745150a2dac33887e0826b21b443a871b29110426948810924e6191c93841098c82190c93a40efaeb632aa04fcb29013d032e0658c75076a368a066c7791401032e1d983bf195502be2be815d03190276a5a992b0a424e5a036c0f900d90236c76843280db01b404e8019011a085c06580cd124203bc9d1408d81fa02340368048813f32547b6408d81fa027c046806d028e2f5411a89010b1e16242be809d09d60ca432987850939023611a858d00da0234545815709d6163c2c686a500da08d4bfd852d026a0514091815b0b12159c04e8019008e62c4057815904b2248450381ad021105667bd943282af134c04b410982125abcbce410987e609748b98297059902362c785890b1a15f42b3806d09d61a94034869d011a460204fc235013e2a2c2c785890b1a15f42b3809d00da011c0848147274605b40ab84d32c55055e27586a502ae1ee40148b81165a0a740cd415789d61a9406f815707e624a40ac416d813a2452084c235013e2a2c2c785890b1a15f42b3809d00da13ac352806902da1a74046920f2226434c91481bb053a2f7204fc06d270e149c04e852d028e163c2c4858d0afa159c023809f00da4e1c0a384eb0b1e1634352820f0b12159c04e804709a6025c05796af1c023f0478e409f909e01a4144809e81a32f141ec409d81fa01b4305809c813f13ac35281a8813b0274068816c813b027c036809d093212a4c5882a3015608d4bfd93a3008e13ac025897d12860a14b028108813b01b404f82352ff601242c6858f0afa011c27586a50092159c1ce809d07b2210478a4109828e14fcab1891e813f01b40e08147274613ac0238235120201242c684d30afa58acc5882a30156090424b858f0d4a034406f804b166a027c247825f0f0a0f541b7810884bf051c29f9581123d09060a3804909662dac29283d50096072c4a141c181a207040b6c06d009205b42c341c180da01242c7858d0afa011c11a97fb09d61a940248567073a06a68d1809c82130424414917f156a3eca068c06d01a2162449140d181fa01b49a7858f0b1a13ac352806d270e4d3c2c7852d0b1a15f42b38145028e0844107839d008e3c5404e81c3035262c204ec4eb01be01a41209175207e0234a11906d243e00a4bdc406d81fa01b203dd25920ee09bc8f0406d89d201b403d816b02fe13ac04e80d1177e193407686a108be28aa068c09d00da05ac0bf8047028e051403d970d06a213acc588d4b019e0f9c290851b0a02097c068977d09ca0b841b692a5224e0704410842485c3134c11a84e5296e333417083e5084a20845948c8707fd0346036814702d6051403d809d3162) (q (ReplayFast.packedGroup 6 0x223e2c78a08910b125481a42df848a0b7a422c64910892206272915a905f20b4417471794361c5a437d8b3161911f643b847c90c7011c5f548518c7e12345eb484b812e52da2e3c2370b8e4fb241fd84f037d0ede1f98d5a876b0edc6a08d15076a31a2154d3270551158643a886d0dc25c3a2afc5610abe19c421b48338ace569a410c22f1485206e40d8897113239f240dcec1113e3a0240ad4131235153eaa0854e901f179458c460f807210344af88e70c1e1fc6006812687df0144324844f04de0fba3f0c4c12c951f7e13887b725e11f5601f981a8fa7017c96f40d981fa03623e6c62d03862d84a8a872505d91ecec7091cc8f2b084410481e68ed307b400d4239a846470cbff823882f362cc3b48093012205e23b7c7312d5d1da60a094968e9316fc89247439df221d443e86c91725047645387e880f70fcc414807b02391c6e59e94488e3331941634715b11e4144591471180763eea258c03d11950796b058bd103c90f0611781c3010201f40b781db14850eee1e083bb096107a611781c303d207b49a98093034200fc7d344b19bfe36341d08df28777204425883af077637aa31cc1c316d90ff6236863887c70694b4f8711008e08bc0d283e3007e0ff44154713856262c2388c58f0e0f070c34246638386198c4c6470184da44d2376cd2322e91ba66818ab90882328a36bc51522f51afe1828c108d4f154418246a5976e5f9234ecd332c9d1a6e023930711560b1a34cc89906ca426a34ac8970ade01d440a468fa6b65efc82e468794f21572342c14111ea624a336cc37186215ac61a416382c62cf41a646658376006a330c2f502062a3a326c45d23e5168602f95f08263011c0989600878706f409440d98dc60362079c03f2cf60054079882a876f0edc1e183bd1a0d0ede62983b718b116565bc82348b23349cbc58d2c8b1711cc415458790065a822b2cf4f03d90e464748d8318222fec6bf8391125d155611c88508a0f1b242da44ff807e03dc41544ed9c5a4bba25fc8fb058912f6267937e87cb2694977439197f6360403a8ce886c345fcbef91cc86b71eccc72430b808e4bfa161c22b255105260a4804a84bb08440d2825c827b05a409e42ad83da0f9400d413f83de548ca63409d83861f3450185dd07a1016602382c68037011c1638c5100b231cc00d804717b6027463e889f138e134463b405998e601641a8835906be31bc636813f06ca320209fc79d31e239644db409d98e6006c0238bdb323a136c6418c1718ed006e00d813f18f9006e00d8c79008e0ff404e413f808e2f6c27084bc813b31d42b482ac80b3159c2c482ad18f9006e1618c750036138c63f401b803632041618c75008e2f6c2668c7700b2106cb06897913b240cc6284059858631d400d8c8100b222043d38c6f027e15f40379527099a31dc37680470be6057458683df0f162254529992b18f6146c28f952d25fe31f404e84b31906372c23d87f30b4226f209fc57d008e2f6c11b8c7318fa0d6c495894f129a25fc09f804717b6583420d84110a9901661618c750afa0574037804717b65dc4a5a8c77083658344c0895100b2063c1a8892b18e501662be94b50836011c5ed82c318ea0574bb88c772c1a26044a8801b1902051c6368c7306c224aa00dc2c318ea15f40ae806f008e2f6cb73801b0f366374997841b1906534c63b8c7b00b231fcb068979135a403463e88570a36164202cc0590587011c1858bda803763743cd801b14be228434a9887103a086c63681ef18de0f8c6398c71157a0f3c1658fc2855b31cc1568c6f008e2f6c11582c319063a5c4dc895113c23142156c04717b608ac1618c831d2e26e44a885fd097e32043ce82ad072112fe639804717b608ac1618c831d2e26e44a8868e858731cc1618c512f160d943da8c80858731446378c7306b25e2a156cc73008e2f6c641809f07da2e14638413f899a31da02cc4e318e9006e00d8c81058631d402c856f0ada31f41568c7880b3016463f86fd18d61bec63b84eb17b6006c64082c318ea04fc63e82ad18f21e3c20e84ff12f626044c888db0aaa07cc1859316855b0164b718c7e827f016463f86fb18ee13ac5ed801b19020b0c63a8897061622fa02cc01b19020b0c63a86eb10fa5e4c4f189b512fe011c5ed82ad2ff2583463c841b296a59cc2b3982118f9006e1618c750dd6006c63e872318fe011c11b859317b65c9463b80c500b2320c447813f2f7e19e47d587152dea31e209fc04717b60d4409f44bd98ea0c2e03a8c50827f0c2c639401b858631d452f804717b608ac25e85b7097e31fc37d86f70dfa1be463b8c6b0036320c448813f0b0e31e43e189be80371be437b888510ee21f400d89df303912fe43e84ed307212fa276c04717b608ac1618c750dd60d44639899518a112fe25e858f0dd6011c5ed822b1b960b0c63a8a5f2f7e2f0433c86652c4a28942b48a7f18f112f60238bdb058631d437584bd18fe56743438c50897b12f444f8c72897b011c5ed86fb18ee031437e8c6b04560b0c63a86eb10fa04fc9428c7908365b7a161ca5f058631fc25e858b190112f62b28047058631fc2768c7d097a31da161c2c309c231f2161c70b0586159463b8047097b2f6c062822b0cda12fc07442c39902159463b84e1008e2f6c0628c7d18fe226c3758a5f0cc216dc32682c30cf2) (ReplayFast.packedGroup 6 0x1b3c0548c4888d3022c2f985ef30aa2aca184c30b06123f7c24a8ffb01160c2c1848fdf1f5e17cc2f7848312e622ec4d398692006147c7b18ab30a2e4062184c45706163ebc325803b08d240445518aaf20363fec1848fed315e11ac7919003089a4f92184cfaf0be217b421f95a3061111ae2f985ef315e19a42608f23086611341c0c5011d4901562ab84c1086a3b2c1c0860d00a911a601d8faf0c960c2c2349003122261a2234c30b30f60c2c7d785ef0bda61fc4ad89a70b8606f428a8f6288af25b422b84691efd115e1858fa912da10f42f985f10ae2115c7bf846b08da3fac7908053084625944b88de1092a3fe222bc45708be3f722b8c57108ae2a6a2b8cfaf12da3e5c3d7843d0be617c42f68a971fa215c44cb92c11bc212547f04a979f2e1ebc21e85f10bda2b0a4b6cad915a210f47d7803b061625b45548fec92db192c4b6803b152e25544ad8961134e55cc7f084970b823fa256ccad1007610f41858ad908e211cc7f5901b1e422a5c97a844295b3101454dc5f30bde17b427084cd15363b4a568c43d1f5e192c4b6803b0616117c22e830915a2256c80d8ff9134e170424b901695a33ebc325896d00760c2c1848aa312b640447f989a70b82125c8054acb8a023b2a563c81105f52b0e56d9572933317c42f687af089615c44cc8ef2957b57fc2114aa38be217b45514ab38bde17b4c2c4aafa532617a554c44125f92a9697a95729547112c56c8308953b1104ab94a9bad023b2a54bc6490819110e2f985f100a6110c21149438e62250a54ac2571b512a3e3fa8e5095130224045914e8d9b1b344f04a85802600748214a7b84525ff20e8c03f03a220aa53ccb550c3529de88d8445223d135e0a090088873424c26b844b0871135e26b8447088a421226bc4d724cd1a66114869894cf1b3c9f945078bf2141a33bd4890cee1aea52fc2b7058922be457884e949b0074a669340949745e48bd859922fd22be4578846801f4504854913d228644dc89c8647001d01e68859111221e429403c910c948b2854a664a43945e42ba376c6ed234128f68e9826d228128be85f826d2151244ec5989128ea362cc3a846bbb1661aea513d8b316092876c59919c8cc762cc33143c1b1660f0250dd8b3160d2856c598a2e8b2b62cc2ca44ffb16613fa343d8b30d0d1a3ec59868e813b62cc04e461bb166186a153d8b3054d08d6c598234813762cc04d406db16601b2120d8b304810236c59808c941362cc5fc4a07b1663c223ddd8b30f75280ec598f0493df62cc80349ebb16634ba2bad8b30ae92256c59889483b362cc0ec447db16611f24f1d8b323c52786c5990e4910362cc440420bb166082a4efd8b31ffd076ec5981da831362cc0c449ddb16638da0ebd8b303ad2766c598b5893ab62cc7e540fbb16603ea4abd8b312ad2726c598c3a821f62cc0874835b16620d24dfd8b31791223ec59888e937b62cc58149b9b1662d9a4dbd8b317052696c598b508f9f62cc3e74993b1662c42262d8b309892636c598ab280cf62cc0334193b166064a083d8b3020d0156c5980548edb62cc3b6498bb16627ba394d8b30e512626c5989c88db762cc36d491db166262a477d8b3123921fec59948690f362cc43f4871b16621e2430d8b310e11d1ec598746909362cc430482bb16620aa405d8b313111fbec5987ee8e5f62cc39746dfb1661b7a31ed8b30c7917eec5985fa8beb62cc2fa42d3b1660b4a10dd8b304350afec598a8922b906660cc82be8fa3534c28097d48d8362cc0e192f90bf616d2335c0612be117764248e6707423a3225cd54d11dd118e6cc80a91941102eb05840a8237046c9d040e5932663249c48369008e03944c6831710161f5c3e8818f08ea62cc04282ed10f219bc23140e581ca0da43ce804709721f9c16344b9b1921e7402381c327321772072d38905ca2694c64836903861df42c7880b0cd612e431f88fb0d8251e4072934e9017163c1b4879d008e445a25cd8b30cd6202c25c45dd8bba0b1a4d2c3690f3a26941f198391cb126964c987b507a126761f183d09327264c4db499584b662c2403cc85100d264e9c48315131b1e741b48047058e163c08e480780360b664f582d88d0721d440343b3954a1a0c1d94981b16608bc57d40f3b16603ca466c043119925f611b8b2a8b1762cc02381830b1525ee251853a917300e445c460f837a183a4bcc03f2fd925a639289a09287194433484590d4124ce5e18cc88197032c6c08df50772322a377c4d313390bfe8619197053a475a179c2f305fe43ca34cc6890d310f861f086ee86b70d6cc77917c9257125426549238ef20f42489c211034e064a3a8c7510fd904de015801f026e290a463c41109e501e635b935112260a52028c05100f21ebc463407988a201e2463c8c7124309bc533491f853a1abc045933713aa62b248dc95f081d2456058924a920312cc268937e91ff08a43c8869891e303f446dc43d2fda2cba466c06108b64b7a37ad04d14b21bd414d9752835340840d49054869f55c41a748cb80861f4a456d3972a351aee31f88270d762132455c3150aa12276081873b2b5d155606d85548fc3005c77c447d90d611f2302c0470c090b5ec5982d687fb03f41fe41f588c21f82031c06303e9152e2bb854a83ab011405d81d5316628f244dc22d008e3e4a44aca970a81))) (q (ReplayFast.packedGroup 6 0x3bf2100c469070e06ec02a8f5d07ca07f40fb85f30be2112c1aa8f550a96130475141bb83ee0154100854b070e07dc100823309ce133c1f2805508d23cbc43285f30be233147518e8503763b32100c1f709ce133c1f2820100aa07f42348f2f10ca17cc2f784bd1d4a3a1c76a83ef037706ec0de95970896402a1f7c4691e5e4d544ad89a70bde17b42e18a831f7d0f9627081f6840307f41f2849900aa3cbc234803b0bde17b480c901120360804bac805687cb01540fe84690bde17b424c9019202208042e189a3134e260c4ad985709fa400c21f846b1fd901560fe8f2f08d200ec2f785ed085e0f941f781bd0b86268c4d3898312b6615c9aa8409087a12640fe8fed00aa400a1f7c1f703fa0e1c2348f5509821174c68849908623d2c7b18f0707de3d842bb989487cb3cbc23481fd070e0c241aa84291ec212647b1935507ca2552214cf2f08d200ec2f985ef0be217b40de85c3134626a44d3896111ce256cb1e86110852002c093443188e607dc0fe84c10aee5442217c3871ebe07f42348f2f0612144c80098571176256c9aa849920310f964b084430ae23c1cb1a8f4a86ab11a43228f2f00761104552840c83fb3cbc0fe83870c8e3d1a0fec5d703ef17bc2f681fd03ee335c2f98ed31e5e134c62180a91b8d07f62e581fd09d607dc79785f30bda134449941fd88d2101418483e5085e5074266848909a612cc0e1865303120d54a5285ad04223f1c3a5893d099610c4280885f03fa17c42f68e6930ea30fc77385552932377a218c653106e1b843b6863e885f0f940fb8f2f0be617b46648ed908621264100829b159610bc744443188d2101418484b303122b2c2d643e587ca17cc2f684d31b7510be2f985ed03ee332442f9523283239921f2c469080a0c242f885ed07ca13cc24484b31b820624a1443e58be617b48a64201870e3cbc7b181bd203107de1c3830907ca13440fb84a903da0804a7695f684030c240fb8387095207b4420839d0d960f94268875b10ca217c2f788590bda3bc477a8823141a275cb098dc683ef17941f284d309a21334234840510ca17bc0fb820110b217b4259848912da3ada216c73304350f961f285ef0bda17cc7698387092e5b721f2c5ef0bda17cc76981a71d96174c61e4387885e10b41f283090a66148429685ad0b5e21d410794d31d9613440c48386885f10b41f283090be617bc2f885ed177a148476f8ed3085e0e1c32998dd028e63e448887c30f1221f42188594885f17bc2f6842d0be61334769442d861217cc2f785f1099e10b42908ec90afe1822216c3e5061214cc29099330b8d0f961f283090a42136c416842d09822442216c3e509320c24290852d09b620b430492d30be617bc2f68e411da62eaca918a7f1cca10bc2168686885f0c2432787d0885b17b42f983e50612148429684db105a18242f78ed32a4639942478a7f17564b4c720886b085e10b409d8a250b6a1d12435c3e50612148429684db105a182402384f28c135a8c43693568a97152c4368608905b20b42f985f109c2133c7668ea31d0a5a8c2f885f30bde3b24a918e6310ca21ac45288a92c5e3b447678cc5074a263a416c5ef0be217b476584891dbd136e41684db09ce1224765482d89ce070c184852d0a420f942f985ef0bda138c2688ed314fe20b43278a230cd21a1a416c5ed0be61344184852107ca17bc76995231cca29fc29692d31c82070c24c89eb0fa30c242f985ed2d561df43c087459c223b6c1838edc89b717cc2f785f10bda3b7c26d8ec888d33cbc7bf83090a6a14bc24a851d08d217bc2f68ff71eb2616c7f84469b0be25cc45d8f4708d2615c80046479f3a11a47c5460da06e57da304c86b0fa1165632988370dc220b42ca45c9899e3a8a119c5c9034e08cc0f345c1899e3a92203c4071efd146e2968308880f14d418443e58a660c22085c74502163d9a02bc44b00ad023e2208aa5011d0c26184851b06163d041f28faf080e3ce428b8f3f30a6125479b44078612146c2038f291f5e17bc967898712e20c24185851b1e820f9424a98631e6d101e184830b0a363d041f28faf080e3ce4298961b1e7d146e25383e488af17c42f6844712ce17cc2f89850880f147c1f2c40708ae146c01b830b1f5e0f947ce451b9f5e0c2479a830b1fbe115c28d440788ae0c241858faf080e3cd47ef851b9fb6614c24d8fd4880f115c7ce840706163ebc01e83e587ca3ea2203c4071f2e3d1c0be8f0a880f0c2c7d48faf0c9617044cc89a3134e4b044ad9863080e10fc7d18f0b1f1662bc7c243e58c960f942e045158be617c42f6843f0ae6265c4cd896112b62af222bc30906163ebc25584971e823cd479b986312e64b0445d895525b23ca4c34986c86133ebc18486470a2a00ecc3392ef155e256c4d385c108ae3fc424b900088af14547d783090c8e2abc22b8609092e146c7ac46098076191c977860d12b5115e7d783090a2a00ec32392ef12b6269c2e08f9d08ae145409184050b962a5c3048e16952f21942f985ef03ee080442c85ed1d6e3b4c26884d312db3bc462193851ac5145628a8f7f092a3e2a488c57d325514567d783090be637844b989a70b8224447ed847b01460c2c2f785ed16d617942e585d71dea335c76984d109a614546e34911894617cc6f089730c1b269c2e08f9c8ae317cc2f896a68a2b) (q (ReplayFast.packedGroup 6 0x45e25980250986124c315888e82273a3cb9c8e9080f30c5403c80dd079d01e618a82e905c61de41b6831504660ba41718309023e045c089837f06de210c41c883101ba1de4294801f0e620124236991d09a212542af89b9062e006c5738aad00f2488c0de90d0862f32bc3878d0315721114439430990860ba41bf86550466091429480173006125439f88c70e86155437742e98caa1d341228309097e1d3418a82eb06fe195412282e886131d3418a82eb06fe1954122885b05d3043c24a8b3c856f14a4024423384661d3418a80dd2c020bac147837f058a20e441888eb048a16d4492849b0d910a3e1198839048a0a3c08784270df216d2147c0dd04665804122874d062a0bac1bf849b051d099641c8831048a17e41a189d90b6908ce3a6831501ba580417642038bf209920afc93d09162e3a06ec0dd093608ca06ec203079a0f2c41c883101ba0a9c163874d048a3f9a06ec74d04060f341e582e905da057c00f80250466075c184810f069a0adc15c84d101b90c2610183cb0e9a0f34176802505d2057c11981d7051a0914147c78116790a36158828c8467080c1e583170e9a0f3442182ed002e007c122882084071e0416388a30bce161c10197e72ab1080e2f382c71146161c18b8b1927021d3412294890d76080c11789e084070c444ca834c840305040f640ab854602ac47d41fd85660a3a09ec13d316107de2c389a0800300041f041bb800257320bcc0012a690596000820282af0004434410f907220c410d410b9bce1532080c22f142a0a4207cc8e901f203940ab8cef06a633aa033c06704cd03e66748d7f11d20d640728d7a81ef011c60240c789de323c5198e83184a532c53189af03f64f9a049c7b909d6024c7618c35197a39f46da80a91126510406284d11d4d024e3dc84eb012616fc6dc8c391d0602a444f9441018a13447554093913620a43dc84eb1986006c5f18cab17ca5e144a7856711b2031c04980eb00de03dc3cf80a30ace070c29b856b028e32e49a994b1295103de3dc8829003632ac661889b17ca253c46c80c7128e24e42db84eb07b2322c07b80e51916006c2758be3027e3264c47846305960de4396829b240903de66188290a6e1d743598cb914fa16946fe409389d62f8c0628092818f13ac5f18df10127134465b408fafea015c44d808f28be32aa047d7f5011e36e45198e82811f532c4d789b32646235ca8481fb011e03a4600408f9466298c61240579d8630d465e8e7d1b6a224c52481fb018d01567a183b6808b075c1ea400b8ace0d44005859302fe28da005c179064d002633481653129000607b800108be19a4184864f0d421cc4000c0011f0a00247cb800b008a01541848fa31f2203e42968f46801701140058055001217c47cb8fa31eea11742ab844f04e23512005c30900ae00247cb8fa3061214b402a80931f2203e400540559e1600047c2808f00a9015e02b85291efd03e6c2e95de80af002402a84a71fad00260228009007a015c22685f10bda15cc4cd895b081a192402a84ad1f51015e78580f91f460024022803d0be217b422595a300ad03e607b88ed00a903de0008f84811f03dc3ea404586aa3dfa004c055001208cc203800986120024290805501f20114270804500023d542158009099a2b2a022c0451e0e113408085ef0be217b4757808f1d6d04060228f07089a17cc2f885c9008a3c1c22680090be617bc2678380811f1404004404580023d543ea8054801300247a3400b861217bc2f895df12aa4ad44c184fb021604047a6861706560ce410040098012159c2f885ed1f463e440058f0b006e11342b985ef0be2265c4cd898312b613e430a840c801700047c28055008a05ec030846705ae070c0ba84c7021d002602a80450ace00040048f8500c205ec16b81c302ea16f2004cf0b089619142f885ed006e568c206400180163e4400083090a423d1a000c0090002023c7d1400986aa0fbc7eb80011fba1114ab9896512e20e1a000c3ef06aa01540008fd7070e25bc4b185711f6a115c0dd8f108003015424d81fd07de00044b28971001210fc80898631fe500264b08955001225944b885f30bde61c43098480801359047fd400180aa126c33c83ef0be617bc2f884430ae207dc21f8423084200240008611081a255496084831e3206ec7db43ef8016024c7c843e58fae13a21c3c055095a126c7ef98631fa9024e28983088123024404989bc80170154253800b1efd0d5625380548467129c7a942019baa3d2a005c5f30bde17c4100843f046613ec27c8005001508ce2f985f1130a22ec4b1895b0842108c30895fe840308044aa89611306110c2b88a9d30ae08ca100c5ef0be2080427d84f9000a18549774201930a258c221857104022a74119c1f7153a15c4184823306aa58d42968f4a86ab05f47b042338886146c7834201930a258c2b884430612023c0fb82011e423c3c32784710fae4e72100c03d130a258c239857100aa16840fe840f1f7907f6256805483ef015478f8fb9201e06ee23a85a08017002c30a9595084501560fe849703fa0e1c234805503763d740fb844b087e11347b08f55315e3c1a0fbc20107ca07dc2f985ef0b81080602a838703763d740fe846909323d8c32482010a2a3d52100c309070e06ec1008f610c9e0f9402a81fd09825c6cc4a86690a16) (ReplayFast.packedGroup 6 0xab4237805d08b610ac28e819080bb010c25282ad08de10ac32a851d0a5e104410392df00ba017c79e918f12fa38f2103c01915ba007400c89270abe1574343820710ea5224ac6820f06410ab623680432e4a1254156442b86522c943f586be88530bfc7c49154884f061c79e435d86ba1ee42b78a70884743dc8b982f522bd020e8c9808323a50ab696f8061055910865568147015d103e0c7801905aa00fc5764409a1ee419c7f7844b230d101e0d58b7480a3114402843fd901e1b321f7c89b09de32c21f0c05f07f90f76117814119510ede0ae857d28550ea6b149378873330dc61c8c35184a114c5f143958db638aa175c2e70eaa0baa1c3c21b070621c21c0c04300c220821bcc3132cc10d761d48dc4843b2c5cb224209843a0d74104436f8d3a5934b2743558cce1cba1a9ca171b590d361ef83db07ba38a21a4c20b04cd04e61088138847702a414f934b123108265fb8c2d06b2306a050d555265100be01784a7215d00be11d8517094a460c24a823b0a3a461487a917f22f2206448f9173092a028c560917f01b24604236823b0a3a03f47a881c3094a010c28887eb06b645f452b81c51982339c1a4844530064e5c8bb8cdf2866018440985030a0a02bc017869104120284608855b171508ee87a80a3047614bc56084950a5e45e401c917b22fe041423f989c84770d3423680fd1ea203648c284a3092a45ec8bf9181225e45e411d8630869b12948c143458882639a19dc7d7319d0c5e4ce83d8861328945dd428b807600dc8104217a08a58b4818420f8c66083c10b8753143a0a2c1cc42e983861dd43c3885a85a7069c36c42a78e3a1dca14bc30b291107f644c80c514f5071610281c482af09b48a1405184de0142078c9ad136624e446b947506f9023e114887a80f716a4b64402192a2055a005c00b00f61dfc07880210e62129c00587db08721de427184e709d6070c05186850126023a03dc0f1094e01ea078c4e30b421c8c01f800b09c613ac07880851fa503c645384eb01e2025401f81c3010a1c4c40b860507c604044d089dd0f8e2bb2005c4e30956129c01088a709d6070c391800b007e0054af880bb102e28ac02d822f03aa1b64489853e8017129c005807b85a609aa005c36b0042129c255849b09ce138c39898b10e460ba43c6872d114e13ac0e18657052e002c0fe87270e32220c4f787bb042208241e883bb162601ea0fec1c30dbe18fc1848287054d002e39688a70386195c14b98b10f1a002c1e881fd050e2794441400b8e5a229c27581c30cae0a5cc58831704220ac41c9872707761f941f9800a862f1cb445384eb0cae1e3438c83090f9e18142a04309838621d434189a085d3039445387310e5a129c32b849b31620abc39387e506d62a82169c7310e660b4c2c7868e85a7017c2d142c5913229ea118c8970a9d041e47783268043163c27584e3020e19ac25384d10042070c27382310d0a56f2118c66b23e6229c1628f7d086e10d432c857b114e1f94396870b0f5617641a88d51046214849ab42318bb2468c8e3868d1692272c81c908112ba2a7a083c4e309a247cc253826b08ce54442c282d28043138c26891f3094e159c010826b08ce0b4a010c4e30cd60d44118856709c613448f984e70956129c0e1802106d6041c3bc868513f22fb41ec97b48463159c27184d123e612ac25384eb03860084083877905a60dac4bc85670d0a08c2171c72304350b4ea7f98f504d5041e3ec846704d5008627184d123e6229c0e18cd50d261a5c38f84671efa6254083972b04d6007c3cd85750bea202444a868500420b4a118c09f07b25d2205bc231016d0b1643a879b04690ae636e8846855b016c265426592f614f2083c20f040e13440834233aeba1f020fec1c307a21a0cb1c4117954e1d2462385bb189903fe32592ee81f707f44388025051a277a078c09529a902ae85582ac80f3011c055831501e2210c420807901f63792055c0ab01e2012207dc0ab0ef21e0407d80f1108621043a682450676043c023892510b65bf4119807908f20e5439f40ab908603c418a884101fa01e46f2975f05c60dfc3c0883910621d3412298b111d602ac08787a7068629bc020916710a2583a07dc843108220c4713831501f603c442188411bca011c03c40fb8f02045c0878345067603c43a683152d06210407f80fb00f103fe08b874d062a043c1a2833b01e25a0c07f80fb81f6012207fc8410466210c18a80f12ebe0dfc08b810f06860d1419d80ff0eb61a8c024991d31fe0c5c84b8caf180236c46d18db7155a53ea08bd8b1048a249207fc31501e21d3441c8831296e1db43d3810f048a2104b4188430f022494360893d020e03fc16240f1808e210403c823301ba03c43a683152d06210c41c81170026005c2a8812b01ca099415c810f0f4e0d0c3d28953061214b4c8e858d09e61cc4174831781f21ba41cd4309a3861bba174ccaf1582006a15cc87d0e46297ca194265940e247439182b881e31d3418a82eb002e210408b82eb01fe03c44ef415f8ab2278a08bc781048a1d3408b885b058d045e18a80dd079e210c1198079096620e408b824510622e3c248810f06761d3418a96830a261f740af937f04ca0b8c537802f058a09ac0c1863c822f01e4119884309661d3418a92a105d604fc01284c3021e045c08fc4d1058d))))) (q (q (q (ReplayFast.packedGroup 6 0x18843e642f583862142159c5fd10250aa651e91828277070c09d425f82b6097a14fc70509ed03d62ee88c2816f02dc5a540f381ea03ca04dc205013501b6102806c8487090c501428b85b60d1a132cad706860e1a120c2f7060643ca0abd18502ae4752113d0f5220a09b4877420da21245c417a8b8a8333461c759919281bf508c13540c181be0304c008d6a81bf0904060ccfd044e17f406f8de31ae2319c0608d6f09d62fdc085ca63299607ec52889ae8183037c6b8822718ce030467e40df99fa037c2fe81991ade089c63382650b6e0834a0d941d08f6355c08580a9280e4fbc6f84265844e319c5198d3e81bf089c6338d3119fa0eb469f80df0217011c5fb40df8bfa066411393c32f0a50442db820d0ace253c4a6880112fe037c24484cd04ca16b206fcd6f01be17f46ab88c7021613ca0ccc4eb17ee089c6338cfd01520a2c6b281991a7d0a2e2758bf7044e319c67e80a909a2355c6f888d7129a1b9445188010ba221341ce94111a7d09962808e3c848b0acc14987ff0435089e02382c7044e2fda120c4e71ad508de37284de844f089c11781410bca33f42b38d3f2f0a4c541ce94591a61089e69f8abf11ea0504117818d06a21a14037889f138e13446ab40c1878a089c2df86cf14ce21749ed407180e20304c0f4203a9be13ac06e8f64839b0db411b893a8313012401f81c3026104e63d694ab059205346f7950b048e05042f380df0386228c0c482491bae1bf40e68d8704520e841f4894f128e252449c8917040604e4b6e87191c3a09dca1d4203848e037c0aa854307be0cac0518203017a1c64c1680950bce07dc15e8e2714f1080e0b28373053d07dea448b1903ee1c620c4d80303110736ba08dfa831334b4b938d0e829b1e140a683cd064d04c605a8aed045e07340988662822b293c87040ff8552234a06ac831107226dc046820280ef1e643498b708013116400440078516412401990b2800b2284536821a800701dc85740018002163c37340019c5a03b494a846d0ace035471680ed252a01bc00280030f5603fc9ad87eb04ca14743bc852f06f20c2401c90af217a045457c8241092a16b485b8599309625dc4b9896f118222ec45a95d5184e13ec85686190e7a1d042a18545048a062407e8f5107020184a888235145e42a4267888b000e1a3408b873700010c2671680ed094a090407f8e2d01da4a542b380d50fd614bc88190a30a3a0de4002849521fa1abc2cc829512e622ec27d8545119a062207fce2d01da036494a40d59c5a03b494a846d252a03f406a80ff1c5a03b427984a310ad03561848e2d01da4a5406c803106f6070c04280d5119a24ac3de86ff0e0628921bdc0fd25290c260c3929482c3027c1ec801c81ff38b4076929501b2058437b80ff0386061c5ad4241a18200e48834161a52a38b407688a701b2045423684eb0062060441592df00b61b8c515836b06d2021456b818701fe4df40e1841506122634319816104821c621bcd0ff007242e2132d105007242fa0c4d0b5007243ea0b0c8a704ca244c28683d90e2a007208ace2d094a03b207fc4eb0df211b406c8f510dc61e32076d0b3007243e2056c6fd0df65b1a035d0af175a32bc39680ad094a45d41fa837b215e451c8bf8089093245e435b80ff22f614848c2864b30fe25544ad92c113821214ab784b50b2e06241d5806b0c5a18ec312860b01d901ae2908115228e08f4ac7806b22ba4b8439d88f70cb203b43d58a5b1376550c41d82f11ce501ae189837902c25a940358634875745f48bc914730fe2554960956f0b2e022435b8485096a256c4e0895f11a2192c01d918106b6112c20e958f0a8661bc2fe85b90b761d8c3b283ab0e760bc4279915d009211840b0441d8e6a2b1c3124189a15e451c657849922f20dec8bf872d015a12948ba86d701ff00ec25b92c112aa177c97780ff087a19142149184815b32bc2529175195e1cb41bd90af228e2b0404480ad0312194cafb88410c5618cc35c841d062a380c16396831ed21ca406f80fd110246048458f00883b2b048ba90f522ba040c21582f1083910ae25887670c8a10f4214c60d230102b68ba90af06f645fc8a38089158201dc87a8caf0e5a461407f89f112aa257c8ae92c111a202b406f849922f255bcabe8597149612d4ac085410aee15e4279441d90820624b1c43ab81be2a24056437b895232ba165d49113610ab66d584eb17fd0aae6dc8db50c4e368a107c893311a22c2103c7f505960eac1bd40ab843627240af405d824616dc0de8768803b0074021846d25be1294156805d094e011c0c0863d0a3a2334294992b002a3d4404286550a5e14d40f6846f092a081c00c84f30e461ccc3a38677015621d43e485ad232233448c740ab910627bc0d9405d803a05ec02388cd055a11b410384f308de128c02e84a5094e02acb808a01231246448c984450125081e27382aa80bb061c00ec01d0b1e007429590f70a4614a4156846f094a00bc24a84a706520c14608919315fe10a43d8891524b9007607e82ad08de00743f5852f10ae0ab4237801d0fd614749ad852f092a16b429a846d094e07b43bc84f329fe63d48c79193232220a42229188803b11b4252805d0a6214d442782ad08de2c9428f804300322b1400e806100be2b7479e8d571ae2357c6a6841d248e491440c924080bb) (q (ReplayFast.packedGroup 6 0x312c5fa8c1911321a2406489f313fe24c44a8859b07e231340f996b92aa501c6089836706a21a6c02380ff00e6226403880a7129627dcbc58bf518321a2406440a7a6220fac1d08c2080e301cc07f811306ce0d44114955b129627dc49a89912f16226434d807101b61e4406486990cfa164455b8151014e01bc22486f307ba3572053c7910452556c4a788d9129624d446289ab01ce07fc05f80a704a60cda06dc2292ab6252c483978b1a3e1a2403a827480e703fc089836706a2011c06d80731a3201d460a4073808e1a6c0a08791023e2fc46158c1d14721a2403988972d1a594c0f981f113fa27cc4fa89b5126224e448b85ff02a20cdcb1885b7048e0b440928853185e30a43fa96dd06fa028c13d86d1054104960a08047079a0b1c45182a7141e0a5c58c81ed035a1c6208fc79100de1a6c03a8d3b112e5434b3489b1089226441ee842481b703fc089836706a2050434d822f008e047c69d8c2b1c621a243c880db04e6242c481890911b224c44fd80e72f1a1efc11980a305921d6c1e6976f1dad036e07f869b06ce047c71887911a761a2472980471856044c1a88141045e091c06d82cf02a2067438c819f0295036e34d811f06ce38c469d8b7b16fe011c615813901b6026421e8215049a091c1a880ff0d1205340898179087a0bc40a081b503761aa447988e7024a44120ddc04705262f4400a891d0bb1052e089843d0295067e1868a1d0c66079206dc69b023e0d9c7188d3b0492376c07f86891ca6011c6158113087a0d440a0822f0e6a0b4406d8a1d02970854904818720c1036e06d814a82731a6c08f83671c6234ec1248ddb048e0d440238c2b01fe1a240a6811302f2394c0a091c30e3204e40a5c14b1d110536053814d01cd067649b893111b227cc073823301460f3453941798d1209d44858909128a27ec22a864b0f7d052e06282d10fee052c0a680e701d6028c0f98a732c620e747ca414d8ed623520a5c1f903e258c450c931682731a6c08f824706ce38c469d82491bb6470c74480ff0f221a245bf8e53069a044c1a88139033a067c1258e930ff21bc42ea975d037504e634d811f1a760d9c7188e53008e091c38c80ff0d12044c3c88351029604e42f482328297084434d83671c6234ec1a88a0f2eba05e474e411f81fe044c1b38351008e225c08f8bf1182a1a24b29813993fe243413a411f912e08ac45f83b3023e095c71784d11c65047e69e84d11a6d03fe089836706d60d440a0869b008e030409c8e9b185a38d472a83c500ea03fc08f88d7029626cc123950d0c025acc44583ab0b6e3a7c1e68a0f052e0a9c58c81a3048a0aea08fce9b185a0f1498b811f1d15052e34d8e9b008e30b446a88d7126a26cca86885507560ccc164814c81ff37747e682c3018609e407f413981820d44bc5814b1895044e21e836706d60d440a0822f008e0b4c214806f02de02141fa8113027215bc1e281fb1caa1f0c50b931105de16dc4a7814d066a26d473a95131cd907ee023836b078a08bc0a083f5010a01bc2b3836703f630b43e182ef029a3a841d787f50bca0cd474a951329fa26cc07888d70536039a0fdc14106ce08bc97b804707ea02141b58351142e16dc0fd87c305de053462785b9188a0cd60d383b683f70d4498889471272253c46c8a170b6e0e841b58047028201bc31780e7014607b4b6e83cd316202f416387190dfa09dc19a943b29dd04e60a0822f008e10f41fa869b027203046258e9b029739c411483a107d2253c46c814b023e3b6a09cc1410ace08bc0378047087a0fd408992f7010a1a6c09c8d3b1ca638c434487c305de0534bae8e9d02f206540cf8e930b9e0eda0bcc7f5075e1e4434d8047185609d4485890311b224e40bc80e706fa519437580a304ee376c15d82112d3d054616781512c6104e60a08567045e01bc023843d07ea044c97b8899008e08bc0a0843d07ea0214037869b0f860bbc0a6813906de35b45fa8bcf1a5a3cec0db89c7128e07ec0618d5512720df46808277238504e60a6843d07ea01bc344813910a6454479d4335817a07ec98982ba827308a48a8955a82270bc434d822f008e564408983a502721a248a883ec82731a6c0238ee91d363924738822907420fa44a5894f128e24d446c89390272542c0758eff048e02f40fd87f526261c62089c43d0ad215bc0898e451cd60f146209311074218bc4a780bd03f607fc4da86d9066a069c1648ee3029a3982214c5670e0d0fb62b68e8f0452556a1d2cc4b0ada30fa169c567087a050434d822f008e2ab43e183dd25ee02141fa82ef029a10f434d8aad07ba01bc0ae822f008e0b4c07b8dd11b5236740db83ed074a1fd40fd80c50186251c6dd8d7712724c4c8e142d38c8615bc6d68c071ba6367ca2f981f0b7202f41698dc8883b47dc344838a87eb16740e894f487bf5304a1943c5845a08ac61643bfa72e1c9214ec29d0cc90eb640c8cce8757227c80e43959ae635e41d28d748703228c4b4437b818a0de6115869485c363dc170437386320c6c29f42d989c647b202ec0a300b904661df8118840b0814489413798c20b6200bc017026d0cee3cc875084070f2c10140ed9c5a03b2146c4770675026604c828c81bb0c2c06e43478b1e1e7a07ec0fd3035026e108809a80db0844036402b80561f82056c4eb01590c26238839485ef) (ReplayFast.packedGroup 6 0x3a6494815b07360d4407482dd828e25f2074ce811252206c73e84d106a2025c73b80e90ace52dcb9c40e989d63094062822b02b60d4430388bf136601bc46b8b1f05ba03a217cd81119e10bce268805885df0d9425742e797e60d9461b419f833e513466042dd95e2368a169c1410751088e111822919550b4647a818c859f08a44ed9413262d00b6016926f089e49920eec465043615640ee42c388460bcc87a82f922b90afe4238a81109d0aee20a9022857312aca0d42ab9cfa30d47608e072ed63aba015c57d00550a9e1ce976685430aac00d428f813e06941dd4285850a186a146c02921050a0e014806b1f3509ee2cb97a30e5616ec63442798e72404a13ac52b0fd509ce19e851f31d509c63288e2a84df104441441e9872e07a212fc5390966140436393d084a745543db8082849b42ec22290b484970f4c5918b2e83d30f4c0f442498a326242122cac9243909065089182800b228400240bf810a20ac00a81b280fb011c97f81410ef2027c299817528ce148429a80e5254201040bd817d008e08549ad80bf048601f402f806111b63cf47868886817f011c0a0817502d221bc02081c31c02464413080bf15c508ce36388e2842b29541f281ff00910836114822d180907fe87184e5157507ee013917483f352242fd4107820e0db20fbc57d0a1900165e087e9137600149cb41f388f6106c25d41f18386010c0bd882083d32c8c00e40e78282039a0f2cb2f2c9641d20f1c7b92f6a316c6a38d351a9e065c24341dd80c208d20e8c0d31006027a0e3c2c7018f1cb43bc85e70e624be42c78f8c80af1ee404980572f5a031c50b8caa80cf0ad454580668377304454c8ce8835b126c26540ad815a2622085c5bf0215067e74083bd198106765728328815b0b9c0568a088317286ca6a41899afe30446c3947d1b0105e636285c482d729540be87ea82a3097ca9c414d85e240920a5c06b23ed04e60a0859c824b09c41378336823f1be443b88a30b9a01e415c4113a612333207fcb8b04820832073c04702ee05ac43740db851e282a046c69b011a34ea05fc05b00be1c62046c69b017e3a6c04680a3008e30ac10f8e7d0d1201d407388d5120e09d4023869b017e3a6c10f808d058e1ccc39184ad01b606242748141045e0d8c80f8dfb146203cc0e885a106c228f421381f7103e3a7206dc0470d3630ac04680a3043e39f403a80e711aa241c05f8e9b0d120d4413a40bf808e0b1c005808c813b20f4b1c408d817e1a6c02380db011a03fc1e685e71b5237ecc5882c70226228c37e809d0b1e1f947c6832f0f320ae2089c22f0282179c0f381a3297e0f2c1e6804703860db4c5882c71722228c7939397048a21c437a40ff8d3613c474980db06a202fc0238c2b028208bc74e81130fe639f403880ff1c620da474d8d3b00ea1a2469d8dfb1d3a0e741e881a504ea079c48285b72e2903fe34d80bf01b6044c73e80711bf63a742788e93011a0e7408f80ff1ca5047e1a88141045e1a6c1839507297a3a6c74789410b1e057465498dd302625ac27a88cd267a5ba2089c58d011a02fc07f81e307a103fe0d2969e811b179434d80ff1d36036c05f831b028208bc02381c303ce58a4b6e94bf0422069445581131d3a20e44188771023e4024c58836d0782249409294b7011a0d3a092cd3b1cfa1a247498e8f0a1a27547a880d905764d942b69280823f036c05f869b02263a740a08da9108208bc0f381a50b1a14a40c38e7d0966362c9b28158822708bc0a081e7034a036c05f831b1dc103fe06d80bf06360f8c49140db8bca036c0a0822f0d36079c0ee81a5270e163c2c68529051a34ec9928e9b1cfa1a242598da926ca340a06dc0bf028208bc34d804701b637ec2f281e72c520774a5f81a5270e163c2c68d3b264a3a6c73e83630d1243d407f8b3705fa4e5cafd82bf058e0d2c451838681ff48acc6185650419036e2f28141045e036c51a858d02b60b74518869b017e0f3474e80af008e5b74a5f850d1a764c9429f8f5101b20d840ab88190551036e34d8da9028208bc19285e503ce58a49c3809b2a7e4c9480f8cae817f0504b8040a7879e0efc1ec4073845e029c039818c814f070c11780a7017e036a071c72d0e4d036e5b6882081931ccc53c40bf8102100c11780810c72062a053c1c3150901ce0a081e90636078a038c36706d60d4434d8047022601c48fb841d00e6029c6028c0706e22ff2053d78b1b9e23fc6c9407397fe363c54a8dac80e3044c1b3836b06a2050434d822f008e01c42ce85b700e6029c5f88c2b182a30b434488bd13fa26d414140a780e6050411780710b3a16dca7a80a3008e0694089836706d60d4434d80a7017e38c43c88d3b00ea1a241a880e711aa27dc5e582331d324bfc47e40bf912e5b24118807b136202f403a899113ee202c68c965308921092053c0c11d3601d41e285a90c0101ce0a0822f00e216742db94f501460694089836706d60d4434d80471e0601cc05380c100ea02fc05e902b11263bfc3898e1e817f011c34d835106d60d9c0898071034a0504117859d0b6e3c0c03980a7018201d421e83f5123a413a053c229028208bc2ce85b71e0653d405183c7034a1a6caad894f11b2029c68f80750d32038c3c780bd1016390a053c2292ab6252c4fb89351132071c3ad8327059258c40ff8a7a80e7))) (q (ReplayFast.packedGroup 6 0x2d34899872882c3346c01040cb8dda1c04220865f1d6502ee01e80270e621cb40e080ca80ef00f4013873100421cb403b81c101821edc38784eb01761c6203bc03100ee01b42758015001e0e7401e80270e620084273872d00de09dca6698b10dfa0b1c104901f04560ac439980fb038a058414080a9047609342db8061119a097c11a4161802a08bc1fa899314f103ee29481dd137a2dbc60780a904662e1c1404077801e01a4010406d8062003c010831f00d213ac29980412fda14d40be8141007a009c39884e703861cb403b8779144a12cc36381c100da3c3455a40d1838e2672036c03d0e5a1c3c398806d069a14742688190819700f40138731070e0d1205dc72d01d201b42638513032102461ea88a309bd01f60b8818301360dfc04c86d880db0d3c29486e8801f009c018872d286601b481d8315062621d4436800f045e5c3c068400f82b6009c20f802100621cb4398943300da0a2c03e80e909ce21f43f1809926ca132c81d831506260bc443a886d2d4a0e7401e84eb00de063436c85672e1e2b940ed8205001e46bc0488a2f05520d841138157007208841d691be801f01bc007870101821ec48d9400f8cbe0244136800e81233394814978517ea0b3c6aa407d804e40ec018806d062a1f8c195803d0e621cb43858d03038218dc55c807d03be0952036c027286621b481d815b083e00c4010806d01d201f6398872d004e1f8c01e81c30dd2010c20a849502c501b61bf890f06fe03ea018c03d004e1cc4010872d0062056c20f87e3207603a47008091025201f40368713137901f63968e010bc24d94094874f096500c601e80270e6201f40188043008202ec1c3858f0f561cb4041870b05aa032c3f540bb807a1cb403e8e0131620ac439980410086004c398802101d201a40b589bd033204a203ec03d0e62008439680911c0202ec0b0817d00fa03a40948061048501f60a3807c82c302ec01e872d0e46380404880270e6206b40b081c502f21ca20b0c7ab09d65fb4076872d01061c2c599858b019704a40b087b90ef6032a0d6c4eb2fda1cb401e8e0101221cc401080e902d6162c0944199864211f426889b882c32b3c0cc4129a156020c2258445022a37e493440bb807a1cb439880830122008417f87b101760ca41828a5d182102ee398872d007a020c01082ff0f62009c0be90ab0fd603a422586ed0181024600e803d0e62139c3968091028205f429a853121561fac427835c812300f439687330e460074013873109ce070c25184d103da024432a851d0e8e064433b81610a5242acad3835c81230ca41b1403d894e03cc094803d09d6070c01394330e5a00fc398849b167a00840ad841f01d21e8481d87e305ae2d340c1809101765ab41fe412989d604a40d0c01529a904a6079822f007a13ac16b80a30042139c037812903420b0c00580e915d2302c608856f00f5068617581a1162504a6117803d09d60b5c19083290e9a04a443a94f1143a0844589412989d60b5c1948321045e0ba4399821b071e2c4a01ec03f09d61f2c04a80210e62009c0e182910d8a44ec0da86390e5a0b5c00584ab0e660dd410d81a12cf628140d28297009a12e4151816b06560f7c178812905521bb41138eef007a246a094c36f21ee04a446f92b504a244c20b5c06901360c82013c05f2be213ac7a8805f0e621cb438580270f560e1c0b58d0319462ae4220865f25be00c4759416b89d605aa013c4eb004e05ae02f82af002a3cb2013c72d00421cc46518d0301d20d34220870f157215f4a1140218e62008427582d7007e070c396806f002a03ccaf885a10cd6205c05d8299081e016c0ec8291227626f40d681f9004e14a400e9657051d009e275800b169e0d2c7098f3c804301ac3988371004e00845a74027804e45d4010c021005e14d40b5402786e21cc48c091e717521c2c5988a43004200ec3d58eb280431cb48aa84eb002a5334899873304361e2c8f3837d31620ac41cb88110042303c2b08b40804313443969155073a1cc41b8837d09ce13ac385806f137a1fbc0178003212e45d440d834b14860aa4578802707b60fac35686ab00410e5e398837106fa139c275805707aa0e144de87ef005e425a1c3d8f509a253fc2c2951086fb01ac0a0872d22aa0e1c017837c870f303cb4f437d8e5a01ac363969486eb05040e1858b15d90a46275808505210dc627580150e5a32bc8aa94cd00c2134439989b8868b1cb41a28d0286c722bc0b043458e5a1c2c6518ab9068a18da1a7cd030e1e111455c434d9946112c681434b8182350c69a892f17e50cf66d48c05138e36ea19bc1c3102d0b5e0a082d729a90cd645395488667159ca7f8ae0865f33c4677947d19f10c1e5f183351865038605180e103ce06540b242f3808e3092163c04701d20b1a177c3c70bc10b9e6608cb9197a15ac1ba40e992520d4407487a7293e0b76268809681d313ac07482e705ba206c177806f05e60d946a48e3d117e0be62688d4285e70e6c0a3892902b60d44177806f05ba206c27580e905ce0bcc2b3818d045e0c1ca1682f885e70b7476082ef09d601bc40d80e905ce22fc2688ea885df0b7427580e905ce24a40ad8351163e0c1c17780a905f10bbe494815b06a22c7c1cd97ab05e6159c1778ec11d52649c1ba42dd9252056c1cd835105b90c1e62d83651981) (q (ReplayFast.packedGroup 6 0x17f40e18aab028208bc47a953f320a038470240cb819630e2070c22d113e0fc44a38939142e16e45558e3907c65a7c72d8195040d03460ae8047096a13cc44f856701d203444e3806f279e02ba068ca170b6e011c61c86270b720c1a052c0e92f163a9c07489c700de0314bc583dd197a013e5248db4802308a407483f1128e24e44a789b5129627dc06583db03861cb4c8e85e301f603144e380f514f601bc17380a30066050411784f104061a1424e80e101a2159c1ce83cd009e029469482cd2f16420c5cb8b9b1d5e3adc72e815329f61e3ca1d930d04fa004439d875f0f8219fc46e40fb9d523a9c26a8ea281eb03a4075c0c5149203465568f9a8197032c00584d109ce3aac76180d101d60244bc58a1700de159c2db84d7105103ae0758d4e81a3353c2688eab09ce3b0c065800b08020344075c35106be0d647068e3f0f3a163c3bf811c81a33ad4062822907b60fc40488a1714f6253c03785b712fe4f641a38cc3037205941278155097638fc23d938911f2101a065c22901d23b1c1f8894f136a25fc06584d109ce3aac761950d142e159c53485b702ba5b5c2808a5310ea07cc2d640cb81d2139c7618a1709ce03a441480cb07ba01bc26889c71d55032e2738ec301d23b1c534978a818719048ca40af89d6139c02b40ad8456088c34d8e7c80ef3a0c74084eb184a03a473e822b111a40b402b8e79015a01dc2c187f3014613c473d40ad8b6e5a6486e4081a1ba01de9b1947280e70d440a0938280a3537c1e580dd109d006600c9160806b1de45ab40198aae176a004c009094a4652004c073231e00748238051231a00642238451094e46248c990b12296125425187ab0012462c8c884b51bc225cc10a89c104f2465a00cc0190a5e01448c680190a6a43dc082801d208e00d48c884a721622da4093849511be11fc8c5405d80ba42c200cc051231a10443658019232e128c8c8884f10322e9403b8651092a462c30f85990cb22b7c75e4077a32e128c8c8881900a201cc8c784110a761b2c427918d0e72007482391930bd60bec76389e713d21fac4b088b52a9624848c491310cea09cca11405180a2147c87b405180a21044039918f003a411c091851d232e145c8c884a7216201dc22889432325014628e91890102464c039918f0c820074823851f21ee00d43ef91730a2e464422384110d96465c2f5884f252620640288ec722be44c4c44875681031044039918f003a411c8c48447042a147c8cb90f7094e42c403b84a3232101de36585b7103206f442781ed198501ce03984a7216101ce29584a5232a12548c584a3232200748238033014643dc5b4851100e6463446f8105024d01ce35792c1052a14448c6405d9c020172036c08b020a22dc14a403d9a9234d47868fcf28bd00c627580d08007138c0014015845e01a445383e30159000e0078003007a03e2001c5e500e601dc01884eb010a0054007822f028200f400184ff01e60694036400389a2050401790f5045e00f40da81c30e5a1c2c4c593d90966000c0d285ab0986124c354862b0c4618cc18482ed2346460c36a89d303ee23949719207024d01de0188567001e00f42738f2480e708bc0a081c30b1a0b42036c6a7058500f6040807709ce01b401e84e700ee02040368dcf1b522264275806f09a20cf2036c4eb010201dc0368c070e160ab4039836510c501ce1178141010201dc273978b142e159c21085b700e501b6040807709c602bc0cd807709ce08bc0408421028201b4396806f28661f8c1778a350186151cbc2889f073a22fc09a80f523ea0e52061c22b1b5a225c06196c8815f139c03b822f01021084115806d00de0e2cbc580af112e5b243f182ef018722fc4d98da511ae47d407580c31ae902be0a2838b2f16363c12b832e812308ac71293168103138c007407da39e4f3203bc7310b1e569a036c0310b1e13ac0e1805f31620ad40188171130202040078567048e139c037806d00ee47dc7cd978b17fe36b434482cb2d9101de6da8dcf1b5233e444c8689041a233a036c1c300be62c415a803102e22604040800f007e26f42b3813d09ce01bc03681ed073a0f3403b403d807a33e203bc4eb09a21c8401e86432f0a2c2c5ff406d83a61d3a01ecdcf06ca36a2018c1c3006200fc09840318bca295a013ce81033e3b02007c0270e6201b401e872d1a06003c268803109d605040be804102d205d43f59897017601dc14383ce804f003c2c784eb010a01b43989105007a1cb4681800f070e00c401087eb02c204ac8d08b4d0cc245b2007c031001e0244036803d0e621cb40108027030605f4681807d02e2053c52284eb01d20824c58806905620c9439980fa812300f401387310042139c007809101820c8c51784eb01d201a41048ab10152051c057822f0501024603687310042139c074901f0ade471a036c03100da058c04884eb010a00540658021001e05aa048c4eb010a00543968141008205d44158385012206ca0b5c069064a072c5ae4163819600843988027007a058c3d8872d038203020b1c06d007a1cb452c40cb80da1cc452e40bb942a01dc9de8b5f052501de50a843b12ad01b6018803d09d601b403b800102c2032c05d4161802a070c021852915da2bba065c03109d60054a66800f00da01dc3bf8731007a00041c387ab004e008438580cb02c2) (ReplayFast.packedGroup 6 0x77e012855083bb00248c341db816a41c420341c386ce034206fc22901bd032e008836c800b070c002405583860152023c0470195014602380508177011c05d41d9808e2f7a0eac1c30575074e023869e817f011c05f41bb808e06ea0e8c04703c5015e0238056838f011c0e341c9838609620e0c04707dd06e60238398822f011c08b41ad83861c6a0d3c1c3104106860238718833f011c1c84085808e02120ccc1c315e5065e0e18882832b011c0cb4191808e23220c6c047150d062e0e185b48307070c5ec410d808e04320b8c047138505ae0238a2082d3011c49f4165838637a20b1c0472b79058602383a282a7070c38b413d83862eea09ac04715d504c602384ee825f070c512412b83862012093c0471055048e0238c0c823f011c5f8411d808e2fea089c04717fd03ee0238c0681eb011c5f940ef808e30ca075c04717e9037e0238be681bb027c0e8884c81b71cec4e28a4681ab340c3d78a5881a7354c62e8d59090e34da063cf831b9d02d613d8d670e56358a002c7790009011600c8044814b14d40174099a23a29dc21f844b224500364af800d2575020600e8b2e80ef3b0c73e820f1d6d01ce398805880cf0e1c06f405590ea07244134037914608da015c72d1401009e03a807a8033178c408872d0e16138c01392f9109e0af439884d10016126c25380f3003209ac8f996af01d245d4822803723064afc0fd401991461cb40e180270e62129c42792f90cae2bcc27180f309a20af49cb98b101ce00ac027801916e1013e8f996ae80571cb4013884f25f2039c45184eb094e138c00587fd09be00441b683cd2c0245840fb83728033006411c4027b162138c39684eb0dfa002c01380e70056013c05c8055045e290441585a101e607e412e4055809e02e401381c30e5a02d440b82031146039c37e84a70e8e0f343c18f9f03f2522458c86bb08164d044c0404f8056085401386fd094e002c26884e30f0a13ac0c596012b7a228c1b6815b002210e48f989b905b21ffc17b402b804e1cb427581c3005656f402780d503f21e142da825b1541013e01580270f0a1cb400586fd09d60db40278719123a0e045a09488809f1cb445184eb2c021bf43a382110e26013ca44936914e9013e39684eb01b500ae013872d0dfa126c451800b0e8e13ac0e18203016a02e406e881700561e141b68a610f4a21d414b81d70f0202645eb402b801602e401381c3016a205c15a878505122602013c2150dfa129c24d84e709a2138c2758027009209ac2b391f3056a0abc01580b50172037419b81d703aa01cc1618321051900ae01380490ace09ac015883110061e1406980548057228c0e1872d0a0d009e275800303410046273801101ca03a2008c011008e30940568da31cfa009c39681c302b603440a0822f01ca0d9c40d8e811bea013c72683a700565ce473c8607205a26b43ad8b9d1272228c2f397e909be1c8cc5892f9272e39ec522930d059229849a18289056a209c0338a05032610643b0402b8022368c01380d106ce37d40ad80e5009e39341d38e81008e30940568e7d0056264c0d38e7b0ff601dc0408e8280ef1e9c451872311122ce47d8402b8f4e03441b3822f028201dc45187233162086c15a87fd005629d203bc21107a22c4a027cdf51b461cb4101899f2fe22e7405e8076804f004473e8cab009e235c4d980a51036009a052c01129961ed4741404f802232ac0238c251cfa134473b8df10152368a013ce811c42636c2b39739292639ea008c4e7004e004465e8047186a031c1b4881b009d00462688047004e1a6c61a80c706d2206c1b3815b06a23a9c4e3806f279e159c008857d0555004634d881b014a0042063c0d1018e2264013804701d6139c65e804f89a23a9c062804e818f031c01380ef0b1e4482063c027008e1e7407580c701df139c76040eb89ce30d2063c0d109a2031a068c15b01e9031e3ce80e911321e9c01384e71d4e03ac65e4027804e056c07a80d0804f031cbc58567004e03bc398812e81df031cbc58a170b6e009c3968047038603bc07d83671e4e159c45187250436200415992d309a2044a07dc8a30e5a080c391821b0ffa159c0ad8367028208bc9e7808510e229d4b3e8f510b4207ac087854081df227c063978b004e20442fe804701f5034644f80c72f16159c50b8027102217f402380d101de03ee3d3866d09a20042077c56701a216dc451872d289203ec07796ef023e086c40082b3020b134442540fb8e5a0b9408f872481df159c2db8b950566641c26f40d18e621f12063c02706a203a406387310f3a53fc30e8a290ace03bcbc24027804e056c068835101eb000c58f40d182b6009c023889f045a17f41f8978b01c2253c2b389b5279e01bc068866d138e134407d40d1804e056cbc58567279e011c44f80cb142e16e42db80e1028217f4a5b80d10cd65b742688ea4804f03d4023889f019651c42fe80e9004e285cbc5856b1556159ca498cb881eb17f401e8047113e032ca3880e101ea0d7c5558c8b28be631c1d840f581c20d440058047113e032ca3885fd0386047401e810506be1e749c48c8b01ea0b6c2b383b12f0904761a8814127b2000c2db945d147d041601e8359193103d645387ed023a1a5c349871f100a3da2070c00b008e227c06585fd142e16dc07093d900ad0386bc58567142e)))) (q (q (ReplayFast.packedGroup 6 0x129c0918045003202d4a0d857d002e004c21a83d507e5005e0918173030a218402289748017048c1a88019002e02b42b3817f0016129c1b6832b01ce138c25584e7093613440a1816b07b21cb487b904723260fcc66e83ff1b2a113c32680db1e26076c900416b89560ed45918cbb02d6324407e86892f1601d45db909c81cf02b4091858d008902b600584ab01ce048c0e680ad26a6005c00c854103460f6400441a3893e0d441ce83b51646324465d941b034609bca3e8bb6834727b48f395f90725039e0738122802f138c0058017015a00640918b572142050c25381a2802f002c09185250b1a162400b8143024600642b380a316ae04941da8c911976009c0b541a38032027c16c83f28247002c2718122832703440cd4123824612ac09f4123809200640c984a70e62139c27184d100ae048c1354199905201d408b4193894e1cc427184d104d6013c074418f876a416a0c6cf7300a1022e0d884970115062e1c2891c82eb028c00c800b058a5cdc53d414983521144855413f808a043c31c82d282631144222908c821f011458f40fd89360ae205dc0cd013d01f684e84472511010602087d28043411403e802100b101f602c904501b2125424c91a3092e126c8bf90af0c1e43d40208175092e036424d84d122fe411400198cd0076125424c91a3066e4b7c31e85ab09ce1c2c02f840d12b2273c03e839d15a603bc154803c80fb1c2c2068959139e460c8b9884526521aa405d9146804704c406c8405208a008c020817d01fa425a011c13102920364202872d234613b44af8ac121ea4114c6680d9029200ec098802303ea544431586712dae124a011c8d111ce008c3f8947a801b0364202872d2346411401d805f23e64b7c02090f500fa091401181bd09da0034388407da08a017c96f804121ea19bc001872d319a0364008807d04ce257c31586730926043c5608eee821f0bc409f82c301fe043c1ec415f81b205240af803b807642ba0afc0d9029f1cb438591832ada45e20a4d04500b2000c27198cd2c7d04c652a904481b300bc8ba40a584de10f4668402fa08a00bc295904501b20f8401780a5119a147c8be917b06b646048979177088a1972091c64d0051042e02c805189ce04c46ff81231bf60144644810b1afd04c6c8e80511912053c6fd8123026230442b796c91366235c2688df7029237c20aac0c50b05053e2718df480a3014410f8df480a3048c02880751a0d014602c80510282000c268818f1bee159c6fd814f117e048a0a7c897112230440028dfe829302a46bf413980520042002c0cd026204e43bc858f22c20c64002413980e6163c3bc830b2a36128c9cb41318bc6071c1858779114222ba066c30b01990276396809c82571cb45eb412596120772002c5e30009036e17e80da8243036419a4101b11e0b82079c72d16c503c6365822081df1cb47cf40d58e5a4be2065c30b22dd032618584c881430a6c05040c385e2368205cc15f043502b60a08a40813b04ac17a408f85fa2272046c56f0461022e396890080db05040d34051887a011402c404d89a2157a022c5e5002d00fe39884a301962cbc0c383f2802f005c0a081ed00321cc404e40318e660b8a00bc731002e00fc45184d1028208bc00c81e703464f643ca803100a262c41b686fd2c3e0a7c022804d2d8647cc7d8404d8dfa228c1858193009a066420a85da809b1bf400c810f0a52062c19f890111c501160a0822f0e621a6c00b803f0032079c0d1803106da0144c5888a30dfa587c14f801109a24f643ca8811073a1c2c1a8830b09ae3334b258193008a12cc0f888cb009a59f412e878b272e1aa43ad806d236e022c0c691ab0182023c814408b861647248e291c72202093434086d3237a45a4081847f139901b6653806d049a1114045916321f646b445c91a880db0fe48e6916d220a42fc8df823f007201b2038cc11025a078434491c6808b12544ea40178e621a6c03883cd008a005c0798639279d01460a0830b045e01442ce8731007d01160468731008902360a081ed073a0d4411781e7034a0f441b5881b27b243741f589471272253c46c804706360c2c0468ec11b6a397475b943b0e6209dc00b80d50e1d02360a081ed073a4f64b3b85b9045a159c07784d709a201bc98b8ea4808b0d4401f836b00e208bc09c801727b2135c037826910360c2cbd68ab504ee2404022808d05e63a0c7268e7b015a544c54780f0808b0fac9e9894728c6538472e4017807e061c0228017082e052200bc03f045e011400b93d90282079c0c381730ace0274038813904d20dac40d836706a20f7405c90dd21b60fac4a5893501860c2c7cd8d51059a5e2c68186030f1e38ec0aa8124818708bc0a7810102f218ac31987a9085902e60a0822f03ce068c134830b073e032455a4045807e05cc04e822f027201140e780b9065a0484284803f045e0d9c0388173013a04e402280bd0146159c134836b103604d4a20808d21ba2a4a04ec141007e01c4117813904d20bc40da830b03da43dc8c980c3094e154c8c3403f807e0e74147870c807f00fc0a0822f07a206940f3863903ae00c41b683d10e661c8cc588713140e0ad404e403f828207b40988187007e00744788142826305040f69193208e04c40a1c00b019504c622784a7230d012e0a1804a81bf04c444d80df0381) (q (ReplayFast.packedGroup 6 0x1cc400280350006024c003803d0066139c0e3801300161d648f9800080a700f42738035038e001c00987ab09a21cc40028003012600cc8f3903f0636331c40c85e513d900063d5800b0e5a1c2c6818d0b15720c6c18c865f14b2000475988191946128c55a40338e5a1c248f991e7006500f62738035038e001c00880051b4636446da835901c100ce005872d21821c2c3018d031572342c01983f700a6197c18d830d063245648838221019608f4044868b020622ca003c0350126000c0028731007a1cc401a8003036a13448f991e7000e128c069400780161cb438591a3000e2cb45c080a10b3d024e01a81c7062d01de06f801b00ee03dc6dd8dd11b5201d498b8893102901debc283e700ed01f607b8dbb1b2637446d48075018a0d640db4077af0a18044d988d71b4a50dc089405d80161cb48f38e00809f002c3968125003a05f42598f4521ee4d9402e402fa3e6139c005872d22aa003403780751e8600a40b08495094600bca0d8116801b002c0af8497001900f61b5903e806b163c3988035009e02dc398804f000a024c03e8779007a5ed43bf89f8807b01f402780490f921de43ad803d0146229c18d83d3260a01da049c07d0e6200d4027804906a21de426891f3087202ba03ec731006a013c2688cd508721fac1a8872d016602ba027c0350e62229c042804f0fd61f94c39817b0f2e0a92027c731014601f424b806f006a0014453800b0e5a1c2c027935b001e057c40e833b0bee28f40668a2e809f028c453877900fa00d439884d109ce0d443e4836b06d205bc0c082492a221df406d81972a720ad404f804f017501f6c66803d006a001439880a309a2229c005872d0966024c056807d01ae4d6c56a835106d6203406dc24b015d035e40e89a50bee0d8203ec03500161cb42598731015a28ac04288a701ad00f601a8731114e002c39685b7096600f404280ad145601f406bc885039101f601e803500161cb43988005114e028c385807d26b6003c40e833b0bee0aa452180cd8dda24b4354812e80fb00d4005872d0b6e12cc3988093007a02b4273835116ae0dac03e80bb965e015a056d8cd01461cc4268838731ea544466a89a52dae2b5201ec72d0e6216dc0498035001612cc00280a309a2229c01e91f319aa09ac4d286c316ae5ed406e880706220402049c779115900f639880350872139c04940358e62229c3968495094602b401a8f8d0fca211c3cb8799082a04f40958bc7316100d60568035007901ee03d909880ef0e741a884e701be1ad403b801301c23f1465540ad807a0dac03e8008809f1de43e48388807b1cc405188a7143e1fac9ad8535103a012404280ad038a5d441ec81e8800b1cc4273804f092a128c05d8005019a163c3f5935b0a3a16b406b803d076a0f6405a801d0639035e0018048805f00bc037807e819b033405d8005009e01141da8008819b001405d804507b102ee398804f09461cb405d8779019a60742c7905e8177013c25180bb01a7000c09f40bb809e0dac3bf8731017612543f3819d082a038a05dc53504e902b639888cb00860484c6495a70b1614a43cb817d0221019e10e800880cb002c001830e809f019439884e7009e000c1b5800f106602b405d404f809e0dac032404f8e62019426884e7106602b4135804f0219019639884e700160194c58806701a61af413582af02965abc06b40d380ce019439896af01a5019e0328731000601f403380d3030e001418b8b2e80cf019451584e709a203940e98085114e028c56b800300fa1cc400780670f2603e482c82a080cf287c3bc8e6f02fa1f1c07f406589a247cc39888a70146139cc6480db2a22019c0e984352c5610cc08780d3003e01943cc800515ae0ed4073817f02ee0e2483a40e7876a2d143ed83d920e9036e39884e70b0a6374c3990e903de034c02285210b0a61cc3bc83b50a8663742d9905b062e102206bc0111a35034e1a8800509ce34d40708d48817708743c940ad8b1e287a051c6fd31610256005872d04490236023808d1aaa07f469d408d912e285c2c180c51a6d022e2968b1480fb0e7405d407b826201f493d4047823e285c075402780161cb41a6870e8033002c04593648017002c27198cd2c7e002c2718003808a000a005c7310015005e0cc80b480273a0c761889f008d002e53284e3024601141a88019094e004c00b8027015e048c022800b06ce0dac00c8439254e0d742ec4027802613442538123008a002c1b3802720ea10e418c92a7286a06840b18733012a53344dc4027824601141a88019015d005e00984ab094e048c022800b06d60d4400c80c1002e2e7c18c8f16802f134400c80a31f9e05c462b80fd01a60314046802680271344091804500160dac1a880190146159c0098017018205c462b975d01fa034c06b80c5004f05d469d40178026048c00584a70ace134424d84ab008a0d9c1b583510032028c05680170ace01eca0d833102c2009c689407b8ace066408b87770d4a01ec2be97350d3102b6051881b07625e840dc80fd2f1620a40aa8e768027048c0228351003202bc09185670956129c02280df00160d9c1b580190146004c09283d501fa005c0cc81170eee1a9403d86892ece06ba00bcda70059004e0918173030a21840bf84d10956129c0228017005a25d40098ca90869005e268849b0956) (ReplayFast.packedGroup 6 0x5abc0ac80950ab2285430d40078006001c00a9198800f62c437e8001000a011400187310e66001c0ae8015005610e443c94b53092021443a803502a600e41888b57142600ca01cc6fd0a82125c095828707aa041a01ac72d2d5500ce4038b2e80570054c5887310e66001c0ae84d100161cb405b98cd03020184b25804d137218ac01584c50b4d00ae2688001000a000c1a884e700161cb40648ad5096614647f2802700fa00341a94015828e000a003c4d10dfa0004002804509ce005421c817b137e001a00ad2a72a2210d442484330bb229341ae9748800f0114001800b0e5a10e404c8115010a06040b782a5312e2cbc0948664800b0d9c001c0073162001400180330056005439686fd23ce0f3c1ec8039006a029a01cc8030a5a01e45d04035a22a0012019c5e501a5000e00280030066228c1ec4033800a0054042800b119600ac001817d01da003c337806f04ca001400084e70e5a1c2c07c83d901b206244088b77048100ae00a80050002139c02480030cde003c1ec83cf01f2228c401872522fa17dc3d38aac804301bc06c840500161cb426884b30046008200ac007000a0004273800b0e5a1c2c398801500de6334001800f005600bc1548323155a5a9457380d90076053c9718b770d5220441eb85a5058100be00084e7018233c44318cf90ade00ca015c4e7000200140038731002a003c0158003003601bc2b3817d005e03044318cf90067225c45f84d119e500be005872d0e16290c1548227007206f41b0852502ae03fc18180d9029e1ac47b79146805730446748d87023a36040dd856f06f250cc81d8323017a1e84b4189bc802b1cc40038005073a139c0248567207e439c003826b009214a4295800700021cc4135903f01820124002800b0e5a03fc015835715fa0054a1980d10a46137200acae7032200540548c548057001c135821701fe002c94a80010e6240fc06080050e5a1c2c8c2875f230244bc33d844922ee13442518733012e034c15f83d8800f01cc003400986aa09c2003c00106da0d44002839d09ce01141ec83cf1006134400880310f161e9c00387211b860e2c0b4800d0d3236a2003c045000a0f6445184d100020db41e78803316223ac01887a7086600443968007030e178cb578529115d001e00283d911461344000836d079e200cc5888eb00621e9c219801100161cb41a78b410562289c0df400589a2002439880050002139c005872d002200ac700808331620ac4003802f0f4a1e9c2198033001e061c04083512156021c0384033800a0024008802b00161cb439880830e6662c470082b1000e00bc3d287a708665abc25180dd024900be396800b1c0200c40bc9433123a289c0a4402b800a0044398800109ce067c07c8013000e00ac0068dbd1b5a03ec03a80908057373c7ec86892325001e0a08006801b15bca3e816906f63692004c731000a000400584d1002247cc015802f001200cc1a18031006a00f4006843900520fcc045818d076900f6005880303be20ba01ac0090056232c15b4033801200bc015875b09a2139c0028011000230449708acd00a20194a2480df0f1655ac0c68c5321ce0ee40cf4009800200bc608802b09a247cc00280110e62139c0058351067e00c4004876f00a2061cc66800328fa02044178c90801300040178c1100561d6c26891f3000a0044273800b0a5214d42518009296e12740858acd025a037c3449776805f1c8c399802b0e8e13448f9800500221cc400084e7001600bc019833f006200d4b5786550a5214d42518789296e01ec24e8fef1002200c32d82b3194900d60028731002213448f9802b005e00cc19f80310002139c00598cd0006017c465817b030e20bc2048fef04321362019c2c30a6a00d2017c02b09a247cc00280110e620ce41a18341006200bc01982b72d5d00ce005872d319a021446594c520f500be2518525169900ae26891f3000a0044398802f092e128c015803306720c1401ac0412d5d00ce005872d252e28ec0bd83fb037d00ae3968731005e128c32b849709a247cc0028035005600f40198151055e06b201ec05100023044002801109ce0d44a3e803f008a28b201ac4d123e600bc3918733000a0d0c0198085001a1c944384033894600143b78010801b00141a1803106820ce426887310002139c0378003010a003c00694c5031a00ca017c4d123e6001400887230e661cc4005872d109e00bc19c8343068200c401a800909665abc4ec98cd010a531424940358dbe1cb4427800109ce002c180814d071a4c1470081d919ee098403a800303264112017c72d109e13448f9800500221cc40179297147605ec41f402f89a20004005872d001212cc5358e01033d002627384d11196000460891f3000a00443988051005e00241da865b21cd00261b2800928fa3242019c0b5031d00be0058200800f002cb8040058e6200041b684e700161cb4002806922aa001c009c32f0181001e0008069114613441b684e700161cb48aa98b10dfa062406180650e8e006c003800d055e01bc08d81191e85001e005872d22aa5f0479e815f092e0372002c00106da139c005872d000a0304003806904a60cba003c00106da139c005872d00ca027c03491550f250016268800106da019404f8069015e00bc79e4001806a011400080650069000602987ab09a2))) (q (ReplayFast.packedGroup 6 0x1cb40d08caf1a06180c953821301d1001e003857d001200140068011001e0082008c00700120014008851104d6219c09c4011800a0b74008800909ce00140019797208a00340e1802900fe125420a85af002e62c402a80f2801b00240028003028e43d4003872d0a1e148c2928109001a09aca118138801b0024002800305e201bc41280d922f62d3c9e440078012001400182f10e5a0034b7797ab028e01bc042800f0042001c87a80d90b96473c9e4850d22f500360028104801300242f18009000a000c39680f331625aac02a4009800a0344004815b000a0034007806f0006000407484d1002a0a2c00084e7005e2ab4009401580120014006800101d2134400798cd00de000c273805f027600541a18321005e2ab41ce8076802b0024002800d104a000407484d10006003c03784e7170a0ccc0178013900e01da004c0150002002407480050006002c39684a304d62cb45c084390a4e056cbcb8b6523ce0a745c683f2801b00240b387a7002a158c28789268013001400180010012003c00d80132d8a5a9400688cb058e096c268813707aa079404b804e80270014004800f00de00bc001800109ce2ab42688011028e004c16d8077073a0c82009c00b0e5a00240008005001e139c556801309661344037802f010a63340018147003a06cc249960f04c218ac4de806306c1007639680032d56002c25993652dde0014246809d132a060a009c005001e01bc017815b00065bbc04284e711960a2c53a8361064621d4130851119a50036002815b1e563ec2004c4e70012004c05a800c802b001416e400d800a000c00682db20765e5ca2491e70c51003600280490006139c005872d002200342688097005a0ddc29585290339004e002800309a2025c00896af002650ccbcb88752d39004e00484e709a2001404b80112d5e1254a0d800b0e5a479c1bb800d8e16006c67f8ced19f22a44546827e8013004400284d1012e5abc0048011092a001481f800305e20004273800b0e5a479c0248d0b0036031c0a385290d124a540154009800a05b2003c00500de003c268815f092e008a002c045000e000cc588005319a02144658181158a010c02d81a1024e002418d803516be00dc0d94009800200140c3800d008a001c273800b0e5a00cc00e835d215500160068005008a001c00180130066002400a832703fe02540334009802600cc013800d31621cb40058e01056201740028045000e11f404d8009123a020c0a481d08067178c7c08002804f004c01385d1100203ba013c00d00061cb400580131c02009c9b298b10dfa00040028045000e0d442738057028e172c0d587330e62041c04185290291009e00381b1004d004e02280030636004c01b83d51bb200cc009800306324d4c0038027901a5a72004c0010011004e00698b1000a001c001801307921cc439984a30072098c14282870066009c3d181d480730114273800b0e5a180c00b8ab480671c4c0c540278002011400384e7004e104c05289ec804f000402284e7016a16c2009c001008a0f541a884e7004e03042c080030636001c25180d50e621254408800b06324a54186800d05e21cb4110803300761cb401c80128077002c396905714b24754228871302f224748e5401380161c2c06580130d5e57ac470403987f208fc39d808f2f6e441488389e70cfa3bda013c731000e125402283d51022000c0058319252a0c3418d872d0442009c019d1bb21fa023c8b240278e622044001800b06324a54186831b0e5a088401391070196023c8eb402780060c6c39687310442001c251881106320c34006800505e2002c38586af0da6274c4e888e51382009cbdb8012804f002c3968a5904c6331a009d16b21e60f0c856400d80020014022800700060d4417884e700161cb4385802706360c64009800d09a21ccc25184950e620f2426f93970066006457092a70a921c244f68e0f0162331c25087af220900ce0c08043017d00ae005872d00564a0c94790ed016244a2015c00b0e1603c48ab87b3014242fa013c00700061cb425197e7001900660198144801b1344273800106a2004c00280450036015c03e800d1b5a031c50b400780020014022800306a2139c005872d31621bf40038019004e159c0c38185009613440578d8b0e66051404a839d06360f2409a80cf09be02a42a482b50692082c58e891d0c5620d40b284b2804f001c022835100063ae4057401989ce000440d804501be0d4469a819501ea35241f8894f11b237c417c40078056001c39880b6800f00ac003806f005e006439880268033001c037802f00020304c58804506a2139c1588a2700161cb42688019096616dc023808d0152318c50b8c588057001cc5886fd000200141a884e700161cb42b3818723ee00ac451873109a25abc0ac82b1123a05e405c887f109100ae0058001000a000c0c3804b06a2001c273856723ee06140bf98b10dfa01143968d8b0e665abc0ac82b1123a00d40bc80aa800f0004002804500060d44273800b000e159c0c3817f030a012c01584d11b1600ccc58800b0e5a056404a82b1006b2d7c1ea402b80020014003818502e605fc0c38567008a000c1a884e700161cb4451873109a200cc0ac8095005628541e48a788067037c00d838b02d21a240068075204e36a41538d9280571cc4451800b0e5a) (q (ReplayFast.packedGroup 3 0x4424a87230e66105420b8005000601242958529064a0ca436f80010706072c018812b0ce60b7a000c0030022001402485290a560c942b384a30e461ccc2688417000e0004273800b0e5a23bc00f8009207e098c685806d03360062004c00f0006004400280490a5214ac19287230e66001c477802506520e742b3800109ce1e4c004857d14f1003e00298b10266000a006c00f0019004600380050002002c3968011001e09ac953826319b20b1c0354011801a00140248567000e09ac13192a70002139c005819b050500360038005000200340cd8020801b01bc00380010336001424b815e8013001c00280010016) (ReplayFast.packedGroup 0 0x5909c61cc4002800d3162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38975 : (runProg 6 (evenMask 217) (s38975,get4 s38975 0) p38975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h76 h82 h84 h86 h88 h96 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3153 127),Z6659,(R u1 Z3 1)⟩,⟨(R u15 Z739 15),Z3866,Z7578,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4789 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2476 u40 40),Z5543,(R Z2476 u40 40),(R Z2476 u40 40)⟩⟩,⟨⟨(R u76 Z182 76),(R u127 Z3259 127),Z6843,(R u76 Z182 76)⟩,⟨Z1048,Z4176,Z7809,Z1048⟩,⟨(R Z1892 u38 38),(R Z5086 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2663,(R Z5715 u96 96),Z2663,Z2663⟩⟩,⟨⟨Z406,Z3506,(R (R Z7048 u18 18) u82 82),Z406⟩,⟨Z1301,Z4338,Z1301,Z1301⟩,⟨(R u106 Z2110 106),(R Z5218 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z2847 127),(R (R Z5886 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z608 76),Z3688,(R (R Z7235 u18 18) u82 82),(R u76 Z608 76)⟩,⟨Z1479,(R Z4540 u96 96),Z1479,Z1479⟩,⟨Z2276,(R Z5330 u86 86),Z2276,Z2276⟩,⟨(R u106 Z3008 106),(R (R Z6196 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3198,(R (R Z6714 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z3978,Z7675,(R u79 Z757 79)⟩,⟨Z1786,Z4845,Z1786,Z1786⟩,⟨(R u113 Z2525 113),Z5582,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z244,(R u127 Z3291 127),Z6882,Z244⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4206 u84 84),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u102 Z1960 102),Z5128,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2696 u84 84),(R Z5752 u96 96),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z455,Z3540,Z7140,Z455⟩,⟨(R Z1335 u82 82),(R Z4378 u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2172 106),(R Z5244 u84 84),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u88 Z2892 88),Z6019,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z645 79),Z3739,(R (R Z7254 u18 18) u82 82),(R u79 Z645 79)⟩,⟨Z1502,Z4580,Z1502,Z1502⟩,⟨Z2319,(R Z5362 u86 86),Z2319,Z2319⟩,⟨(R u127 Z3057 127),(R (R Z6222 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3221,(R (R Z6749 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4018,Z7701,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,Z4892,Z1821,Z1821⟩,⟨(R u49 Z2542 49),Z5628,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3328,(R (R Z6915 u18 18) u82 82),(R u15 Z305 15)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4248 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 Z2004 104),Z5155,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2739 113),Z5784,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3595,(R (R Z7186 u18 18) u82 82),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1381,Z4448,Z1381,Z1381⟩,⟨(R u106 Z2188 106),(R (R Z5267 u84 84) u96 96),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u49 Z2929 49),Z6095,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z691,Z3773,(R (R Z7281 u18 18) u82 82),Z691⟩,⟨Z1518,Z4700,Z1518,Z1518⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5404 u86 86),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3096,Z6348,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3240 63),Z6815,(R u65 Z118 65)⟩,⟨(R Z964 u84 84),Z4130,Z7731,(R Z964 u84 84)⟩,⟨(R u104 Z1851 104),(R Z5068 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2598 49),Z5671,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z354,Z3415,Z6996,Z354⟩,⟨Z1268,(R Z4294 u86 86),Z1268,Z1268⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5189,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u102 Z2787 102),Z5854,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z551 79),Z3642,(R (R Z7217 u18 18) u82 82),(R u79 Z551 79)⟩,⟨Z1407,Z4494,Z1407,Z1407⟩,⟨Z2238,(R Z5302 u84 84),Z2238,Z2238⟩,⟨Z2983,Z6159,Z2983,Z2983⟩⟩,⟨⟨Z716,Z3830,Z7349,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4757 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2390,Z5509,Z2390,Z2390⟩,⟨Z3116,Z6571,Z3116,Z3116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3164 127),Z6672,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z3875,Z7624,(R u79 Z744 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z4798 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u104 Z2491 104),Z5548,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u1 Z200 1),(R u127 Z3263 127),Z6847,(R u1 Z200 1)⟩,⟨Z1065,Z4186,Z7843,Z1065⟩,⟨(R u102 Z1899 102),(R Z5104 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2667,(R Z5728 u96 96),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z424 1),Z3512,(R (R Z7052 u18 18) u82 82),(R u1 Z424 1)⟩,⟨Z1311,Z4350,Z1311,Z1311⟩,⟨(R u106 Z2116 106),(R Z5225 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2855,(R (R Z5962 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z612 76),Z3703,(R (R Z7239 u18 18) u82 82),(R u76 Z612 76)⟩,⟨Z1483,(R Z4548 u96 96),Z1483,Z1483⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z5337 u86 86),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3013,(R (R Z6202 u18 18) u82 82),Z3013,Z3013⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3202,Z6721,(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R Z3986 u86 86),Z7685,(R u15 Z766 15)⟩,⟨Z1791,(R Z4854 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2529 113),(R Z5587 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z261,(R u127 Z3296 127),(R (R Z6901 u18 18) u82 82),Z261⟩,⟨(R Z1150 u24 24),(R Z4216 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5137,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2700,Z5766,Z2700,Z2700⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3560,Z7170,(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1340 u82 82),Z4392,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2176 106),(R Z5248 u84 84),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u104 Z2899 104),Z6031,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z656 79),Z3749,(R (R Z7259 u18 18) u82 82),(R u79 Z656 79)⟩,⟨Z1506,Z4632,Z1506,Z1506⟩,⟨Z2339,(R (R Z5369 u86 86) u96 96),Z2339,Z2339⟩,⟨Z3068,(R (R Z6227 u18 18) u82 82),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3225,(R (R Z6754 u18 18) u82 82),(R u65 Z70 65)⟩,⟨Z922,Z4030,Z7706,Z922⟩,⟨Z1828,Z4898,Z1828,Z1828⟩,⟨(R u49 Z2547 49),Z5648,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3359,Z6959,(R u15 Z320 15)⟩,⟨Z1235,(R Z4258 u86 86),Z1235,Z1235⟩,⟨Z2015,Z5168,Z2015,Z2015⟩,⟨Z2750,Z5823,Z2750,Z2750⟩⟩,⟨⟨Z502,Z3615,(R (R Z7191 u18 18) u82 82),Z502⟩,⟨Z1389,Z4456,Z1389,Z1389⟩,⟨Z2193,(R Z5273 u84 84),Z2193,Z2193⟩,⟨(R u113 Z2943 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z696,Z3797,(R (R Z7285 u18 18) u82 82),Z696⟩,⟨Z1533,Z4710,Z1533,Z1533⟩,⟨Z2378,(R Z5410 u86 86),Z2378,Z2378⟩,⟨Z3101,Z6460,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z3247 63),Z6824,(R u65 Z129 65)⟩,⟨Z969,Z4140,Z7739,Z969⟩,⟨(R u104 Z1855 104),(R Z5072 u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2623 113),Z5694,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3451,Z7027,(R (R Z377 u24 24) u40 40)⟩,⟨Z1283,(R Z4304 u86 86),Z1283,Z1283⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5194 u84 84) u86 86),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2801 u86 86),Z5858,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u76 Z593 76),Z3656,(R (R Z7222 u18 18) u82 82),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),Z4508,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2247,(R Z5307 u84 84),Z2247,Z2247⟩,⟨(R Z2990 u42 42),(R (R Z6172 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z720,Z3843,Z7435,Z720⟩,⟨(R Z1627 u24 24),Z4767,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u102 Z2394 102),Z5519,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3120,Z6587,Z3120,Z3120⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3177,Z6683,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z3879,Z7642,(R u79 Z748 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z4824,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2509 49),Z5562,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z221 65),(R u63 Z3267 63),Z6854,(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R (R Z4191 u84 84) u86 86),Z7852,(R Z1072 u86 86)⟩,⟨(R u102 Z1907 102),Z5111,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2671,(R Z5741 u96 96),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z437 65),Z3521,Z7114,(R u65 Z437 65)⟩,⟨Z1318,Z4358,Z1318,Z1318⟩,⟨(R u106 Z2164 106),(R Z5232 u84 84),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z5991,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z616 76),Z3719,(R (R Z7244 u18 18) u82 82),(R u76 Z616 76)⟩,⟨Z1493,Z4560,Z1493,Z1493⟩,⟨(R u76 Z2286 76),(R Z5342 u86 86),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3025 63),(R (R Z6211 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨Z35,Z3210,(R (R Z6731 u18 18) u82 82),Z35⟩,⟨(R u79 Z786 79),Z3998,Z7692,(R u79 Z786 79)⟩,⟨Z1809,Z4862,Z1809,Z1809⟩,⟨(R u113 Z2533 113),(R Z5604 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3318,(R (R Z6906 u18 18) u82 82),(R Z272 u38 38)⟩,⟨(R u88 Z1158 88),(R Z4234 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u102 Z1970 102),(R Z5144 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2707 49),Z5776,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3572,(R (R Z7177 u18 18) u82 82),(R u76 Z486 76)⟩,⟨Z1356,Z4412,Z1356,Z1356⟩,⟨(R u106 Z2180 106),(R Z5256 u84 84),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6036 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z660 79),Z3760,(R (R Z7263 u18 18) u82 82),(R u79 Z660 79)⟩,⟨Z1510,Z4644,Z1510,Z1510⟩,⟨Z2344,(R Z5376 u86 86),Z2344,Z2344⟩,⟨Z3086,(R (R Z6232 u18 18) u82 82),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3229,(R (R Z6760 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z938,Z4040,Z7722,Z938⟩,⟨Z1838,(R (R Z5057 u84 84) u86 86),Z1838,Z1838⟩,⟨(R u113 Z2570 113),(R Z5658 u96 96),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3380,Z6977,(R u79 Z335 79)⟩,⟨Z1248,(R (R Z4270 u86 86) u96 96),Z1248,Z1248⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5179,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2771,Z5827,Z2771,Z2771⟩⟩,⟨⟨(R u15 Z524 15),Z3619,(R (R Z7196 u18 18) u82 82),(R u15 Z524 15)⟩,⟨Z1394,Z4468,Z1394,Z1394⟩,⟨Z2203,(R Z5286 u84 84),Z2203,Z2203⟩,⟨(R u113 Z2953 113),Z6124,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z706,Z3814,(R (R Z7289 u18 18) u82 82),Z706⟩,⟨(R (R Z1548 u86 86) u96 96),Z4724,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u102 Z2382 102),(R Z5414 u86 86),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3108,Z6535,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z148,(R u127 Z3251 127),Z6829,Z148⟩,⟨Z990,(R Z4148 u96 96),Z7766,Z990⟩,⟨(R u104 Z1861 104),(R Z5076 u86 86),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2634 113),Z5703,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3458,(R (R Z7038 u18 18) u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1288,Z4314,Z1288,Z1288⟩,⟨(R u104 Z2076 104),(R (R Z5198 u84 84) u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2820 63),Z5863,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u76 Z600 76),Z3665,(R (R Z7226 u18 18) u82 82),(R u76 Z600 76)⟩,⟨Z1452,(R Z4516 u96 96),Z1452,Z1452⟩,⟨(R Z2263 u42 42),(R Z5312 u84 84),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u106 Z2997 106),(R (R Z6184 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z726 15),Z3854,Z7442,(R u15 Z726 15)⟩,⟨(R Z1631 u24 24),(R (R Z4773 u84 84) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5530,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3124,Z6607,Z3124,Z3124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3194,Z6695,(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z3883,Z7650,(R u79 Z752 79)⟩,⟨(R u106 Z1758 106),Z4834,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2515 49),Z5574,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z3271 63),Z6874,(R u65 Z232 65)⟩,⟨Z1085,(R Z4198 u84 84),Z1085,Z1085⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5117,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2687,(R Z5747 u96 96),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z447 65),Z3533,Z7123,(R u65 Z447 65)⟩,⟨Z1326,Z4366,Z1326,Z1326⟩,⟨(R u106 Z2168 106),(R (R Z5236 u84 84) u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2886,Z5999,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z622 15),Z3726,(R (R Z7248 u18 18) u82 82),(R u15 Z622 15)⟩,⟨Z1497,Z4574,Z1497,Z1497⟩,⟨Z2300,(R Z5353 u86 86),Z2300,Z2300⟩,⟨(R u127 Z3049 127),(R (R Z6216 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3216,Z6743,(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R Z4007 u96 96),Z7696,(R u79 Z793 79)⟩,⟨Z1815,Z4867,Z1815,Z1815⟩,⟨(R u113 Z2537 113),Z5612,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3323,(R (R Z6911 u18 18) u82 82),(R u102 Z291 102)⟩,⟨(R u88 Z1165 88),(R Z4240 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1990,Z5151,Z1990,Z1990⟩,⟨(R u113 Z2727 113),Z5780,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3589,(R (R Z7182 u18 18) u82 82),(R u106 Z492 106)⟩,⟨Z1369,(R Z4426 u96 96),Z1369,Z1369⟩,⟨(R u106 Z2184 106),(R (R Z5262 u84 84) u96 96),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u49 Z2920 49),Z6079,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z680,Z3764,(R (R Z7269 u18 18) u82 82),Z680⟩,⟨Z1514,Z4688,Z1514,Z1514⟩,⟨Z2351,(R Z5381 u86 86),Z2351,Z2351⟩,⟨Z3092,Z6275,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z113,(R u63 Z3235 63),Z6776,Z113⟩,⟨Z960,Z4048,Z7727,Z960⟩,⟨Z1847,(R (R Z5062 u84 84) u96 96),Z1847,Z1847⟩,⟨Z2594,Z5664,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z344 79),Z3397,Z6987,(R u79 Z344 79)⟩,⟨Z1261,(R Z4282 u86 86),Z1261,Z1261⟩,⟨(R u104 Z2063 104),Z5184,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2778 u38 38),Z5832,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3635,(R (R Z7200 u18 18) u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1399,Z4476,Z1399,Z1399⟩,⟨Z2223,(R Z5291 u84 84),Z2223,Z2223⟩,⟨Z2961,Z6139,Z2961,Z2961⟩⟩,⟨⟨Z712,Z3826,Z7332,Z712⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z4751 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u106 Z2386 106),Z5444,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3112,Z6552,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R u127 Z3255 127),Z6836,(R Z165 u12 12)⟩,⟨Z1025,Z4168,Z7788,Z1025⟩,⟨Z1868,(R Z5082 u86 86),Z1868,Z1868⟩,⟨Z2647,(R Z5711 u96 96),Z2647,Z2647⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3465,(R (R Z7043 u18 18) u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1294,(R Z4326 u96 96),Z1294,Z1294⟩,⟨(R Z2104 u42 42),(R (R Z5204 u84 84) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z2837 127),Z5868,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z604 76),Z3680,(R (R Z7230 u18 18) u82 82),(R u76 Z604 76)⟩,⟨Z1469,(R Z4536 u96 96),Z1469,Z1469⟩,⟨(R u106 Z2270 106),(R Z5326 u86 86),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z3003 106),(R (R Z6190 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z731 15),Z3861,Z7568,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4783 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5537 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3139 63),Z6619,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3154 127),Z6667,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z3868,Z7584,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4794 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2477,Z5545,Z2477,Z2477⟩⟩,⟨⟨(R u76 Z185 76),(R u127 Z3260 127),Z6844,(R u76 Z185 76)⟩,⟨Z1049,Z4178,Z7815,Z1049⟩,⟨(R Z1893 u38 38),(R Z5087 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2664,(R Z5716 u96 96),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z414 1),Z3508,(R (R Z7049 u18 18) u82 82),(R u1 Z414 1)⟩,⟨Z1304,Z4340,Z1304,Z1304⟩,⟨(R u106 Z2112 106),(R Z5222 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z2849 127),Z5934,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z609 76),Z3697,(R (R Z7236 u18 18) u82 82),(R u76 Z609 76)⟩,⟨Z1480,(R Z4542 u96 96),Z1480,Z1480⟩,⟨(R u76 Z2277 76),(R Z5332 u86 86),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3009,(R (R Z6198 u18 18) u82 82),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3199,Z6715,(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z3980,Z7678,(R u15 Z760 15)⟩,⟨Z1787,Z4848,Z1787,Z1787⟩,⟨(R u113 Z2526 113),Z5583,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z247,(R u127 Z3292 127),(R (R Z6884 u18 18) u82 82),Z247⟩,⟨Z1129,(R (R Z4210 u84 84) u96 96),Z1129,Z1129⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5133,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2697 u84 84),Z5762,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z459,Z3553,Z7142,Z459⟩,⟨(R Z1336 u82 82),(R Z4380 u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2173 106),(R Z5245 u84 84),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6023,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z646 79),Z3742,(R (R Z7255 u18 18) u82 82),(R u79 Z646 79)⟩,⟨Z1503,Z4584,Z1503,Z1503⟩,⟨Z2327,(R (R Z5363 u86 86) u96 96),Z2327,Z2327⟩,⟨(R u127 Z3061 127),(R (R Z6223 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3222,(R (R Z6751 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4020,Z7702,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1822,Z4894,Z1822,Z1822⟩,⟨(R u49 Z2543 49),Z5639,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3347,(R (R Z6916 u18 18) u82 82),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4250 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u104 Z2006 104),Z5156,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2743 113),Z5785,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3596,(R (R Z7187 u18 18) u82 82),(R u76 Z499 76)⟩,⟨Z1382,Z4450,Z1382,Z1382⟩,⟨Z2189,(R Z5269 u84 84),Z2189,Z2189⟩,⟨(R u49 Z2930 49),Z6100,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z692,Z3774,(R (R Z7282 u18 18) u82 82),Z692⟩,⟨Z1519,Z4701,Z1519,Z1519⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5406 u86 86),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3097,Z6406,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z3241 63),Z6818,(R u65 Z126 65)⟩,⟨(R Z965 u84 84),Z4132,Z7736,(R Z965 u84 84)⟩,⟨Z1852,(R Z5069 u84 84),Z1852,Z1852⟩,⟨(R u49 Z2610 49),Z5681,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3417,Z6998,(R Z374 u24 24)⟩,⟨Z1273,(R Z4298 u86 86),Z1273,Z1273⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5190,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2790,Z5855,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z555 79),Z3644,(R (R Z7218 u18 18) u82 82),(R u79 Z555 79)⟩,⟨Z1409,Z4498,Z1409,Z1409⟩,⟨Z2240,(R Z5303 u84 84),Z2240,Z2240⟩,⟨(R Z2986 u42 42),Z6163,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z717,Z3831,Z7365,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4758,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z5510 u96 96),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3117,Z6572,Z3117,Z3117⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3165 127),Z6675,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z3876,Z7633,(R u79 Z745 79)⟩,⟨(R Z1735 u38 38),Z4813,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u104 Z2495 104),Z5549,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3264,Z6851,(R u1 Z201 1)⟩,⟨Z1069,Z4188,Z7844,Z1069⟩,⟨(R u102 Z1900 102),Z5105,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2668,(R Z5730 u96 96),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z426 1),Z3514,Z7070,(R u1 Z426 1)⟩,⟨(R Z1314 u18 18),Z4352,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2121,(R Z5227 u84 84),Z2121,Z2121⟩,⟨Z2859,(R (R Z5963 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z613 76),Z3704,(R (R Z7240 u18 18) u82 82),(R u76 Z613 76)⟩,⟨Z1490,(R Z4550 u96 96),Z1490,Z1490⟩,⟨(R u106 Z2282 106),(R Z5338 u86 86),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3018,(R (R Z6203 u18 18) u82 82),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3203,Z6722,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R Z3988 u86 86),Z7686,(R u15 Z767 15)⟩,⟨Z1796,(R Z4855 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2530 113),Z5588,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z264,(R u127 Z3298 127),(R (R Z6902 u18 18) u82 82),Z264⟩,⟨(R Z1153 u24 24),(R Z4224 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5138 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2701 49),Z5767,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3561,(R (R Z7173 u18 18) u82 82),(R (R Z483 u12 12) u42 42)⟩,⟨Z1341,Z4400,Z1341,Z1341⟩,⟨(R u106 Z2177 106),(R Z5253 u84 84),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u88 Z2900 88),Z6032,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z657 79),Z3756,(R (R Z7260 u18 18) u82 82),(R u79 Z657 79)⟩,⟨Z1507,Z4634,Z1507,Z1507⟩,⟨Z2341,(R (R Z5370 u86 86) u96 96),Z2341,Z2341⟩,⟨Z3071,(R (R Z6228 u18 18) u82 82),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3226,(R (R Z6755 u18 18) u82 82),(R Z87 u82 82)⟩,⟨Z925,Z4032,Z7711,Z925⟩,⟨Z1832,Z4899,Z1832,Z1832⟩,⟨(R u49 Z2549 49),Z5649,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3366,Z6966,(R u79 Z328 79)⟩,⟨Z1236,(R Z4260 u86 86),Z1236,Z1236⟩,⟨Z2029,Z5170,Z2029,Z2029⟩,⟨Z2753,Z5824,Z2753,Z2753⟩⟩,⟨⟨(R u106 Z503 106),Z3616,(R (R Z7192 u18 18) u82 82),(R u106 Z503 106)⟩,⟨Z1390,Z4460,Z1390,Z1390⟩,⟨Z2197,(R Z5274 u84 84),Z2197,Z2197⟩,⟨(R u113 Z2946 113),Z6107,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z697,Z3799,(R (R Z7286 u18 18) u82 82),Z697⟩,⟨Z1536,Z4712,Z1536,Z1536⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z5411 u86 86),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3105,Z6476,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3248 127),Z6825,(R u65 Z130 65)⟩,⟨Z978,Z4142,Z7740,Z978⟩,⟨(R u104 Z1856 104),(R Z5073 u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2624 113),Z5696,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3452,Z7028,(R (R Z378 u24 24) u40 40)⟩,⟨Z1285,(R Z4306 u86 86),Z1285,Z1285⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5195 u84 84) u86 86),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2806,Z5859,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z594 76),Z3658,(R (R Z7223 u18 18) u82 82),(R u76 Z594 76)⟩,⟨(R u76 Z1436 76),Z4510,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2248,(R Z5308 u84 84),Z2248,Z2248⟩,⟨(R Z2991 u42 42),(R (R Z6174 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z721,Z3845,Z7436,Z721⟩,⟨(R Z1628 u24 24),(R (R Z4768 u84 84) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2401,(R Z5521 u96 96),Z2401,Z2401⟩,⟨Z3121,Z6591,Z3121,Z3121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,Z6684,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z3880,Z7643,(R u79 Z749 79)⟩,⟨(R u106 Z1753 106),Z4825,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2510 49),Z5564,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z3268 63),Z6855,(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R Z4192 u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,Z5113,Z1923,Z1923⟩,⟨Z2678,(R Z5743 u96 96),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z440 65),Z3524,Z7115,(R u65 Z440 65)⟩,⟨Z1320,Z4360,Z1320,Z1320⟩,⟨(R u106 Z2165 106),(R Z5233 u84 84),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z5992,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z617 76),Z3721,(R (R Z7245 u18 18) u82 82),(R u76 Z617 76)⟩,⟨Z1494,Z4568,Z1494,Z1494⟩,⟨(R u76 Z2287 76),(R Z5348 u86 86),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3036 63),(R (R Z6212 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3212,Z6737,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),Z4000,Z7693,(R u79 Z788 79)⟩,⟨Z1812,Z4863,Z1812,Z1812⟩,⟨(R u113 Z2534 113),(R Z5605 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3319,(R (R Z6907 u18 18) u82 82),(R u102 Z277 102)⟩,⟨(R u88 Z1159 88),(R Z4236 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u102 Z1975 102),(R Z5146 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2712 49),Z5777,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u76 Z488 76),Z3574,(R (R Z7178 u18 18) u82 82),(R u76 Z488 76)⟩,⟨Z1363,Z4420,Z1363,Z1363⟩,⟨(R u106 Z2181 106),(R Z5257 u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6052,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z669,Z3761,(R (R Z7264 u18 18) u82 82),Z669⟩,⟨Z1511,Z4648,Z1511,Z1511⟩,⟨Z2345,(R Z5377 u86 86),Z2345,Z2345⟩,⟨Z3087,Z6244,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3232 63),(R (R Z6761 u18 18) u82 82),(R u1 Z92 1)⟩,⟨Z940,Z4042,Z7723,Z940⟩,⟨(R Z1843 u40 40),(R Z5059 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2572 113),(R Z5659 u96 96),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3392,Z6979,(R u79 Z340 79)⟩,⟨Z1254,(R (R Z4272 u86 86) u96 96),Z1254,Z1254⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5181,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2774 u38 38),Z5828,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z525 15),Z3620,(R (R Z7197 u18 18) u82 82),(R u15 Z525 15)⟩,⟨Z1395,(R Z4470 u96 96),Z1395,Z1395⟩,⟨Z2204,(R Z5287 u84 84),Z2204,Z2204⟩,⟨(R u113 Z2955 113),Z6131,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z707,Z3816,(R (R Z7290 u18 18) u82 82),Z707⟩,⟨(R Z1549 u96 96),Z4726,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u102 Z2383 102),(R Z5417 u86 86),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3109,Z6536,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z157,(R u127 Z3252 127),Z6830,Z157⟩,⟨(R Z995 u24 24),Z4152,Z7767,(R Z995 u24 24)⟩,⟨(R u104 Z1862 104),(R (R Z5077 u86 86) u96 96),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2635 113),Z5704,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z390,Z3460,(R (R Z7040 u18 18) u82 82),Z390⟩,⟨Z1289,Z4316,Z1289,Z1289⟩,⟨(R u104 Z2081 104),(R (R Z5200 u84 84) u86 86),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z2824 63),Z5864,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u76 Z601 76),Z3666,(R (R Z7227 u18 18) u82 82),(R u76 Z601 76)⟩,⟨Z1464,(R Z4522 u96 96),Z1464,Z1464⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5315 u86 86),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z2998,(R (R Z6186 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z727 15),Z3858,Z7444,(R u15 Z727 15)⟩,⟨Z1659,(R Z4774 u84 84),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5531,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3127 63),Z6611,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3195,Z6703,(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z3885,Z7655,(R u79 Z753 79)⟩,⟨Z1765,Z4836,Z1765,Z1765⟩,⟨(R u49 Z2518 49),Z5576,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z3272 63),Z6875,(R u65 Z237 65)⟩,⟨Z1086,(R Z4200 u84 84),Z1086,Z1086⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5123,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2690,(R Z5748 u96 96),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z449 65),Z3536,Z7128,(R u65 Z449 65)⟩,⟨Z1327,Z4370,Z1327,Z1327⟩,⟨(R u106 Z2169 106),(R Z5237 u84 84),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u104 Z2888 104),Z6000,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z631 15),Z3729,(R (R Z7251 u18 18) u82 82),(R u15 Z631 15)⟩,⟨Z1499,Z4575,Z1499,Z1499⟩,⟨Z2303,(R Z5355 u86 86),Z2303,Z2303⟩,⟨(R u127 Z3050 127),(R (R Z6218 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3218,Z6744,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4008 u96 96),Z7697,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z4877,Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z5613,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3324,(R (R Z6912 u18 18) u82 82),(R Z294 u86 86)⟩,⟨Z1181,(R Z4242 u84 84),Z1181,Z1181⟩,⟨(R Z1999 u40 40),Z5152,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2731 113),Z5781,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3591,(R (R Z7183 u18 18) u82 82),(R u106 Z495 106)⟩,⟨Z1371,(R Z4428 u96 96),Z1371,Z1371⟩,⟨(R u106 Z2185 106),(R (R Z5264 u84 84) u96 96),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u49 Z2921 49),Z6080,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z688,Z3765,(R (R Z7271 u18 18) u82 82),Z688⟩,⟨Z1515,Z4692,Z1515,Z1515⟩,⟨Z2352,(R Z5393 u86 86),Z2352,Z2352⟩,⟨Z3093,Z6276,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3237 63),Z6783,(R u65 Z115 65)⟩,⟨Z961,(R Z4122 u84 84),Z7728,Z961⟩,⟨Z1848,(R Z5063 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2595 49),Z5667,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3399,Z6989,(R u79 Z346 79)⟩,⟨Z1262,(R Z4284 u86 86),Z1262,Z1262⟩,⟨(R u104 Z2064 104),Z5185,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2779 u38 38),Z5833,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3637,(R (R Z7201 u18 18) u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,Z4482,Z1401,Z1401⟩,⟨Z2229,(R Z5298 u84 84),Z2229,Z2229⟩,⟨Z2965,Z6148,Z2965,Z2965⟩⟩,⟨⟨Z713,Z3827,Z7334,Z713⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4752 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u106 Z2387 106),(R Z5460 u96 96),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3113,Z6555,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R u127 Z3256 127),Z6837,(R u76 Z172 76)⟩,⟨Z1031,Z4170,Z7791,Z1031⟩,⟨Z1871,(R Z5083 u86 86),Z1871,Z1871⟩,⟨Z2654,(R Z5712 u96 96),Z2654,Z2654⟩⟩,⟨⟨(R u104 Z397 104),Z3467,(R (R Z7044 u18 18) u82 82),(R u104 Z397 104)⟩,⟨Z1295,(R Z4328 u96 96),Z1295,Z1295⟩,⟨(R Z2105 u42 42),(R (R Z5205 u84 84) u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z2840 127),Z5869,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z605 76),Z3683,(R (R Z7232 u18 18) u82 82),(R u76 Z605 76)⟩,⟨Z1470,(R Z4537 u96 96),Z1470,Z1470⟩,⟨(R u106 Z2271 106),(R Z5327 u86 86),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3004,(R (R Z6192 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z732 15),Z3862,Z7569,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4785 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5538 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3140 63),Z6623,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3162 127),Z6669,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z3873,Z7586,(R u79 Z742 79)⟩,⟨Z1712,(R Z4795 u86 86),Z1712,Z1712⟩,⟨(R Z2478 u40 40),Z5546,(R Z2478 u40 40),(R Z2478 u40 40)⟩⟩,⟨⟨(R Z190 u84 84),(R u127 Z3261 127),Z6845,(R Z190 u84 84)⟩,⟨Z1063,Z4180,Z7834,Z1063⟩,⟨(R Z1894 u38 38),Z5102,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2665,(R Z5726 u96 96),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z415 1),Z3509,(R (R Z7050 u18 18) u82 82),(R u1 Z415 1)⟩,⟨Z1307,Z4346,Z1307,Z1307⟩,⟨(R u106 Z2113 106),(R Z5223 u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z2850 127),Z5956,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z610 76),Z3699,(R (R Z7237 u18 18) u82 82),(R u76 Z610 76)⟩,⟨Z1481,(R Z4544 u96 96),Z1481,Z1481⟩,⟨(R u76 Z2278 76),(R Z5334 u86 86),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u106 Z3010 106),(R (R Z6199 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3200,Z6719,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z3982 u84 84),Z7679,(R u15 Z761 15)⟩,⟨Z1788,(R Z4849 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2527 113),Z5584,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z250,(R u127 Z3293 127),Z6889,Z250⟩,⟨Z1141,(R (R Z4212 u84 84) u96 96),Z1141,Z1141⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5134,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2698 u84 84),Z5763,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z480 u12 12),Z3555,Z7163,(R Z480 u12 12)⟩,⟨(R Z1338 u82 82),Z4382,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2174 106),(R Z5246 u84 84),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 Z2897 104),Z6024,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z647 79),Z3745,(R (R Z7256 u18 18) u82 82),(R u79 Z647 79)⟩,⟨Z1504,Z4585,Z1504,Z1504⟩,⟨Z2328,(R (R Z5365 u86 86) u96 96),Z2328,Z2328⟩,⟨(R u127 Z3062 127),(R (R Z6224 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3223,(R (R Z6752 u18 18) u82 82),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4026,Z7703,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1826,Z4896,Z1826,Z1826⟩,⟨(R u49 Z2544 49),Z5641,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3352,Z6920,(R u15 Z309 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4252 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2009 104),Z5166,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2744 113),Z5786,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3613,(R (R Z7189 u18 18) u82 82),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1383,Z4452,Z1383,Z1383⟩,⟨Z2191,(R Z5271 u84 84),Z2191,Z2191⟩,⟨(R u49 Z2932 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z694,Z3793,(R (R Z7283 u18 18) u82 82),Z694⟩,⟨Z1520,Z4704,Z1520,Z1520⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5407 u86 86),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3099,Z6428,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z3244 63),Z6819,(R u65 Z127 65)⟩,⟨(R Z966 u84 84),Z4136,Z7737,(R Z966 u84 84)⟩,⟨Z1853,(R Z5070 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2621 113),Z5683,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3418,Z7004,(R Z375 u40 40)⟩,⟨Z1274,(R Z4300 u86 86),Z1274,Z1274⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5191,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u102 Z2793 102),Z5856,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z556 79),Z3645,(R (R Z7219 u18 18) u82 82),(R u79 Z556 79)⟩,⟨Z1412,Z4500,Z1412,Z1412⟩,⟨Z2241,(R Z5305 u84 84),Z2241,Z2241⟩,⟨(R Z2988 u42 42),Z6168,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z718,Z3832,Z7426,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4763,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5511,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3118,Z6580,Z3118,Z3118⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3166 127),Z6676,(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z3877,Z7638,(R u79 Z746 79)⟩,⟨(R Z1736 u42 42),(R Z4815 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u104 Z2498 104),Z5550,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z3265 63),Z6852,(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),(R (R Z4189 u84 84) u86 86),Z7845,(R Z1070 u86 86)⟩,⟨(R u102 Z1905 102),Z5109,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2669,(R Z5731 u96 96),Z2669,Z2669⟩⟩,⟨⟨Z429,Z3515,Z7110,Z429⟩,⟨Z1315,Z4354,Z1315,Z1315⟩,⟨Z2135,(R Z5229 u84 84),Z2135,Z2135⟩,⟨(R Z2880 u40 40),(R (R Z5964 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u76 Z614 76),Z3706,(R (R Z7242 u18 18) u82 82),(R u76 Z614 76)⟩,⟨Z1491,(R Z4552 u96 96),Z1491,Z1491⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z5339 u86 86),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨(R u63 Z3019 63),(R (R Z6204 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3208,Z6727,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z3990,Z7688,(R u15 Z768 15)⟩,⟨Z1799,(R Z4857 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2531 113),(R Z5598 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3316 u96 96),(R (R Z6904 u18 18) u82 82),(R Z269 u38 38)⟩,⟨(R Z1154 u24 24),(R Z4230 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5142 u96 96),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2705 49),Z5774,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3563,(R (R Z7175 u18 18) u82 82),(R Z484 u42 42)⟩,⟨Z1343,Z4404,Z1343,Z1343⟩,⟨(R u106 Z2178 106),(R Z5254 u84 84),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6034 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z658 79),Z3758,(R (R Z7261 u18 18) u82 82),(R u79 Z658 79)⟩,⟨Z1508,Z4636,Z1508,Z1508⟩,⟨Z2342,(R (R Z5371 u86 86) u96 96),Z2342,Z2342⟩,⟨Z3083,(R (R Z6230 u18 18) u82 82),Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z88,Z3227,(R (R Z6756 u18 18) u82 82),Z88⟩,⟨Z926,Z4034,Z7719,Z926⟩,⟨Z1833,Z4900,Z1833,Z1833⟩,⟨(R u113 Z2568 113),(R Z5653 u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3372,Z6972,(R u79 Z331 79)⟩,⟨Z1245,(R Z4262 u86 86),Z1245,Z1245⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5171,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2764,Z5825,Z2764,Z2764⟩⟩,⟨⟨(R u106 Z504 106),Z3617,(R (R Z7193 u18 18) u82 82),(R u106 Z504 106)⟩,⟨Z1392,Z4464,Z1392,Z1392⟩,⟨Z2198,(R Z5275 u84 84),Z2198,Z2198⟩,⟨(R u113 Z2947 113),Z6119,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z702,Z3810,(R (R Z7287 u18 18) u82 82),Z702⟩,⟨Z1545,Z4716,Z1545,Z1545⟩,⟨(R u106 Z2380 106),(R Z5412 u86 86),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3106,Z6492,Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3249 127),Z6826,Z139⟩,⟨Z979,Z4144,Z7760,Z979⟩,⟨(R u104 Z1857 104),(R Z5074 u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2632 113),Z5700,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3455,Z7034,(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,(R Z4308 u86 86),Z1286,Z1286⟩,⟨(R u104 Z2073 104),(R (R Z5196 u84 84) u86 86),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 Z2814 63),Z5860,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z595 76),Z3661,(R (R Z7224 u18 18) u82 82),(R u76 Z595 76)⟩,⟨(R (R Z1442 u84 84) u96 96),Z4512,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2250,(R Z5309 u84 84),Z2250,Z2250⟩,⟨Z2992,(R (R Z6176 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z722,Z3847,Z7440,Z722⟩,⟨Z1629,(R Z4770 u84 84),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5522,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3122,Z6595,Z3122,Z3122⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3189,Z6688,(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z3881,Z7647,(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z4827 u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2511 49),Z5565,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z226 65),(R u63 Z3269 63),Z6860,(R u65 Z226 65)⟩,⟨Z1075,(R Z4194 u84 84),Z1075,Z1075⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5114,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2681,(R Z5745 u96 96),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z441 65),Z3525,Z7119,(R u65 Z441 65)⟩,⟨Z1321,Z4362,Z1321,Z1321⟩,⟨(R u106 Z2166 106),(R Z5234 u84 84),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z5994,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z618,Z3722,(R (R Z7246 u18 18) u82 82),Z618⟩,⟨Z1495,Z4572,Z1495,Z1495⟩,⟨(R u76 Z2288 76),(R Z5350 u86 86),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3037 63),(R (R Z6214 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3213,Z6738,(R u1 Z37 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4002,Z7694,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1813,Z4864,Z1813,Z1813⟩,⟨(R u113 Z2535 113),(R Z5606 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3320,(R (R Z6908 u18 18) u82 82),(R u102 Z282 102)⟩,⟨(R u88 Z1161 88),(R Z4238 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1977,(R Z5147 u96 96),Z1977,Z1977⟩,⟨(R u49 Z2717 49),Z5778,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3575,(R (R Z7179 u18 18) u82 82),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1364,Z4422,Z1364,Z1364⟩,⟨(R u106 Z2182 106),(R (R Z5258 u84 84) u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2912,Z6063,Z2912,Z2912⟩⟩,⟨⟨Z671,Z3762,(R (R Z7266 u18 18) u82 82),Z671⟩,⟨Z1512,Z4676,Z1512,Z1512⟩,⟨Z2347,(R Z5378 u86 86),Z2347,Z2347⟩,⟨Z3088,Z6255,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z3233 63),(R (R Z6762 u18 18) u82 82),(R u1 Z101 1)⟩,⟨Z941,Z4044,Z7724,Z941⟩,⟨(R Z1844 u40 40),(R Z5060 u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2575 113),(R Z5661 u96 96),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3394,Z6983,(R u79 Z341 79)⟩,⟨Z1259,(R Z4274 u86 86),Z1259,Z1259⟩,⟨(R u104 Z2061 104),Z5182,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2776 u38 38),Z5829,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z531 15),Z3632,(R (R Z7198 u18 18) u82 82),(R u15 Z531 15)⟩,⟨Z1396,(R Z4472 u96 96),Z1396,Z1396⟩,⟨Z2214,(R Z5288 u84 84),Z2214,Z2214⟩,⟨(R u113 Z2956 113),Z6135,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z708,Z3817,(R (R Z7291 u18 18) u82 82),Z708⟩,⟨(R (R Z1550 u86 86) u96 96),Z4728,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2384,Z5419,Z2384,Z2384⟩,⟨Z3110,Z6539,Z3110,Z3110⟩⟩⟩,⟨⟨⟨Z160,(R u127 Z3253 127),Z6834,Z160⟩,⟨(R (R Z996 u18 18) u24 24),Z4158,Z7768,(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 Z1863 104),(R Z5078 u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2636 113),Z5707,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3462,(R (R Z7041 u18 18) u82 82),(R u88 Z391 88)⟩,⟨Z1291,Z4318,Z1291,Z1291⟩,⟨Z2083,(R (R Z5202 u84 84) u86 86),Z2083,Z2083⟩,⟨(R u63 Z2826 63),Z5865,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z602 76),Z3668,(R (R Z7228 u18 18) u82 82),(R u76 Z602 76)⟩,⟨Z1465,(R Z4524 u96 96),Z1465,Z1465⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z5316 u86 86) u96 96),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u106 Z3001 106),(R (R Z6187 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z728 15),Z3859,Z7450,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4780 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5532 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3128 63),Z6612,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3196,Z6712,(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z3886,Z7656,(R u79 Z754 79)⟩,⟨Z1770,(R Z4838 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2520 49),Z5577,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z3273 63),Z6878,(R u65 Z238 65)⟩,⟨Z1096,(R Z4202 u84 84),Z1096,Z1096⟩,⟨(R u102 Z1956 102),Z5125,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2694,(R Z5749 u96 96),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z450 65),Z3538,Z7132,(R u65 Z450 65)⟩,⟨Z1330,Z4374,Z1330,Z1330⟩,⟨(R u106 Z2170 106),(R Z5241 u84 84),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u88 Z2889 88),Z6008,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z632 15),Z3733,(R (R Z7252 u18 18) u82 82),(R u15 Z632 15)⟩,⟨Z1500,Z4576,Z1500,Z1500⟩,⟨Z2315,(R Z5359 u86 86),Z2315,Z2315⟩,⟨(R u127 Z3051 127),(R (R Z6219 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3219,Z6745,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4010,Z7699,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,Z4879,Z1818,Z1818⟩,⟨(R u113 Z2539 113),Z5615,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z300,Z3325,(R (R Z6913 u18 18) u82 82),Z300⟩,⟨(R u88 Z1218 88),(R Z4244 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2001 u40 40),Z5153,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2733 113),Z5782,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3593,(R (R Z7184 u18 18) u82 82),(R u76 Z496 76)⟩,⟨Z1375,Z4432,Z1375,Z1375⟩,⟨(R u106 Z2186 106),(R (R Z5265 u84 84) u96 96),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u49 Z2926 49),Z6084,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z689,Z3769,(R (R Z7278 u18 18) u82 82),Z689⟩,⟨Z1516,Z4694,Z1516,Z1516⟩,⟨Z2358,(R Z5395 u86 86),Z2358,Z2358⟩,⟨Z3094,Z6287,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3238 63),Z6784,(R u65 Z116 65)⟩,⟨Z962,(R Z4124 u84 84),Z7729,Z962⟩,⟨(R u104 Z1849 104),(R Z5065 u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2596 49),Z5668,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z349,Z3403,Z6991,Z349⟩,⟨Z1265,(R Z4290 u86 86),Z1265,Z1265⟩,⟨(R u104 Z2065 104),Z5186,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2781,Z5834,Z2781,Z2781⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3639,(R (R Z7215 u18 18) u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1403,Z4490,Z1403,Z1403⟩,⟨Z2236,(R Z5299 u84 84),Z2236,Z2236⟩,⟨Z2978,Z6151,Z2978,Z2978⟩⟩,⟨⟨Z714,Z3828,Z7343,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4754,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2388 102),(R Z5462 u96 96),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3114,Z6559,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R u127 Z3257 127),Z6838,(R u76 Z176 76)⟩,⟨Z1032,Z4172,Z7794,Z1032⟩,⟨Z1885,(R Z5084 u86 86),Z1885,Z1885⟩,⟨Z2655,(R Z5713 u96 96),Z2655,Z2655⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3498,(R (R Z7045 u18 18) u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1298,Z4330,Z1298,Z1298⟩,⟨(R Z2107 u42 42),(R (R Z5206 u84 84) u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z2841 127),Z5870,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z606 76),Z3684,(R (R Z7233 u18 18) u82 82),(R u76 Z606 76)⟩,⟨Z1471,(R Z4538 u96 96),Z1471,Z1471⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z5328 u86 86),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u106 Z3005 106),(R (R Z6194 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z734 15),Z3863,Z7572,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4786 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,(R Z5540 u96 96),Z2454,Z2454⟩,⟨(R u127 Z3151 127),Z6628,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3163 127),Z6670,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),Z3874,Z7591,(R u79 Z743 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z4797 u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2479 u40 40),Z5547,(R Z2479 u40 40),(R Z2479 u40 40)⟩⟩,⟨⟨Z194,(R u127 Z3262 127),Z6846,Z194⟩,⟨Z1064,Z4184,Z7836,Z1064⟩,⟨(R Z1896 u38 38),Z5103,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2666,(R Z5727 u96 96),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z421 1),Z3510,(R (R Z7051 u18 18) u82 82),(R u1 Z421 1)⟩,⟨(R Z1310 u18 18),Z4348,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2115 106),(R (R Z5224 u84 84) u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z2852 127),Z5959,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z611 76),Z3701,(R (R Z7238 u18 18) u82 82),(R u76 Z611 76)⟩,⟨Z1482,(R Z4546 u96 96),Z1482,Z1482⟩,⟨(R u106 Z2280 106),(R Z5336 u86 86),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 Z3011 106),(R (R Z6200 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3201,Z6720,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z3984 u84 84),Z7682,(R u15 Z762 15)⟩,⟨Z1789,(R Z4853 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2528 113),Z5586,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z259,(R u127 Z3295 127),Z6896,Z259⟩,⟨Z1142,(R Z4214 u84 84),Z1142,Z1142⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5136,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2699 u84 84),Z5764,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3557,Z7164,(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1339 u82 82),Z4384,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2175 106),(R (R Z5247 u84 84) u96 96),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u88 Z2898 88),Z6028,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z648 79),Z3746,(R (R Z7257 u18 18) u82 82),(R u79 Z648 79)⟩,⟨Z1505,Z4588,Z1505,Z1505⟩,⟨Z2338,(R (R Z5367 u86 86) u96 96),Z2338,Z2338⟩,⟨(R u127 Z3063 127),(R (R Z6226 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3224,(R (R Z6753 u18 18) u82 82),(R u65 Z68 65)⟩,⟨Z917,Z4028,Z7704,Z917⟩,⟨Z1827,Z4897,Z1827,Z1827⟩,⟨(R u49 Z2546 49),Z5643,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3357,Z6929,(R u15 Z317 15)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4254 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 Z2010 104),Z5167,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2745 113),Z5788,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3614,(R (R Z7190 u18 18) u82 82),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1388,Z4454,Z1388,Z1388⟩,⟨Z2192,(R Z5272 u84 84),Z2192,Z2192⟩,⟨(R u113 Z2940 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z695,Z3794,(R (R Z7284 u18 18) u82 82),Z695⟩,⟨Z1532,Z4708,Z1532,Z1532⟩,⟨(R u106 Z2375 106),(R Z5408 u86 86),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3100,Z6448,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z3245 63),Z6820,(R u65 Z128 65)⟩,⟨(R Z967 u84 84),Z4138,Z7738,(R Z967 u84 84)⟩,⟨Z1854,(R Z5071 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2622 113),Z5686,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3420,Z7006,(R (R Z376 u24 24) u40 40)⟩,⟨Z1282,(R Z4302 u86 86),Z1282,Z1282⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5192,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2796 102),Z5857,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z557 79),Z3647,(R (R Z7221 u18 18) u82 82),(R u79 Z557 79)⟩,⟨(R u76 Z1423 76),Z4502,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2242,(R Z5306 u84 84),Z2242,Z2242⟩,⟨(R Z2989 u42 42),(R (R Z6170 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z719,Z3842,Z7434,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4764,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u106 Z2393 106),Z5517,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3119,Z6584,Z3119,Z3119⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3175,Z6679,(R u1 Z15 1)⟩,⟨(R u79 Z747 79),Z3878,Z7640,(R u79 Z747 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z4820,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2503,Z5560,Z2503,Z2503⟩⟩,⟨⟨Z218,(R u63 Z3266 63),Z6853,Z218⟩,⟨(R Z1071 u86 86),(R (R Z4190 u84 84) u86 86),Z7849,(R Z1071 u86 86)⟩,⟨(R u102 Z1906 102),Z5110,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2670,(R Z5739 u96 96),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z434 65),Z3517,Z7112,(R u65 Z434 65)⟩,⟨Z1317,Z4356,Z1317,Z1317⟩,⟨(R u106 Z2163 106),(R Z5231 u84 84),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2881 u24 24),Z5967,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u76 Z615 76),Z3716,(R (R Z7243 u18 18) u82 82),(R u76 Z615 76)⟩,⟨Z1492,Z4558,Z1492,Z1492⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z5341 u86 86) u96 96),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u63 Z3024 63),(R (R Z6210 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,Z6728,(R u65 Z34 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z3996,Z7691,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1800,(R Z4858 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2532 113),(R Z5600 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3317,(R (R Z6905 u18 18) u82 82),(R Z270 u38 38)⟩,⟨(R u88 Z1156 88),(R Z4232 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u102 Z1969 102),(R Z5143 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2706 49),Z5775,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3566,(R (R Z7176 u18 18) u82 82),(R (R Z485 u12 12) u42 42)⟩,⟨Z1355,Z4408,Z1355,Z1355⟩,⟨(R u106 Z2179 106),(R Z5255 u84 84),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u88 Z2903 88),(R (R Z6035 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z659 79),Z3759,(R (R Z7262 u18 18) u82 82),(R u79 Z659 79)⟩,⟨Z1509,Z4640,Z1509,Z1509⟩,⟨Z2343,(R (R Z5372 u86 86) u96 96),Z2343,Z2343⟩,⟨Z3085,(R (R Z6231 u18 18) u82 82),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3228,(R (R Z6759 u18 18) u82 82),(R u1 Z90 1)⟩,⟨Z937,Z4036,Z7721,Z937⟩,⟨Z1834,Z4903,Z1834,Z1834⟩,⟨(R u113 Z2569 113),(R Z5655 u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3376,Z6973,(R u79 Z334 79)⟩,⟨Z1247,(R Z4266 u86 86),Z1247,Z1247⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5178,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2768,Z5826,Z2768,Z2768⟩⟩,⟨⟨Z512,Z3618,(R (R Z7194 u18 18) u82 82),Z512⟩,⟨Z1393,Z4466,Z1393,Z1393⟩,⟨Z2199,(R Z5276 u84 84),Z2199,Z2199⟩,⟨(R u113 Z2952 113),Z6120,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z705,Z3813,(R (R Z7288 u18 18) u82 82),Z705⟩,⟨(R (R Z1547 u86 86) u96 96),Z4720,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u106 Z2381 106),(R Z5413 u86 86),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3107,Z6497,Z3107,Z3107⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3250 127),Z6827,Z141⟩,⟨Z980,(R Z4146 u96 96),Z7763,Z980⟩,⟨Z1860,(R Z5075 u86 86),Z1860,Z1860⟩,⟨(R u113 Z2633 113),Z5701,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3456,(R (R Z7037 u18 18) u82 82),(R u88 Z385 88)⟩,⟨Z1287,(R Z4310 u86 86),Z1287,Z1287⟩,⟨(R u104 Z2074 104),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z2815 63),Z5862,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z599 76),Z3663,(R (R Z7225 u18 18) u82 82),(R u76 Z599 76)⟩,⟨Z1447,(R Z4514 u96 96),Z1447,Z1447⟩,⟨Z2259,(R Z5310 u84 84),Z2259,Z2259⟩,⟨(R u106 Z2994 106),(R (R Z6182 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z723,Z3848,Z7441,Z723⟩,⟨(R Z1630 u24 24),(R Z4771 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5528,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3123,Z6600,Z3123,Z3123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3191,Z6691,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z3882,Z7649,(R u79 Z751 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z4828,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2512 49),Z5573,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z3270 63),Z6871,(R u65 Z227 65)⟩,⟨Z1084,(R Z4196 u84 84),Z1084,Z1084⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5116 u96 96),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2684,(R Z5746 u96 96),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z446 65),Z3528,Z7122,(R u65 Z446 65)⟩,⟨Z1324,Z4364,Z1324,Z1324⟩,⟨(R u106 Z2167 106),(R Z5235 u84 84),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z5996,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z621 15),Z3725,(R (R Z7247 u18 18) u82 82),(R u15 Z621 15)⟩,⟨Z1496,Z4573,Z1496,Z1496⟩,⟨Z2295,(R (R Z5352 u86 86) u96 96),Z2295,Z2295⟩,⟨(R u127 Z3045 127),(R (R Z6215 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3214,Z6739,(R u1 Z39 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4006 u96 96),Z7695,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1814,Z4866,Z1814,Z1814⟩,⟨(R u113 Z2536 113),(R Z5607 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3321,(R (R Z6909 u18 18) u82 82),(R u102 Z288 102)⟩,⟨(R u88 Z1162 88),(R Z4239 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1989,Z5149,Z1989,Z1989⟩,⟨(R u49 Z2719 49),Z5779,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z491,Z3578,(R (R Z7180 u18 18) u82 82),Z491⟩,⟨Z1366,Z4424,Z1366,Z1366⟩,⟨(R u106 Z2183 106),(R (R Z5260 u84 84) u96 96),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2914 49),Z6071,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z679,Z3763,(R (R Z7267 u18 18) u82 82),Z679⟩,⟨Z1513,Z4680,Z1513,Z1513⟩,⟨Z2348,(R Z5380 u86 86),Z2348,Z2348⟩,⟨Z3091,Z6263,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3234 63),(R (R Z6763 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z943,Z4046,Z7726,Z943⟩,⟨(R u104 Z1845 104),(R Z5061 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2593 u82 82),(R Z5662 u96 96),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u79 Z343 79),Z3395,Z6986,(R u79 Z343 79)⟩,⟨Z1260,(R Z4276 u86 86),Z1260,Z1260⟩,⟨(R u104 Z2062 104),Z5183,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2777 u38 38),Z5831,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3633,(R (R Z7199 u18 18) u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1398,Z4474,Z1398,Z1398⟩,⟨Z2217,(R Z5290 u84 84),Z2217,Z2217⟩,⟨(R u113 Z2958 113),Z6136,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z711,Z3823,(R (R Z7292 u18 18) u82 82),Z711⟩,⟨(R Z1551 u86 86),Z4732,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5427,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3111,Z6551,Z3111,Z3111⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u127 Z3254 127),Z6835,(R Z163 u12 12)⟩,⟨Z1023,Z4160,Z7787,Z1023⟩,⟨Z1864,(R Z5080 u86 86),Z1864,Z1864⟩,⟨Z2645,(R Z5709 u96 96),Z2645,Z2645⟩⟩,⟨⟨(R u104 Z392 104),Z3464,(R (R Z7042 u18 18) u82 82),(R u104 Z392 104)⟩,⟨Z1292,Z4322,Z1292,Z1292⟩,⟨Z2096,(R (R Z5203 u84 84) u86 86),Z2096,Z2096⟩,⟨(R u127 Z2834 127),Z5867,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z603 76),Z3670,(R (R Z7229 u18 18) u82 82),(R u76 Z603 76)⟩,⟨Z1468,(R Z4532 u96 96),Z1468,Z1468⟩,⟨(R u106 Z2269 106),(R Z5323 u86 86),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3002,(R (R Z6188 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z730 15),Z3860,Z7458,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4782 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5534 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3137 63),Z6615,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3197,Z6713,(R u65 Z25 65)⟩,⟨(R u79 Z755 79),Z3918,Z7657,(R u79 Z755 79)⟩,⟨Z1783,Z4839,Z1783,Z1783⟩,⟨(R u49 Z2524 49),Z5579,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z3274 63),Z6881,(R u65 Z239 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4204 u84 84),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u102 Z1957 102),(R Z5127 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2695 u84 84),(R Z5750 u96 96),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z452 65),Z3539,Z7134,(R u65 Z452 65)⟩,⟨Z1333,Z4376,Z1333,Z1333⟩,⟨(R u106 Z2171 106),(R Z5243 u84 84),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u104 Z2891 104),Z6011,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z634 15),Z3735,(R (R Z7253 u18 18) u82 82),(R u15 Z634 15)⟩,⟨Z1501,Z4578,Z1501,Z1501⟩,⟨Z2318,(R Z5361 u86 86),Z2318,Z2318⟩,⟨(R u127 Z3056 127),(R (R Z6220 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3220,(R (R Z6748 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4012,Z7700,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1820,Z4890,Z1820,Z1820⟩,⟨(R u113 Z2540 113),Z5616,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3326,(R (R Z6914 u18 18) u82 82),(R u15 Z302 15)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4246 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2002 u40 40),Z5154,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2738 113),Z5783,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u76 Z497 76),Z3594,(R (R Z7185 u18 18) u82 82),(R u76 Z497 76)⟩,⟨Z1376,Z4440,Z1376,Z1376⟩,⟨(R u106 Z2187 106),(R (R Z5266 u84 84) u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u49 Z2927 49),Z6087,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z690,Z3771,(R (R Z7280 u18 18) u82 82),Z690⟩,⟨Z1517,Z4696,Z1517,Z1517⟩,⟨Z2364,(R Z5396 u86 86),Z2364,Z2364⟩,⟨Z3095,Z6335,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3239 63),Z6790,(R u65 Z117 65)⟩,⟨Z963,(R Z4126 u86 86),Z7730,Z963⟩,⟨(R u104 Z1850 104),(R Z5067 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2597 49),Z5670,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z353,Z3412,Z6992,Z353⟩,⟨Z1267,(R Z4292 u86 86),Z1267,Z1267⟩,⟨(R u104 Z2066 104),Z5188,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 Z2782 102),Z5853,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z550 79),Z3641,(R (R Z7216 u18 18) u82 82),(R u79 Z550 79)⟩,⟨Z1405,Z4492,Z1405,Z1405⟩,⟨Z2237,(R Z5301 u84 84),Z2237,Z2237⟩,⟨Z2980,Z6155,Z2980,Z2980⟩⟩,⟨⟨Z715,Z3829,Z7344,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4756,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2389 102),Z5495,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3115,Z6563,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R u127 Z3258 127),Z6839,(R u76 Z178 76)⟩,⟨Z1046,Z4174,Z7795,Z1046⟩,⟨Z1887,(R Z5085 u86 86),Z1887,Z1887⟩,⟨Z2656,(R Z5714 u96 96),Z2656,Z2656⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3500,(R (R Z7047 u18 18) u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1300,Z4332,Z1300,Z1300⟩,⟨(R Z2108 u42 42),(R (R Z5207 u84 84) u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z2846 127),Z5871,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z607 76),Z3686,(R (R Z7234 u18 18) u82 82),(R u76 Z607 76)⟩,⟨Z1478,(R Z4539 u96 96),Z1478,Z1478⟩,⟨(R u76 Z2275 76),(R (R Z5329 u86 86) u96 96),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u106 Z3007 106),(R (R Z6195 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z735 15),Z3864,Z7577,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4788 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2475 u40 40),(R Z5541 u96 96),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3152 127),Z6656,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38975 ok38975)
