import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 9002983983354093436978) (lf 57349)) (node (lf 10805780625) (lf 1080981571400237142) (lf 10805780625) (lf 10805780625)) (node (lf 14698537163) (lf 138546787123244) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 1004418177570586674) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812045835) (lf 3293515) (lf 8117540278809540624454) (lf 1812045835)) (node (lf 1466419) (lf 123155503644696) (lf 1466419) (lf 1466419)) (node (lf 2007251) (lf 9298140900131284402234) (lf 2007251) (lf 2007251)) (node (lf 7718199347) (lf 1044957722250641476) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 3252619) (lf 5570453523) (lf 5570453523)) (node (lf 136901614280857) (lf 138548935098396) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956933029675210) (lf 122609640030271) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 1098999263142862940) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550643867) (lf 1638563) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 12214337590) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 1044940126306500620) (lf 1892547) (lf 1892547)) (node (lf 1007727) (lf 7748524300655548481548) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1204363) (lf 3260709) (lf 7969885253729721565240) (lf 1204363)) (node (lf 100617059360903) (lf 9150269686876188377104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1941645) (lf 1135030259721961516) (lf 1941645) (lf 1941645)) (node (lf 13429788191944845590572) (lf 909828286174543928) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3211609) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094074931) (lf 7896017195049270280216) (lf 4094074931) (lf 4094074931)) (node (lf 47834326425623) (lf 1135039055815114816) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250566708) (lf 1004423676470984774) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147957893) (lf 3506559) (lf 12147957893) (lf 12147957893)) (node (lf 102816351084699) (lf 9297969746852769595420) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810651) (lf 860290892048072712) (lf 1810651) (lf 1810651)) (node (lf 8255266907) (lf 6936741458422261956616) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127663781805736280076) (lf 138551552344108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 16107044928) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 958565) (lf 882810541465698342) (lf 958565) (lf 958565)) (node (lf 2023615) (lf 8117414160427787976742) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3375413) (lf 9002893916859104002108) (lf 1105927)) (node (lf 129205167022219) (lf 1008885487811166224) (lf 129205167022219) (lf 129205167022219)) (node (lf 1843407) (lf 1008916279774150708) (lf 1843407) (lf 1843407)) (node (lf 16175194343) (lf 891817742196850748) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3514795) (lf 5301985295) (lf 5301985295)) (node (lf 16443220149) (lf 963880281621315608) (lf 16443220149) (lf 16443220149)) (node (lf 66526963769369) (lf 1117015866312949856) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 1044946171204460618) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 13087473688) (lf 14429659287) (lf 14429659287)) (node (lf 33539064438813) (lf 1117002669220626460) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 1044940126038065160) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 6936741460621285212172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 109964250497078) (lf 270351) (lf 270351)) (node (lf 118210990497927) (lf 131955757547606) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1099000915765919782) (lf 16577798375) (lf 16577798375)) (node (lf 17249050873) (lf 7453331375972059414570) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 9003002003250161090620) (lf 7305658333200028598407)) (node (lf 1433647) (lf 900805697581842456) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 1008916279908368438) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192107241) (lf 891820484734795844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 3260781) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 8265123213309972791320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711884953) (lf 9150566962934502342742) (lf 16711884953) (lf 16711884953)) (node (lf 66528440295513) (lf 1062972121699680338) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14563877015) (lf 1116999920173121560) (lf 14563877015) (lf 14563877015)) (node (lf 103916332548252) (lf 12214255660) (lf 103916332548252) (lf 103916332548252)) (node (lf 843877) (lf 882810539720867852) (lf 843877) (lf 843877)) (node (lf 141304224653501) (lf 7748461250260765179916) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564823) (lf 117661167542358) (lf 1564823) (lf 1564823)) (node (lf 15638012101) (lf 109963242799148) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803301) (lf 1004423674591936554) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211529) (lf 7748461271151486107698) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 7453331383668640809016) (lf 90119)) (node (lf 1400995) (lf 1080983770423492698) (lf 1400995) (lf 1400995)) (node (lf 1663173) (lf 131954818023468) (lf 1663173) (lf 1663173)) (node (lf 16040943819) (lf 1004423675128807474) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033385995) (lf 3539279) (lf 9002983996548232970314) (lf 5033385995)) (node (lf 11289920815357227327506) (lf 810731499300421656) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 2007257) (lf 119860189937728) (lf 2007257) (lf 2007257)) (node (lf 16577880243) (lf 1098986074036666436) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466515) (lf 3506553) (lf 1466515) (lf 1466515)) (node (lf 1116994424628740248) (lf 109961632120860) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224371956382669815962) (lf 860264503768612872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 1062977070374420584) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 15033720928) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 131953610063926) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 1062926485121916940) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 7969903243938975268876) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3211559) (lf 8117540271112959230008) (lf 1089541)) (node (lf 1035927981531652258) (lf 13422952464) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 9150404814656219037748) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 972878680957845560) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321394720907) (lf 3391835) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852204085) (lf 9150395792063801491480) (lf 7852204085) (lf 7852204085)) (node (lf 135804250415255) (lf 1117005970708299854) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028069) (lf 1062958376529264710) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1482909) (lf 878300893047848976) (lf 1482909) (lf 1482909)) (node (lf 9224227824150620029098) (lf 8855274910680699322396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 1004410478170505224) (lf 14832853149) (lf 14832853149)) (node (lf 16980599003) (lf 7969840191345168711688) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345243) (lf 1008913530592428078) (lf 14832345243) (lf 14832345243)) (node (lf 15369576645) (lf 14362935382) (lf 15369576645) (lf 15369576645)) (node (lf 15638241477) (lf 909818390569893926) (lf 15638241477) (lf 15638241477)) (node (lf 9445859000902036996286) (lf 9003074048749571244070) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 9002902924058358759484) (lf 4764803079)) (node (lf 1053944578863022218) (lf 1135017066924834832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893181585) (lf 8265069185507607035956) (lf 13893181585) (lf 13893181585)) (node (lf 16040943791) (lf 1004418178241675324) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3260771) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1117002668952191000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956297240) (lf 1135043458961997944) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16712130791) (lf 1062972121162809418) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 878301993096364056) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 9150512887853136592924) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 1062924286098661384) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419772) (lf 8117333081340843999244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778255) (lf 1080971125167358006) (lf 778255) (lf 778255)) (node (lf 8486466154191170060422) (lf 131956025983066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1004403883382341674) (lf 16040911015) (lf 16040911015)) (node (lf 17249018081) (lf 8707709972986590625834) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1188963496839159812) (lf 3260741) (lf 7748542345840383574084) (lf 1188963496839159812)) (node (lf 11745452199) (lf 8264843990133075312664) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 8265105215404137693238) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175177961) (lf 1004413780731969604) (lf 16175177961) (lf 16175177961))) (node (node (lf 88520417976457) (lf 3375473) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772813337) (lf 9150593950447406153752) (lf 31339772813337) (lf 31339772813337)) (node (lf 9150593986187843141784) (lf 9298167937122211463254) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 66528305946681) (lf 1004423677678944344) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416393353) (lf 107212853051420) (lf 12416393353) (lf 12416393353)) (node (lf 1135011022429913244) (lf 13825065004) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 942183) (lf 1004411577950584844) (lf 942183) (lf 942183)) (node (lf 139104664395965) (lf 8707691942095406694412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830105) (lf 136352865214584) (lf 2214830105) (lf 2214830105)) (node (lf 15638143177) (lf 1135006070465789996) (lf 15638143177) (lf 15638143177)) (node (lf 1117024664621465828) (lf 1062972119015325738) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178765) (lf 7969840214434912895026) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 8560136028093227171896) (lf 1106053)) (node (lf 160535408967684) (lf 1117015865977405536) (lf 160535408967684) (lf 160535408967684)) (node (lf 13624713357) (lf 1008919572671741996) (lf 13624713357) (lf 13624713357)) (node (lf 15772246187) (lf 1062954527366152242) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3277139) (lf 8560280160873489334360) (lf 11476770955)) (node (lf 133603213631667) (lf 1080947480969183256) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269854691524) (lf 138551887888448) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9224480056519836713138) (lf 909835982755938374) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 1080949679992438812) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 1004393985495842824) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 1099008066416705644) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 107214463729708) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 13423296570) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 860280998456541222) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 8707836057283482812428) (lf 2105567) (lf 2105567)))) (node (node (node (lf 106501) (lf 3244331) (lf 8707854095871248138296) (lf 106501)) (node (lf 1400875) (lf 131951059927056) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339946054) (lf 109963242897460) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980484325) (lf 1062950674377728056) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537279629) (lf 3293533) (lf 10537279629) (lf 10537279629)) (node (lf 12416622771) (lf 7896026202248525037592) (lf 12416622771) (lf 12416622771)) (node (lf 8191327264458147414166) (lf 1080981571735781462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 945866978798223434) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677910035) (lf 963877532305375248) (lf 1677910035) (lf 1677910035)) (node (lf 1548349) (lf 1008892084880932892) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 909801897895477256) (lf 15101304989) (lf 15101304989)) (node (lf 16846250203) (lf 7969939270536971042824) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832378013) (lf 927848737702264884) (lf 14832378013) (lf 14832378013)) (node (lf 56630687948871) (lf 16644636792) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008067021611204) (lf 1004421475300212774) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067553) (lf 7305739408983605051434) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 8117513251714218213436) (lf 10134560903)) (node (lf 7315234859) (lf 9150566924451595370512) (lf 7315234859) (lf 7315234859)) (node (lf 1646737) (lf 8265105214304626065460) (lf 1646737) (lf 1646737)) (node (lf 8855513644349823500462) (lf 1004423675799896124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3211625) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 8265069170114444247064) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509721) (lf 8265123242996786741326) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577880247) (lf 1004421478253002834) (lf 16577880247) (lf 16577880247))) (node (node (lf 48930482233353) (lf 109964250251288) (lf 48930482233353) (lf 48930482233353)) (node (lf 68723839311901) (lf 9150548916650155622428) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 1004393985764278284) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 6789203536828359393292) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319055) (lf 1008913531397734458) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 136354475212896) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1004410480452206634) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 9002956957358282653738) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187435657) (lf 3211591) (lf 8117540277710028996676) (lf 110511187435657)) (node (lf 16040452263) (lf 10200907800) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 109963645550650) (lf 14430134419) (lf 14430134419)) (node (lf 17248952553) (lf 1004418178778546244) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187981) (lf 3506545) (lf 1187981) (lf 1187981)) (node (lf 66524279136281) (lf 10469343260) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278171) (lf 9150593986731289870426) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445145505848) (lf 1062972122102333528) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969822190145161576584) (lf 927848736091652124) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516155) (lf 16107044908) (lf 516155) (lf 516155)) (node (lf 13060808272824844976194) (lf 945860934504169484) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 9445872513900345000124) (lf 7969840193544191967244) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214797329) (lf 1008919577168183374) (lf 2214797329) (lf 2214797329)) (node (lf 8560262138234951729288) (lf 109963645501484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621449416) (lf 860290894866645042) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375377) (lf 7748515314347014651954) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 7748515317645549535288) (lf 1138823)) (node (lf 1324114369164197927) (lf 1135043458626453624) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1941701) (lf 1008926169741606956) (lf 1941701) (lf 1941701)) (node (lf 68727060930605) (lf 1004406083345154104) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 3424599) (lf 9003074076237361938520) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 6862999526919656341528) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587159) (lf 1117010363385823296) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936103172250681444) (lf 972886377539240006) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1253523) (lf 3359103) (lf 1253523) (lf 1253523)) (node (lf 103916399648923) (lf 900818891990007836) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441861148) (lf 801715506838388744) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854496202495295672) (lf 7969624018563054534664) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51131384569869) (lf 123156241842220) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 138550948364346) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 860288695038050342) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 6789167522324991524902) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1122437) (lf 3522863) (lf 7748515319844572790844) (lf 1122437)) (node (lf 10994736881380184383498) (lf 7896017190651223769104) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16040714439) (lf 1135006070465888308) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 882810542942093372) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3408225) (lf 3154255887) (lf 3154255887)) (node (lf 16443154611) (lf 963853888912883736) (lf 16443154611) (lf 16443154611)) (node (lf 1777753) (lf 1080983770759037018) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513076) (lf 990902981514461258) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838921751) (lf 1116999919636250640) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 963880281889751068) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810589) (lf 972852292678778888) (lf 1810589) (lf 1810589)) (node (lf 2072701) (lf 9003074032256896827400) (lf 2072701) (lf 2072701))) (node (node (lf 14832607389) (lf 1080971125033140276) (lf 14832607389) (lf 14832607389)) (node (lf 12027736546106338197510) (lf 136353267253326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 1044957720237375526) (lf 7047274567) (lf 7047274567)) (node (lf 8658034753) (lf 8117396148228301717546) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 8560262131081817030716) (lf 13355835527)) (node (lf 7315365933) (lf 702645107706527768) (lf 7315365933) (lf 7315365933)) (node (lf 16175079625) (lf 9298140896832749518900) (lf 16175079625) (lf 16175079625)) (node (lf 1657386792662171752) (lf 1062952873400983612) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 18143082815497) (lf 3342697) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418967) (lf 8265105198911463276568) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711950553) (lf 9150593980134220103758) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 1044950569250971730) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560988168) (lf 981891931351760920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723570745373) (lf 8855446047466539712540) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695200) (lf 860285394758287372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067049149) (lf 6936804511016068513804) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269903) (lf 123156241842240) (lf 1269903) (lf 1269903)) (node (lf 128107668906183) (lf 138555109113976) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598311524) (lf 1004413778987139114) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3318163) (lf 9003074050948594499626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803497552822404) (lf 3162443) (lf 7969903275824812474438) (lf 900803497552822404)) (node (lf 1966254) (lf 13423018008) (lf 1966254) (lf 1966254)) (node (lf 1777875) (lf 8265069188806141919290) (lf 1777875) (lf 1777875)) (node (lf 1990771) (lf 990899676537126980) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 3228021) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 13423050780) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626072629275) (lf 122604673818632) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775456441) (lf 1044957723861254236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 1080971123422527516) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 12080119860) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1004421473555382284) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 9002857861673805905932) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 1135020368882270286) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 13422297132) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 1004410480989077554) (lf 7449960523) (lf 7449960523)) (node (lf 3391763) (lf 7969903264829696196658) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 9003001997752602951730) (lf 90117)) (node (lf 15100813465) (lf 1117010368419266646) (lf 15100813465) (lf 15100813465)) (node (lf 15772377291) (lf 117661166649388) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 1004421476105519154) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3342667) (lf 9002956974950468698186) (lf 2885787659)) (node (lf 32439284441139) (lf 131951596797976) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810649) (lf 9298167921729048674362) (lf 1810649) (lf 1810649)) (node (lf 16577896691) (lf 1062957277017636932) (lf 16577896691) (lf 16577896691))) (node (node (lf 10109185075051814371347) (lf 3408249) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 101717040857240) (lf 810733698323677212) (lf 101717040857240) (lf 101717040857240)) (node (lf 8191345281055680184474) (lf 122610042732607) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238713) (lf 1099000919389798492) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 1638595) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 13423263798) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 1044912086343999500) (lf 1892515) (lf 1892515)) (node (lf 1007679) (lf 7969885229540465754124) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1597579) (lf 3309861) (lf 7748542339243313807416) (lf 1597579)) (node (lf 127005875364007) (lf 9297843639466133225488) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906414733) (lf 1135039055815114796) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314358828) (lf 1004413779926663224) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887580933094851559428) (lf 3277145) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299827) (lf 8043591147639215128600) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 963883583377424462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028083) (lf 1044943978019749958) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 138001260109995) (lf 837755296893321244) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353243) (lf 1004406080123928584) (lf 16980353243) (lf 16980353243)) (node (lf 8255135803) (lf 8707628889501600137224) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478164998020239958028) (lf 878300895061114926) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459221259480481796) (lf 16643981376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 827461) (lf 1004410480183771174) (lf 827461) (lf 827461)) (node (lf 1958111) (lf 8707709970787567370278) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 7453376421863937851452) (lf 1006706695)) (node (lf 837765199679471754) (lf 963880281084444688) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1974479) (lf 1080973873812209716) (lf 1974479) (lf 1974479)) (node (lf 16175194319) (lf 1004411581171810364) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3539297) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675520925874) (lf 981894680130830360) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549304248956297302) (lf 1135030264822464608) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8121147447) (lf 1044957722653294666) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 89620398571544) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 1135017067730141212) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 1044909887320743944) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 7231889365801174908940) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 963877534855512118) (lf 778273) (lf 778273)) (node (lf 8486466157489772093634) (lf 136353804124246) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 860285396771553322) (lf 15638257863) (lf 15638257863)) (node (lf 17249050865) (lf 7969840210036866383914) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3178821) (lf 7453376426261984362564) (lf 1122313)) (node (lf 25841409253391) (lf 7600761203478323494936) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 1117002670965456950) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194349) (lf 1004411581708681284) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 3309933) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 9150566928849641881624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622395033) (lf 9298140915524447191126) (lf 123709622395033) (lf 123709622395033)) (node (lf 70926621122665) (lf 1098993765584617535) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805780617) (lf 1134990677303123992) (lf 10805780617) (lf 10805780617)) (node (lf 138551150198964) (lf 12482723884) (lf 138551150198964) (lf 138551150198964)) (node (lf 876645) (lf 882782499154460684) (lf 876645) (lf 876645)) (node (lf 141304224522429) (lf 7969822179145682452492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826967) (lf 119860190797914) (lf 1826967) (lf 1826967)) (node (lf 13490495625) (lf 963869282075574316) (lf 13490495625) (lf 13490495625)) (node (lf 136904835899593) (lf 1044940128319766570) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227913) (lf 7969822200036403380274) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 7748479288848530505784) (lf 155655)) (node (lf 1466531) (lf 1117012567442522202) (lf 1466531) (lf 1466531)) (node (lf 1810635) (lf 136352864600108) (lf 1810635) (lf 1810635)) (node (lf 16040943787) (lf 1044940128856637490) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3162451) (lf 8117540285406610391122) (lf 5033517067)) (node (lf 102816619602099) (lf 109961363685400) (lf 102816619602099) (lf 102816619602099)) (node (lf 1810629) (lf 123158724870208) (lf 1810629) (lf 1810629)) (node (lf 16846315731) (lf 1098986069003329604) (lf 16846315731) (lf 16846315731))) (node (node (lf 1728659) (lf 3539321) (lf 1728659) (lf 1728659)) (node (lf 136351858475160) (lf 963856087935975452) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810525) (lf 630578720997998600) (lf 1810525) (lf 1810525)) (node (lf 141303956054201) (lf 1099005865245966440) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111115) (lf 15033983072) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 136351656640566) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1062972117002059788) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 9002956940865608237068) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3309863) (lf 8560262128882793775160) (lf 872488965)) (node (lf 1035923583015338118) (lf 117657408552976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 837768491032854580) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 1004421476508172344) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940491) (lf 3178845) (lf 9731940491) (lf 9731940491)) (node (lf 7852236853) (lf 9297969744653746339864) (lf 7852236853) (lf 7852236853)) (node (lf 135804116164807) (lf 1135020369217814606) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980582645) (lf 1062958370959122502) (lf 16980582645) (lf 16980582645))) (node (node (lf 1482885) (lf 878301992559493136) (lf 1482885) (lf 1482885)) (node (lf 9224227824150620029082) (lf 9297996768450533867548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 891787499385962504) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 8707709954294892953608) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 1116999921649516590) (lf 103914386186381) (lf 103914386186381)) (node (lf 1876165) (lf 14631370842) (lf 1876165) (lf 1876165)) (node (lf 16443613413) (lf 1004413778718703654) (lf 16443613413) (lf 16443613413)) (node (lf 2105473) (lf 6789203553321033809962) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 7748542341442337062972) (lf 4764852231)) (node (lf 8633913991695749628042) (lf 8265069165716397735952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079631) (lf 9150512901047276126260) (lf 16175079631) (lf 16175079631)) (node (lf 16040911055) (lf 972880879981101116) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3309923) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 1135017067461705752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 8043744299713359953998) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 1098989372571549770) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 878304192119652376) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311925) (lf 8043744272225569259548) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 1062972116733624328) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658288700) (lf 8560054939110678544396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 1116999922186387510) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 1004406082405629994) (lf 16577781959) (lf 16577781959)) (node (lf 17248952545) (lf 8707746001783609655338) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 84122371432583) (lf 3293509) (lf 7969903274725300846660) (lf 84122371432583)) (node (lf 11745452175) (lf 8855139800492854706200) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 9150548930943806783542) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175177961) (lf 945863679390810175) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 3408241) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 9298167903037351002136) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 9298239994716249522262) (lf 1794139) (lf 1794139)) (node (lf 70926621024345) (lf 1044953867785855064) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14563877001) (lf 878300893853155356) (lf 14563877001) (lf 14563877001)) (node (lf 138551150149788) (lf 14362001452) (lf 138551150149788) (lf 138551150149788)) (node (lf 843843) (lf 909832137485139980) (lf 843843) (lf 843843)) (node (lf 139104127525053) (lf 9002839847275296391180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830097) (lf 138551888470140) (lf 2214830097) (lf 2214830097)) (node (lf 14564270217) (lf 1008906378532012076) (lf 14564270217) (lf 14564270217)) (node (lf 1080992019110461640) (lf 1099000916034355242) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244301) (lf 8117414167024857743410) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 8707709980683172020280) (lf 1138821)) (node (lf 1315106070263595012) (lf 1135030264486920288) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 14832722061) (lf 1008923970718318636) (lf 14832722061) (lf 14832722061)) (node (lf 9224444023324234301610) (lf 1062972119552196658) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3293523) (lf 8707854113463434182744) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 1116976278525018136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 981897974504865856) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1004413780866187334) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 1134992876326191132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 860280996443275272) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812229816) (lf 6272523563778688778248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537051025421) (lf 107214597963820) (lf 33537051025421) (lf 33537051025421)) (node (lf 1614019) (lf 119859250413626) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1004396186532397094) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 9002983962463372509196) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 8707908139066776682552) (lf 4630618117)) (node (lf 32438747504683) (lf 136349106503696) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339945998) (lf 963869282075672628) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135039063399416036) (lf 1062972119954849848) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537246853) (lf 3342685) (lf 10537246853) (lf 10537246853)) (node (lf 134702591025331) (lf 9150404799263056248856) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 1117010368754810966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 1004418179181199434) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691192343) (lf 981891930814890000) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026805) (lf 1080949679992602652) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101304989) (lf 1004413776705437704) (lf 15101304989) (lf 15101304989)) (node (lf 16846250171) (lf 8117540244724680163336) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638221) (lf 963877534721294388) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834057990151) (lf 16913072252) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 990896932522786854) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 7453313361573549899818) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 8707809062073997606972) (lf 11208302727)) (node (lf 59927477723179) (lf 8855446040869469945872) (lf 59927477723179) (lf 59927477723179)) (node (lf 1974497) (lf 8855401024664405458996) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 1044940129527726140) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3228009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 9150512885654113337368) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 8855419053356566134862) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781975) (lf 990907373118521426) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 927848735823216664) (lf 48932092846089) (lf 48932092846089)) (node (lf 33538661785629) (lf 9298122869240100470812) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313305) (lf 860280996711710732) (lf 70925010313305) (lf 70925010313305)) (node (lf 139105067245757) (lf 6936777489418304241676) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564833) (lf 1116999922454822970) (lf 1564833) (lf 1564833)) (node (lf 14564270279) (lf 138553498501216) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 891817740988891178) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 8707836073776157229098) (lf 3227907) (lf 3227907)))) (node (node (node (lf 684626317392527492) (lf 3227975) (lf 8707836088069808390212) (lf 684626317392527492)) (node (lf 131403384971407) (lf 98966247473176) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 1008908577555349562) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952553) (lf 972885278027612228) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715081) (lf 3539313) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542169) (lf 98966515908636) (lf 35737953542169) (lf 35737953542169)) (node (lf 67626206978123) (lf 9298167939321234718810) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554793) (lf 1099000919121363032) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 963877533110681628) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 16643981356) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 945832893937762316) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 8117414146134136815628) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362346521) (lf 1008919579315667022) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 1008908577555300396) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1004406082942500914) (lf 1925227) (lf 1925227)) (node (lf 3457297) (lf 8707746006181656166450) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 7969876246530466807864) (lf 1204359)) (node (lf 1324114368627269638) (lf 83572547584016) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1613965) (lf 1117012562409111596) (lf 1613965) (lf 1613965)) (node (lf 13429788193594314408036) (lf 1004410481391730744) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3490135) (lf 9003074085033454960744) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 810731500105793560) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254343) (lf 1135024762163740736) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172250681396) (lf 1004421477447696454) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1286291) (lf 3383707) (lf 1286291) (lf 1286291)) (node (lf 138001394393267) (lf 7896017197248293535772) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567320846287716380) (lf 1004400582565707784) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056315) (lf 8707493781512778776584) (lf 2056315) (lf 2056315))) (node (node (lf 10478020867438799962124) (lf 123158389325868) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 1638464) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1004403883113906214) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 6936804525309719674918) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 7969876248729490063420) (lf 13221568645)) (node (lf 10994736881380318601226) (lf 900819990696345616) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 131405532717255) (lf 927851486481334324) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 882808887433527356) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301739535) (lf 3440993) (lf 5301739535) (lf 5301739535)) (node (lf 12685090997) (lf 1008889885857677336) (lf 12685090997) (lf 12685090997)) (node (lf 66526963769431) (lf 1117012567778066522) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 990902975072010314) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 1135014318145765392) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504365) (lf 981894680399265820) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353181) (lf 1004421473286946824) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084829) (lf 6789149493632830849036) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730829) (lf 1135014320561684532) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504384708614) (lf 138552290541646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 1062954526560845862) (lf 7047274535) (lf 7047274535)) (node (lf 8657969249) (lf 8560118005998136262698) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 8707836083671761879100) (lf 11208417415)) (node (lf 7315234829) (lf 6641530511643681980440) (lf 7315234829) (lf 7315234829)) (node (lf 16174882961) (lf 109963377115190) (lf 16174882961) (lf 16174882961)) (node (lf 1657395039200723052) (lf 1062972120223285308) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 3506539) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 8855401009271242670104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 9298167932724164952142) (lf 15101272217) (lf 15101272217)) (node (lf 66528440393833) (lf 1044957723190165586) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330573028833030774792) (lf 1008895936929988632) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 139100906021045) (lf 9150593952646429409308) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450662432) (lf 1004400582834143244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224719085) (lf 7231952416195958210572) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564827) (lf 136352529055808) (lf 1564827) (lf 1564827)) (node (lf 119310502125705) (lf 109962840096812) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098148) (lf 1004418177033715754) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326211) (lf 6936804531906789441586) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900803498022609030) (lf 3195211) (lf 9002920943954426413126) (lf 900803498022609030)) (node (lf 16107552912) (lf 113259898847256) (lf 16107552912) (lf 16107552912)) (node (lf 16443482323) (lf 8265105217603160948794) (lf 16443482323) (lf 16443482323)) (node (lf 7852679251) (lf 1004423676336767044) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570224147) (lf 3277173) (lf 5570224147) (lf 5570224147)) (node (lf 101717107974297) (lf 117658213859356) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608357357961242) (lf 122608700391487) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775325369) (lf 1062970471157170268) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 1116999920441557020) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 13423247412) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 990896930777956364) (lf 1876131) (lf 1876131)) (node (lf 1056879) (lf 7305793435686459179020) (lf 1056879) (lf 1056879))) (node (node (lf 6510092321) (lf 981902372551442499) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 117653516058668) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255266891) (lf 1004411580500721714) (lf 8255266891) (lf 8255266891)) (node (lf 3375385) (lf 7969939293626715226162) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 9003074055346641010738) (lf 155653)) (node (lf 1008894837687255184) (lf 1135024766928781398) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14698504331) (lf 119860189937708) (lf 14698504331) (lf 14698504331)) (node (lf 15906726091) (lf 990896933328093234) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3359055) (lf 8117540281008563880010) (lf 5033271307)) (node (lf 30240126951443) (lf 136349643374616) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443449541) (lf 113263120072768) (lf 16443449541) (lf 16443449541)) (node (lf 16443662515) (lf 1062957271447494724) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237139) (lf 3424633) (lf 1237139) (lf 1237139)) (node (lf 136351858475188) (lf 837755296490553372) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675162) (lf 127558314950719) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 1062977068226936936) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550627475) (lf 14362632278) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 113261912113206) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 1044957718492545036) (lf 1990891) (lf 1990891)) (node (lf 909407) (lf 8707754992490189996044) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3326245) (lf 7969903268128231079992) (lf 1597587)) (node (lf 127005338427527) (lf 85771570872336) (lf 127005338427527) (lf 127005338427527)) (node (lf 15906611341) (lf 1135017068938100782) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091627) (lf 1004418177973239864) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652990688889487364) (lf 3293529) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852171315) (lf 8264952076524132401176) (lf 7852171315) (lf 7852171315)) (node (lf 103367511432038939215052822) (lf 981897981886939214) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114419) (lf 1044943972181205062) (lf 16712114419) (lf 16712114419))) (node (node (lf 1482905) (lf 878285499884830736) (lf 1482905) (lf 1482905)) (node (lf 138001260044443) (lf 900822190524940316) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853149) (lf 882810539452432392) (lf 14832853149) (lf 14832853149)) (node (lf 16980599027) (lf 6936804508817045258248) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361549) (lf 109964250431534) (lf 10537361549) (lf 10537361549)) (node (lf 1459221259480481796) (lf 16912449600) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906709733) (lf 1004411579695415334) (lf 15906709733) (lf 15906709733)) (node (lf 1958079) (lf 7969903258232626429990) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 7969885255928744820796) (lf 1543577607)) (node (lf 1053944579064422562) (lf 1008916277358231568) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695889) (lf 1117002670831239220) (lf 1695889) (lf 1695889)) (node (lf 16175194287) (lf 1004413780195098684) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3162467) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 1008916277895102488) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977304) (lf 1117024662405972080) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 7986667575) (lf 1062960575552520266) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 107212584615960) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 7896134290838605381660) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 1044957718224109576) (lf 778327) (lf 778327)) (node (lf 68727329235005) (lf 7305676342096147333132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 981891933365026870) (lf 221207) (lf 221207)) (node (lf 7896134315035445444742) (lf 138552827412566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 1004400584847409194) (lf 15638257831) (lf 15638257831)) (node (lf 17249050849) (lf 8117414162626811232298) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1188959098322862084) (lf 3195205) (lf 7748524331441874059332) (lf 1188959098322862084)) (node (lf 11142328850567594852366) (lf 7895909108658213191704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757748243) (lf 8043708257722201391158) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194345) (lf 909834889686761540) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956873) (lf 3342701) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 9298140881439586730008) (lf 1515577) (lf 1515577)) (node (lf 136904298930329) (lf 8855446079352376918102) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528306077785) (lf 1099000918718709842) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416458905) (lf 1135014318682636312) (lf 12416458905) (lf 12416458905)) (node (lf 1135011022429913244) (lf 524332) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 942181) (lf 1004410478438940684) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 8117396131735627300876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826959) (lf 123158725681248) (lf 1826959) (lf 1826959)) (node (lf 119310502109321) (lf 1008905279020367916) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 1044957720505810986) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293449) (lf 9002839868166017318962) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 7969840217733447778360) (lf 155659)) (node (lf 160535408967724) (lf 1135026965952036954) (lf 160535408967724) (lf 160535408967724)) (node (lf 1941707) (lf 138551887888428) (lf 1941707) (lf 1941707)) (node (lf 16846250187) (lf 1044932977064927282) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3195219) (lf 8560262143176444936274) (lf 9597722763)) (node (lf 133602945179827) (lf 981868287690637336) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007261) (lf 131954818023488) (lf 2007261) (lf 2007261)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 136351858458776) (lf 981870486713892892) (lf 136351858458776) (lf 136351858458776)) (node (lf 68725987057755) (lf 1004379691844468744) (lf 68725987057755) (lf 68725987057755)) (node (lf 136904835801273) (lf 1099005867393450088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698373275) (lf 16643981379) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 138550679928886) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1098955282677751820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 8117540246923703418892) (lf 2105591) (lf 2105591)))) (node (node (node (lf 73733) (lf 3326247) (lf 8707836081472738623544) (lf 73733)) (node (lf 1035927981061849222) (lf 119856431841296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 900822192135553076) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 1004423675531460664) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246859) (lf 3244381) (lf 10537246859) (lf 10537246859)) (node (lf 11363716799950966136882) (lf 819738699360550936) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118211661586583) (lf 981902379933450326) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 1062972120894373958) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810733705035399300) (lf 109964250185744) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9224227824150619963546) (lf 109961632284700) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843421) (lf 1004411577682149384) (lf 1843421) (lf 1843421)) (node (lf 16846315739) (lf 7969903241739952013320) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805813389) (lf 107214463828020) (lf 10805813389) (lf 10805813389)) (node (lf 1613957) (lf 15034024032) (lf 1613957) (lf 1613957)) (node (lf 15906676933) (lf 1004418176765280294) (lf 15906676933) (lf 15906676933)) (node (lf 8658067577) (lf 6936804527508742930474) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 7969903270327254335548) (lf 4765048839)) (node (lf 4094009387) (lf 8265105194513416765456) (lf 4094009387) (lf 4094009387)) (node (lf 1843401) (lf 9298086853637220974644) (lf 1843401) (lf 1843401)) (node (lf 16040911023) (lf 1004421476776607804) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3342691) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 7896134288639582126104) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 8265105228598277226574) (lf 16711885015) (lf 16711885015)) (node (lf 16712130743) (lf 1098989367538212938) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 89620398735384) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738221912093) (lf 8265105201110486532124) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 1099000913752653832) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672121417788) (lf 8707628891700623392780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 1135014320695902262) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 138553095848026) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 882810541734133802) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 8707755008982864412714) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110510650499207) (lf 3342661) (lf 7969939303522319876164) (lf 110510650499207)) (node (lf 16040452267) (lf 9150287705672744402968) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 9150566945342316298294) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17248952557) (lf 945863686705791044) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940489) (lf 3457393) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558553) (lf 9298239960631389061144) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 9298276023513268551766) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 1044957723592818776) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139161) (lf 878301993364799516) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 14630469676) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 909804096918732812) (lf 942187) (lf 942187)) (node (lf 9445872513900345131228) (lf 7305757406889440149516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346525) (lf 963883583041880142) (lf 4362346525) (lf 4362346525)) (node (lf 15638012041) (lf 1080963973643681836) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425608) (lf 860288695843356722) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293453) (lf 9002857882564526833714) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 9002857885863061717048) (lf 1204357)) (node (lf 1368103) (lf 1117024662070427760) (lf 1368103) (lf 1368103)) (node (lf 15906463885) (lf 1080981565829988396) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 1098983324385181746) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3342675) (lf 9003002018643323879512) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 1134990677302935576) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 981902372551442496) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867061) (lf 945864779774967878) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 3506557) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 6862999529118679597084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846489067610) (lf 1004396184519131144) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9187586568371679461560) (lf 6789032397843495747592) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129237069837) (lf 117660831105068) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630403) (lf 131953878499386) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 860285396503117862) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 8707908114877520871436) (lf 2056439) (lf 2056439)))) (node (node (node (lf 565253) (lf 3506477) (lf 9003074058645175894072) (lf 565253)) (node (lf 58827026571307) (lf 138548129792016) (lf 58827026571307) (lf 58827026571307)) (node (lf 12322920488879339913230) (lf 1008905279020466228) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 1098983324787834936) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3318163) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685058227) (lf 7896044216647034552344) (lf 12685058227) (lf 12685058227)) (node (lf 9076798002144061472918) (lf 1135024767264325718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549813) (lf 972888576562495562) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 1134992876326354972) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 945830694914506760) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 8707836055084459556872) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861581) (lf 981891933230809140) (lf 12684861581) (lf 12684861581)) (node (lf 12027736550504854511682) (lf 117661569302606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449944167) (lf 1004423674323501094) (lf 7449944167) (lf 7449944167)) (node (lf 8658034801) (lf 7748461266753439596586) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 9002956967253887303740) (lf 13355786375)) (node (lf 59926403964941) (lf 9150593946049359642640) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843345) (lf 9298122882434240004148) (lf 1843345) (lf 1843345)) (node (lf 13577380161132323242088) (lf 1044957721713770556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 9298086838244058185752) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043033) (lf 9150566958536455831630) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781943) (lf 1004423677276291154) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598984) (lf 963859940656201752) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570810925) (lf 8265123215508996046876) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 765688908842614796) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105067180253) (lf 7231925394598193938444) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826977) (lf 1135014320964337722) (lf 1826977) (lf 1826977)) (node (lf 15638012103) (lf 136355548954736) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860044900) (lf 1004411579963850794) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 9002983978956046925866) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7379382255801213173892) (lf 3260743) (lf 9002983993249698086980) (lf 7379382255801213173892)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 1135009369000771642) (lf 14564352197) (lf 14564352197)) (node (lf 1974505) (lf 1004421477313478724) (lf 1974505) (lf 1974505))) (node (node (lf 1187977) (lf 3178869) (lf 1187977) (lf 1187977)) (node (lf 66524816023605) (lf 102265050841116) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398212635) (lf 9298276025712291807322) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775554745) (lf 1044956072647655516) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946378259) (lf 981891931620196380) (lf 1946378259) (lf 1946378259)) (node (lf 516143) (lf 16912449580) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1004418175020449804) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 8560136003903971360780) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509830169) (lf 1080977173353726030) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 1080966172666970156) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795)) (node (lf 3490065) (lf 9002893911361545863218) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 8117450199120411656248) (lf 1335431)) (node (lf 1324114369164140550) (lf 900803498021683216) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1941725) (lf 1135026961187029036) (lf 1941725) (lf 1941725)) (node (lf 13429734148749317144620) (lf 891813887665029176) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 900818891721572376) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1080987063388209216) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724918087124272316468) (lf 990900782491205702) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1482899) (lf 3441023) (lf 1482899) (lf 1482899)) (node (lf 103916399583387) (lf 8043591149838238384156) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567320846489067548) (lf 828737104602660872) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8389615707) (lf 8707610875103090622472) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164982626875817996) (lf 136350381572140) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 178127595151426) (lf 13825065024) (lf 178127595151426) (lf 178127595151426)) (node (lf 893029) (lf 860290894061338662) (lf 893029) (lf 893029)) (node (lf 2023663) (lf 7969822193439333613606) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1155205) (lf 3227955) (lf 8117450201319434911804) (lf 1155205)) (node (lf 102816082649227) (lf 109960826978320) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 963880283500363828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 1004410481660166204) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3473761) (lf 5301723147) (lf 5301723147)) (node (lf 134702859493557) (lf 1116976278525181976) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348761) (lf 1135026966287581274) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147507) (lf 1004423676739420234) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 878287699444989976) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 1008916278163537948) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353181) (lf 990896930509520904) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084797) (lf 7969741114352389636108) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8117414157133615939724) (lf 878304194132918326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 119861129461846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1062972118746890278) (lf 6912794663) (lf 6912794663)) (node (lf 8657969217) (lf 8707691958588081111082) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 9002983988851651575868) (lf 13355901063)) (node (lf 59927477723149) (lf 6862891440528599253016) (lf 59927477723149) (lf 59927477723149)) (node (lf 1080987069697294480) (lf 1116992771199598646) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1657395039200723048) (lf 1099000917242314812) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784716) (lf 3178861) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 9150548914451132366872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 8265123247394833252438) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393817) (lf 1062964973599031378) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10268893321) (lf 1008913529116033048) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021021) (lf 9298167905236374257692) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101272225) (lf 1004403881369075724) (lf 15101272225) (lf 15101272225)) (node (lf 141304224719037) (lf 7305739392490930634764) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826971) (lf 113263121031246) (lf 1826971) (lf 1826971)) (node (lf 128106595147913) (lf 837768490630152236) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 1004421475568648234) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 7231952437086679138354) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900803498022609028) (lf 3244363) (lf 7969939304621831503942) (lf 900803498022609028)) (node (lf 16107552912) (lf 117657945423896) (lf 16107552912) (lf 16107552912)) (node (lf 1810643) (lf 9150548933142830039098) (lf 1810643) (lf 1810643)) (node (lf 7852679219) (lf 1044942878508122180) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422773267) (lf 3309941) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297269) (lf 123155772080156) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608357357895706) (lf 107764958093380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 1062970465587028060) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 10537361555) (lf 10537361555)) (node (lf 70922862567481) (lf 123157382692916) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925351) (lf 990868890211549196) (lf 1925351) (lf 1925351)) (node (lf 1056863) (lf 7748515293456293724172) (lf 1056863) (lf 1056863))) (node (node (lf 10805813393) (lf 981902379597906006) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 123151745286188) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 909832140035276850) (lf 7181262891) (lf 7181262891)) (node (lf 3408153) (lf 9002956961756329164850) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 7231970454783723536440) (lf 548869)) (node (lf 1368227) (lf 1008926176385433690) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 123158724870188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 990889780932476978) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3490127) (lf 8560262138778398425162) (lf 2885804043)) (node (lf 11289920815357093109778) (lf 138548666662936) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1777861) (lf 117661166649408) (lf 1777861) (lf 1777861)) (node (lf 16577880275) (lf 1062972120760156228) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269907) (lf 3449251) (lf 1269907) (lf 1269907)) (node (lf 1116994424628740248) (lf 85766202294300) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224371956933029609626) (lf 134155384815679) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185305) (lf 1062977062656868447) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698111123) (lf 14362894422) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 123157516910646) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 1062954524816015372) (lf 1925315) (lf 1925315)) (node (lf 909375) (lf 9002902897670079692812) (lf 909375) (lf 909375)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7969939296925250109496) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 9664200720) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970471896088716) (lf 819754092523339828) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177963) (lf 972882535221231672) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4094107701) (lf 8855247886883911794712) (lf 4094107701) (lf 4094107701)) (node (lf 119311441649815) (lf 1008919579651211342) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549875) (lf 1044957722384859206) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286277) (lf 878287698908119056) (lf 1286277) (lf 1286277)) (node (lf 7010609527555859234970) (lf 8264979100320919928860) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 882780300131205128) (lf 16980353243) (lf 16980353243)) (node (lf 16980599019) (lf 7969822176946659196936) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684861595) (lf 927848737299611694) (lf 12684861595) (lf 12684861595)) (node (lf 1646789) (lf 13826064462) (lf 1646789) (lf 1646789)) (node (lf 16443580645) (lf 909832139229970470) (lf 16443580645) (lf 16443580645)) (node (lf 1827007) (lf 8707836071577133973542) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 8117459208518689669180) (lf 2617319431)) (node (lf 1053937981793255562) (lf 1117002668415320080) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174932169) (lf 1135017069340753972) (lf 16174932169) (lf 16174932169)) (node (lf 16040943823) (lf 945859282216828988) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3195235) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 1080973871933161496) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486510616) (lf 1135039060915486832) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16712130803) (lf 1062960569982378058) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 878300893584719896) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977645) (lf 8265069172313467502620) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 1062954524547579912) (lf 778319) (lf 778319)) (node (lf 68726792364093) (lf 7969759128750899150860) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 1008913531129298998) (lf 221199) (lf 221199)) (node (lf 8486430125394151096454) (lf 123159932829786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 828755794152849450) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 8560136020396645777450) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1188963496369373188) (lf 3227973) (lf 9002902928456405270596) (lf 1188963496369373188)) (node (lf 11142328850567594819598) (lf 8043483061248158040088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 8265069186607118663734) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1974511) (lf 909834883244310596) (lf 1974511) (lf 1974511))) (node (node (lf 1187983) (lf 3285391) (lf 1187983) (lf 1187983)) (node (lf 35737953558581) (lf 8855446045267516456984) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903761928345) (lf 9150593984532266614870) (lf 136903761928345) (lf 136903761928345)) (node (lf 66528306077753) (lf 990910671653404760) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14563942553) (lf 13087506460) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198940) (lf 1638444) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 891817738975625228) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 8560117989505461846028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627507527822) (lf 131954818703472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595131529) (lf 1080962874132037676) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 1062954526829281322) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326217) (lf 7231970451485188653106) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 9518817189505810874372) (lf 3359007) (lf 8117414170323392626744) (lf 9518817189505810874372)) (node (lf 160535408902148) (lf 1080987068958376032) (lf 160535408902148) (lf 160535408902148)) (node (lf 1663117) (lf 963883575726948396) (lf 1663117) (lf 1663117)) (node (lf 16846250155) (lf 1044957721042681906) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3227987) (lf 9002984000946279481426) (lf 10403029131)) (node (lf 102816619585683) (lf 1008889885857513496) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007237) (lf 136352864600128) (lf 2007237) (lf 2007237)) (node (lf 16309182643) (lf 909835989198389318) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1008892084880769052) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 860278797419986952) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360920) (lf 1099008059235991647) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043618171440365453450) (lf 16913031292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 12482773050) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1099000914021089292) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 8560262104693537964044) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 9002983986652628320312) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 123154966773776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556239) (lf 9297996781644673400884) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980517101) (lf 1044957721445335096) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321394720901) (lf 3277149) (lf 86321394720901) (lf 86321394720901)) (node (lf 103916265447603) (lf 900819991233216536) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 1008923977697722454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114405) (lf 1099000917913403462) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 927848735286345744) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 963856087936139292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 909832137216704520) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 8707773004689676255240) (lf 16846315707) (lf 16846315707))) (node (node (lf 12684894365) (lf 109964250480692) (lf 12684894365) (lf 12684894365)) (node (lf 1630279) (lf 16107765872) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 972868785353195558) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 7231952432688632627242) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 7969939299124273365052) (lf 9597689991)) (node (lf 3020251149) (lf 9150548910053085855760) (lf 3020251149) (lf 3020251149)) (node (lf 1974473) (lf 8043744285419708792884) (lf 1974473) (lf 1974473)) (node (lf 16040714415) (lf 990895278490615868) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3178857) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 8043708241229526974488) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 9150548944137946316878) (lf 14564384921) (lf 14564384921)) (node (lf 16577880279) (lf 1099000918181838922) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 107212584779800) (lf 1253401) (lf 1253401)) (node (lf 68723839311917) (lf 8855401011470265925660) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 860278797688422412) (lf 1827023) (lf 1827023)) (node (lf 114852675792886373586534460) (lf 9002776796880513089548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 963877535123947578) (lf 1319063) (lf 1319063)) (node (lf 128106595147973) (lf 131956428636256) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 882798991828877354) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 9002902914162754109482) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370119) (lf 3162439) (lf 9002956971651933814852) (lf 110511187370119)) (node (lf 11745419407) (lf 9297861658262689251352) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 9150593966940080570422) (lf 14698602707) (lf 14698602707)) (node (lf 1974509) (lf 945863680263340100) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023607) (lf 9298275989428408090648) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978131) (lf 8855446081551400173658) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955258445950812216) (lf 1062968266563772504) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119309428007049) (lf 109964250284060) (lf 119309428007049) (lf 119309428007049)) (node (lf 532543) (lf 15033172012) (lf 532543) (lf 532543)) (node (lf 942147) (lf 1004413776973873164) (lf 942147) (lf 942147)) (node (lf 9445872513900345131196) (lf 7748479264659274694668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830173) (lf 981897981551394894) (lf 6509830173) (lf 6509830173)) (node (lf 128107668906121) (lf 102258876825644) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621465800) (lf 1004403883919212594) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326221) (lf 7305793456577180106802) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 7305793459875714990136) (lf 1597573)) (node (lf 1324087980348203014) (lf 1135039060579942512) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1810629) (lf 1135024762163740716) (lf 1810629) (lf 1810629)) (node (lf 68726792478765) (lf 1099000916571226162) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476885643) (lf 3359063) (lf 8707908156658962727000) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 6715425574329711493144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254355) (lf 1008923970718318656) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329300533) (lf 1004418178912763974) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537345171) (lf 3539325) (lf 10537345171) (lf 10537345171)) (node (lf 103916399648939) (lf 810733699129049116) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567305453124927516) (lf 860285394489851912) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445854497302006923448) (lf 6936606350433440595976) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129505521677) (lf 119859854393388) (lf 51129505521677) (lf 51129505521677)) (node (lf 1663171) (lf 136351925076026) (lf 1663171) (lf 1663171)) (node (lf 860261) (lf 1004400584578973734) (lf 860261) (lf 860261)) (node (lf 2056431) (lf 9003074034455920082956) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 7305793462074738245692) (lf 9463472261)) (node (lf 10994736874783114616842) (lf 109960826814480) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13893198023) (lf 1116991671687970868) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 1099000916973879352) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 109961363849240) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798001593970114710) (lf 1008926176720978010) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 1004421477716131914) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838659603) (lf 1080971122617221136) (lf 5838659603) (lf 5838659603)) (node (lf 35738222026781) (lf 927851484870721564) (lf 35738222026781) (lf 35738222026781)) (node (lf 2072797) (lf 1004418174752014344) (lf 2072797) (lf 2072797)) (node (lf 9298289549712696230074) (lf 8707908112678497615880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832345229) (lf 1008913530995081268) (lf 14832345229) (lf 14832345229)) (node (lf 12027664488512300269574) (lf 123159127523406) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986815079) (lf 1044940128051331110) (lf 7986815079) (lf 7986815079)) (node (lf 8658034785) (lf 7969822195638356869162) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 8117540273311982485564) (lf 11208351879)) (node (lf 4094009357) (lf 85772107743256) (lf 4094009357) (lf 4094009357)) (node (lf 1974417) (lf 8265123228703135580212) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323242088) (lf 1062954528037240892) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 8043744270026546003992) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272265) (lf 8855446074954330406990) (lf 15101272265) (lf 15101272265)) (node (lf 16577650871) (lf 1044950575089516626) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573028833030774806) (lf 963877532842246168) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 68723570810909) (lf 9150566931048665137180) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929471084095537184) (lf 1004396184787566604) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067180221) (lf 9002812825677532119052) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269911) (lf 13423108160) (lf 1269911) (lf 1269911)) (node (lf 13490512009) (lf 138554572243056) (lf 13490512009) (lf 13490512009)) (node (lf 1621357445551800420) (lf 909832139498405930) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293443) (lf 8707908131370195288106) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900799099506311300) (lf 3342663) (lf 9003074065242245660740) (lf 900799099506311300)) (node (lf 1425552) (lf 10201071640) (lf 1425552) (lf 1425552)) (node (lf 16443449555) (lf 981894682412531770) (lf 16443449555) (lf 16443449555)) (node (lf 2105585) (lf 990899682979577924) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 3195253) (lf 1319057) (lf 1319057)) (node (lf 66524279119897) (lf 10469507100) (lf 66524279119897) (lf 66524279119897)) (node (lf 50033349713947) (lf 9298240000213807661152) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456473) (lf 1044956066809110620) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 100067638165556) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 972854491702034444) (lf 1990885) (lf 1990885)) (node (lf 9445872510601273245884) (lf 8707709956493916209164) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346513) (lf 1117005970372755534) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 1135009369000722476) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 882803389875388466) (lf 7315742763) (lf 7315742763)) (node (lf 3522833) (lf 9002902918560800620594) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 7453376419664914595896) (lf 1597575)) (node (lf 10847144912193109417990) (lf 8043465042451602014224) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1810573) (lf 1080987063388209196) (lf 1810573) (lf 1810573)) (node (lf 13429788193594314407980) (lf 1004411580903374904) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1155085) (lf 3178841) (lf 1155085) (lf 1155085)) (node (lf 3825639475) (lf 7600869289869380583448) (lf 3825639475) (lf 3825639475)) (node (lf 65426781003847) (lf 1135030259721961536) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798452) (lf 990900776048754758) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1286297) (lf 3473791) (lf 1286297) (lf 1286297)) (node (lf 138001394393259) (lf 8264952078723155656732) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305051) (lf 1004403881100640264) (lf 15101305051) (lf 15101305051)) (node (lf 8389615675) (lf 6789167505832317108232) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020239958042) (lf 136352529055788) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 178125514752004) (lf 15033172032) (lf 178125514752004) (lf 178125514752004)) (node (lf 7852564549) (lf 1004406082137194534) (lf 7852564549) (lf 7852564549)) (node (lf 2023647) (lf 7969840207837843128358) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1613957) (lf 3277107) (lf 8707746011679214305340) (lf 1613957)) (node (lf 129205167055019) (lf 963849490866372624) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695945) (lf 981894682009878580) (lf 1695945) (lf 1695945)) (node (lf 16175194347) (lf 891816085010505788) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3490145) (lf 5301723143) (lf 5301723143)) (node (lf 16443187381) (lf 927851484602286104) (lf 16443187381) (lf 16443187381)) (node (lf 66526426882073) (lf 1080987069293920352) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147495) (lf 1044946177043005514) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 10939990040) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860085) (lf 1080973872201596956) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 1004423672310235144) (lf 1826911) (lf 1826911)) (node (lf 70926889558109) (lf 6789167508031340363788) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 270359) (lf 107214598045750) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 123159664394326) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1098983323579875366) (lf 16040927463) (lf 16040927463)) (node (lf 8657838145) (lf 9002839863767970807850) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 8560280145480326545468) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 702645109048705048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 963880283634581558) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 891820491177246788) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784712) (lf 3244397) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 9298122867041077215256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 8855419057754612645974) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393785) (lf 1062964968028889170) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416393367) (lf 1080971123154092056) (lf 12416393367) (lf 12416393367)) (node (lf 139100905971869) (lf 12080021548) (lf 139100905971869) (lf 139100905971869)) (node (lf 9445746397716005191840) (lf 1004406080392364044) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224653533) (lf 7453313345080875483148) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237135) (lf 117661167280214) (lf 1237135) (lf 1237135)) (node (lf 14564270277) (lf 98960341893164) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915977) (lf 990885382885965866) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178761) (lf 7305739413381651562546) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3260747) (lf 9002956972751445442630) (lf 1138699)) (node (lf 1966224) (lf 119856968712216) (lf 1966224) (lf 1966224)) (node (lf 1728709) (lf 8855419042361449857082) (lf 1728709) (lf 1728709)) (node (lf 8255332435) (lf 1044942872669577284) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570256915) (lf 3342709) (lf 5570256915) (lf 5570256915)) (node (lf 136901614297241) (lf 136349911810076) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 122609103093823) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283577) (lf 1062972122370768988) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 1597504) (lf 10537361547) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 138550545711156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 1004423672578670604) (lf 1990887) (lf 1990887)) (node (lf 1007735) (lf 8707745985290935238668) (lf 1007735) (lf 1007735))) (node (node (lf 15100813469) (lf 1008923977362178134) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 131948912050220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261412394) (lf 1004413779524010034) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424537) (lf 8117540267814424346674) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p31223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8c204901a873b237c40f42a3a1fa0e6c2e9840d0b61094e3a0862081c343f4817857b0af215dc2b98e2701c20064010807f04a615a42b6867b0cfa409c7f182a3203616b481690e1073a409404d80931f6e3d8c01890f910361f3c413882f04721f541878f9d05360b1410e804d20420f441e484ad09560b821cec0e10546406c1d490b6854743f481782530cfa3f8c33d90270ade15b4070807f0042004c2c785790aee389c715839b073a218c43587cf0fb221e441190ef1ec6024c047808d012240947db83fd221e13ac151847321d240340da82b5220203ba888c86f10c5443e87e85d30b6143be1cd90fd0ba643bc2d8425384a640b42d6901b0716038403f80190026163c2bc85731c4e38ac87188630f9e21e446290ef1ec6024c047808d012240947db85fd0ae20fec21485b920420f2c07580732203050488050ef8b1e43f481780e10b5a406c871886b0fb2208c15180210af615dc8878fb7041e084412b829d054a40348778fe2a21f21ac3ec88230b5a437480d510182c6079a871c38b0739094e30a80e121fa174c2d8825307c642da41dc8dd121a2312129c0e121c240940498f630062094c7ce87d5105e1f3c40d90f88fab0384812809b1f6e17dc870807f003215ec2b9823704c208aa129c0e101263d8c018809b1f6e17dc2e9861521fa16c487080190b1e15e42b985bb041e206c3e788c50ae20e3481083d121c5038687e902f04a644042bd85791076406c01d802702123f8c33e858f0b5a40b43ea8e271c5644247b1820d04b2038480651098062096c10947d590421f5447d869f0e82122c81451078bea1872880c57b0af20a947f180390212009a41dc039006a094c87e902f0b1e15ec2bc802701d221ac3ec882304220a9441d50e985560934109483b82123f8a074c38b0749038607481b5020a038405a4253a1d200c47b182a3205a094c884900c854716b401a901a84a744047db90e900aa40842dc80531f3a010400d82530bee000c87e902f0b1e15ec2bb82ab041a206c3e78827105e20ec10e823905460b14187829b1fc5440687490fd205e163c01a82ab203616b4816910104b20832882c0b5034a06b40f350e9a1d24414883901aa21b219c46fc90111bd442e06a865304f54426028804f0022389c715910881d306cc07480b4a21303ac05a81b30356079a883c051009e006c00890fd205e163c2bd85771c4e38ac108829d05560a948068fe305320c5c18c8fb703ce43740b181af01de3d8a882d0fd205e163c2bd85750b5a40b4107821104a2440e12c82a522063eda874c01b0082015481090e9203616b4816881b0f9e2314417882700a63e742dc838d21fa40bc2c7857b0aee087416291011f6e17dc12885710cfa3f8c14d830f0472020c0458f6308224092874c8230fb221ac1c690e8a20315d42bd8055204216e40298f9d10361f3c41380410436098412350fda1fa16bc80d80350b1e440410750e5a1ca20ba880d1010b5e406c01a85ab205a163c2bd85790aea389c715825b04a209647b18fb7201a091c1358211053a00f40da80ef016a42ac10080eb02e1440e124900d062e3f8a880c5af203600d41c5858f074216ac81690e10b5e406c01a858f21ff21ac3ec8823041d43f641187d910d616bc875d01b006a43aa87dc7d511f61a7a87cc58f041d43de11c882f0f9e43d643183a4a1e7163c41187d910d60e92878c6d702960b7a877c317053143b607a8076a1b3023c86c50eb871643a62c783a4a1cf21e4872c90d10c5438e21b83c6a1c3094412d8fb701223d8a85bc5ad205a01fc8708f6304b616b481685f5071e16bc817858f091611fc81490270e8213b486290b707f943862d6902d0bea0e3c2c7807f1c4e38ac047809121b23edc7938251005a122c23f820f2052409c40d84ed0f9e21e41fe50df90f2243440d50dd8066093c86dc5a3041d436600c8013011a03b403a90d782c605740f350d58d1a1cd414c50d38dae052c25950d18de61bf43d450cf9006230448450cd87de01ea865c7290a0901f604880b480f701f4008807aa1931bdc38387a88c471714169805b0459187e31185630c3d431e08281e702be04b2862c5f50c4142fe0488269048d03be0968021020a03bc05a4105820e04140f350a7a17e209a3bbc54f0c9e10f23bac7750f161dda416c20b0572429a3eec7dd1059430e3c4865d1232430648d88e8a173243443c486f8f9e21ba151c005054642e285fc90d119d42f6486882e91231f5444848d18b720ee23e8c7d111a142ee2ec85690d3142e6188867d050d20fe3ea883e90e31f4443850b790f2243446e4829921e20a285ac6750bd522063ec8880a16705b4096483d921a209a418c83d120220c2003c007000a11aa858c8bd0fe723bc3f950af828a052401350ad828e050c01350ab827a04ec01350a980be08b262ec36f07092af61588109052d2ace55982f505ce2e2a559cba305d62e02556cab3157a0bdc1758aac957b2acc62e82e915792ace17a82e705e62aca853c1090d0a0a5a852c1cf03ae06f2851c18102fe428a80ac7930f2206a40d881e69fdb07440ec81bc9ef342847f690149ea73d4c1528f789fdb0aa414f8feca1430a9c8505015a1424052851c109004e162414c50a185560a847f250159fb60a9480a509f85e60bd44b0439f87160e7a84ec1fb0705) (ReplayFast.packedGroup 6 0xdbc1c1438186de0e021bfc36f06fd11ae1c8846a876f0e341db43b9871a0ee21dec38d0779119e1c8846688d30e4423444fd8a8613f2219c5470865201e430880690bf218442f483990c220e23fbc8610fed072e46081ca9017230440548539182221a3fac8c10fe9200e4608802801f214c007482590a620923f7c8530fdd1f9e42987e68faf22d43eb48b1916a22c2452c8b511491fb645a87ec912722d444948e791de23b2422c9071089226648388988207244c08148db92262442454c9131151213e489884e9087244c42148c5923623123edc91b0fb5229e48d88a6912f246c44b488592362212426c91b1099211e48d8846919b239c47d48af91ce22ba451c8e7114522b648088ac90fb240443e47eb92021faa450c90f1141205e48688168f9b24343e6488b921a222a3c4c91f0f11232e4918788919324843c448c7923a1e22462c9190f1117fe46d85fe8ae323242b84819918e15c240bc8c50ae1205646685709027232c2b841cb902e072a407c8150395201e40c81ca8ff3204c0e547db901e072a081c7f90205003e3ed800e8faf1f5c00747d38fa6003a3e6c7cd001d1c560f785410ab222e4489880722e90dc62cc871486270dc4189431586e20c5227dc54309f5128e2a284a2894b151425244318a8e10c221ac54708690fe61c783f887fb0e3c1fe43f7871e0fda236c39108d9155e2a08556a30708248c1517b83f645ea8b7c37722dd432e2a590caa29b081c8a651378a9a44da8a5c377229545060589140a21f173c887518f83f244828c6c7bf216d44ce2fe9132a253033489451138d1e444a884c59d2211435610590d48fab0e343ea427586f609d221ec54f0879090e1048242848f0824123424584120912280c54b0a01101e1cb8406957b082c55e42dd86f20b72170c37905c10b8e1bc82e2865f0ddc197432986ee0ca2193c377064d08b6103822c8453081c114422f840e08ba124c20904910a4e1058292852f082c14b4473873211ca113c207044d0f261ca83c8896f153425b44b58a9a12d2259c54d09650b6e1bc82da85bf0de416f429b84160a6a14ac20b05290a6610582988497082412543cb872a0f2a1e3c395078d0f0e1ca83c2878b0e541e244af8a9a12ba258c54d0961157e2a4855e8a13152c28445058a961412281c54b0a05141e2a58506a3030e548c0517d85fe45f289dc2092275434e2a690d2904f082c41350f186f243c2311c2070c45462e2d386b8a313055c45d87ff920e1ffa408c8110395226e460889aa30f1a748c2c0e910d623f28c1c26b012a091a271c20309c605c28c0c05f0b9e0f2a8bfc0cd0192009a8bec3790d9a04fc16f517b8a821efc2ab5179973629e41768b82a2ef07b419b917582ee067a8b9c18b0186079a8b8c1ef1186067c406c861101906760cf825d0339455e0fd9156a2df1cac194516d847e0ca22adc5410ab545ae2e285eca2d3190431f858ca2cf0de409f82daa2cb22ec482c9071209458e8b18a7705de29d28b1c2f905e22e028b0c5c50bd1457e029803900e545761348244a2b709c43328278a2b31e343ca876c97172e2c54251578a821efc2ab9155a1c231728a9c03d00f90cae1bb832a9067214c4194b8b97460bb45c55151802e007c039514f8b9a4536029822c8b9b17342e487a8a2971cac19548798f8621e28a4c5b90092451e2ec8067228b235c3f2c8b50fc9450e1008170a183081c2e28228906f1974860883684cf02e4133514183fa0d7429e913c865b0ddc196513f86ee1cac196513d830206f289dc6110136092287bc7ad0d2a1d2a61bc5950bb130a632686490b19131e24a84c6984f020c11c4c1b84aa43da528cc1b16ae02845284aad897e12f466043a38b2a0e8a54bcaad152e30dc61382f9185130de17682f1186d2a5e5568aa9152e0bbc54d51398f2a1e2c38b5137828212ca89ac033074944ce0458238874b166c1d250f78b3617dc1c58083006643da435c8b510d544c60e681d702e144be2d587670d7142a62e790a8a25b16942e290eea2571e6c3cb879504460b8c0ef8274a2531e6c3cb822504e9449e31c8375017209921c2c7b106de07ec1a78384a24b18e430c865aa2471ecc1c151218a821eec2ac511f8b321d0c310511da17a206a88dd0ef0f821ea288cc3950a9e15341e551178df21c243d451158b42167483b5113822a11ca164c3730591163e2c78864a16f0dbc85b43a1805e0e82887c2cd215105f62a690af004e05f40f35103923620da880c8b921fb244c40350f9828205c2879c65d21822212877c7270e4a1632304c6090ca108ae103822aa153081c85450eb8a8207ec85b855921c3217445fc8c1117d42de0fd8386a04300f408280269f3b0ddc39988798c7e1ea241dc54b06ee1cd43d4482f8d561dc2413c68f022a0a5a3f0c571107618823ecc59704211f562de804d07751f3e0328719903a163e48787e081c303842c747158556096410940e190461f6443580e1205616a4875458f81c240ac2d4901b006a169c81785a5205a163c2bd8575041e084412890e122050a8e0a7806681c30eac0708f27005a43f481785d30b1e15ec2bb901b0b620a8c108829d05560a948068fe302120a6418b8fb721ba3d8c0da863106d50a8e0708f27203600b41519025071e43ca256c72b0f5112ae38c878d0e290ea63e1876c8547)) (q (ReplayFast.packedGroup 6 0x3d413b4d0f8ece0d8a2edc3791b320c0c95286d925360ddc1bd8d0f005a48b46ca85db1b6e1c0c6df85a10cfa1a7447f8825042609e43358dbb04b2367408f83608bb700b41bc8d990606053c95286d925360dec2cb87d9104620743f287d100d2442c2ed4d99a54a4a6c3c987a11b324a9c95592ad89c21c4a955cd9925364a9c3c981d325564ab45be848d0abd4ab6952929b023e1aac2468af316fe144c6d952aba5364a942738b7aa55342c493852a794e60bb45bc52a5a5360de462283051b324a8e1778b78a5431e4c1bc87a10e224a7e387929d82da0c0a94dd29b1b2a0ddc1bc829f054a0a846cc8dbf1b3a0c0c182811f0d560d9294dc37706f248b294cc37906f6014c11344a3897e128a94bc34b11a14a564238854a39b07dc8e65293806a4a4687f90e28d131a34344474d8e3e1d32947c6a70d6630a290cc5d324320fc231ec0c10c794a3605881fd03794a2e01685a105521c66033871904214a26023802f00ce163c1cf5287826a4a163db928383ea4a060ab87ff1176156a93fc18d0e6a141293ec7c10d561c4a914c7b1245149ee29892798f9207fa8d9d1b3070d49de0bb871f062549d636a82e2a4e71ec4286855883ff07fc2af51ff83f247fa938c1f90ab50b2e36281390595128e09a86c1094549be40b891aa4db19544738788a2bb45743a7526b8c6e196a810c091041240828d5c1ef02f2143c8d58556a4d30bc409986c30595499e93390330dd2426a933c6e50dda40d2932cac5155b2ab46575263a4c230742878b12a4c314342898b0ca4bf18dc46244b7829612da537c50d14dd497692d8cb309822b0292dc4bb097a2b2292cc6c10ddd043e089810f03cd2bbe57784bb15bd495e0de913d02fe092292ac3ed0bdd31fe38f871d18fd494e28883fca4a307cc1a587b305e60e0a927c3770302079a926c1810659492e577850d15c5488e09c9222a4930a749168f78909f0c544278856a48f02449225213a42603a2922c607048d44fe1ae913ea36307ec8d845f18302452a2f7c5ef0ae617c28f5d1eb21620372921c1190246009a407c80f01b9490601b80b4a47f11bc25951058a8212f409a91050ab548f6023821ca477183c124523983d2067a91bc1ef23d548d638e874c901320240d1485190a2067a919c03900e948c61418312a45f23c432d522d82120a4a915c14b096948a62ab915d0e9547ee0f891faa2c71ec48b15227a2ba1562910d22108de1e54282522587320e5c28152238d8a0b22910c46f0a0612cc20290aea43f10140c585068ffb006c096419b8ffa066a90ec7af03d6186490dc0a1217522264038888a433018c06f4851901621423fcc7ff0ff1245e48b819ea42f00f405a47158a261c5240cc7d11031485623790d2a4271764908c7d110c9483e01c90f5004d483687a8072a41745742ab5209869a4802903c859070d481687e81a0a40722a445c50eb820243aa900cc5d0342202c42e51ff817603728fed1db01d147ee31b80bb217547e6110828f004d05f6057817c901f1fcc407513f830244fa8fbd0e701d147d636787a88c7b18f421946898d121ea28f9c5d90fa220728f8c85d117e156a8f7c733065946e61a891b8a3db1e7413a51eb8a261ec42ac51e98c0e09128f3c7b323cb31748f1c74d118f236c42b4899918e226425251e183f644928d1d1a30cb5477e30a8426a3971ef48e551dd8422476e412886ca3b342c42ad51d7a15a0b828e8c51323a147560f685132249474e39a850882eb05d40cf51d183de02848c78265117a071c3f980dca39f04fc16f51a98c6e46a28e6cc5d236603728e5d1b72393469432d48099012471e3ff8156922f43f4408480d901a245a8e2cf4704b63f4a8e1c6a70ed9470609f82e0a37f014c1155163a2c615628dec5c5045546ee0b7807aa3731ecc62e51ad8306141a8cfc6370865440e2e783c8921f0e74310426583de46b2119c71f121e18e411988e9220621348cf82648ef7100432fc18d0e6a141a32cc65f0ef619628dbc1ed236b1ef462e4c45988a113c13f8451188946ce3fa885ca3631efc62e51af8c621acc3b651ada31e46ae88081a0a24b1efc89251a9817610ca2f6c5a70bd9469e473865ca34b217c47947fda1fa1ff28d1c8850ab54686401885ca33f071c18a519da1ea01da8cdc559110b22fc47847f1910a1fc28ccc0f500f5465e26d855ea32b17148a6519381be1fde3fb865ca323224443451758e3a13ea8b9c0bb0fb545b60ef8170a2c71d348aec8db1171453e8c790b101bd44968928c5ca25b0e0c892c85d117e1562891c833102944163ed88b6a1eb013c02881e6a1d71f5c40950e98b4a17a285fc1cb119142ee06e865b0fef1fdc47950a3806e02d484ec01900e52e2e2cf9186924702ec06f492191ce196a48fc84d0625247608a868f0531246e2cf90f481df00f40774919807a4412489c59321752446103914e921f1ebc89242538b32094a486c36f21d5241e10590a29203152c8b948fb86f645b21d1c02f074521e6393887886eb081c8ae426786ea099a477d163171523b6103912c91a30dbc89143a587160e921d0c38b074123061c688d0916b1684874482f8f8220ba443c209217d0e1e1b7838684cb0dd413243ff871e0ffa2acc5410ab10ed61c683b487770e341dd42cb86e60b2a1fdc38f07f521861b7909c8707) (ReplayFast.packedGroup 6 0x99c1138837046e165c107845b1a26342222dc227106e08dc2cb820f103a1f4441187e50b7201242eb865308b60192689c81f11be208c3f6881b217203f420b8409044e20dc11b85971a7a34bc44ed0c50bea366222dc0d506f609f2133c267044e20dc11b85970376369c1bd8ea90b724a646a380492216083a133c41901f9089e07e81bb08b6089c133824f04b610646f342678376116c6a982510832361a113c41b01fb06ec6e980fd044e099c0dd845b049e4baa113cdd301fa06ec22d8227046e165c6c083a0844f35841278dcc81fb374c41b82370b2e06ec6d3836d044e018c107881b1046207443787e510d61f441d08cfd1cbe3584983838d0b7237b498183bb00ca17640f881350f9a035c07e8101100e227425142279ba620dc11b859703760ddc1bc837b1c16084c6f1829d0542089c114929904ce348400c857d1a4a092c0748d1310da219c2fb80830fde237c6df4e0b906e08dc2cb882310d603a497781ba9ba720dc0dd8dd31c164bbc044c2370376369c72f85b919fa027c2cb836d0092083c40d882310de42e43f283bb077237b403281f1026a02ec210840f083e3a0c7328e77101e17d427a808907f9382e6e98837046e165c70590ff0741382e6e98837046e165c0dd83771c16084c14e82a125324b246904e0b846e165c8fe4de3846e165c6d081bb0426343c9764dd383764a6441b8d410376116c11b859701d2360468982510842351a6c0c86d104a06ec22d8837046e165c6d08da725ce1f646e98d0f04a2395a6a0c1bb08b6373412884211d0520de0dd9299005a00c401a8d2508363422133d2991a1108de0dd92991b4208dc13384211e09099e6d081bb04ce09446f142679b42350411b8267106e39f41d0886711be4c241bd861d0ca609e241bc41b046d099e6d092a70b3a108c78242379b4208dc78288371b4236041338da10376093c6f1c45b1bc520de6d08419254d099e6d082371e0a3504016820f1b42208c43583a1083239f211bcda11b023504016859d04b64c2411b8ebf010a099c40d8823103e42e43f6886b11be0ff405386210a223bd420b80e91cf9099e6d093090b3a06ec6d38ea3009200b41c6837906f6442411492f70b66382c1528f0b09023b5c34090ea846f36846c092e51bc636846a0802d04b61674984820f0106206c411881f217a1fb446f8237014a187431086390f5e20dc13353098bee17d46f192e51d7d4c1e69280491cbd323e62d82f1191d4c1638085e6a607020c0428dcd25ca39922c7c02f01d2163c032530190de4bfe43180e8a24717f48919132a5fb00bc43688650fce1f4403382f1186d4bee3f38066a5f3439407452bda17a08e222dc37706f20dec122845b04854a9e2cb85a31cf9433e1bb83791d13042414d4e5381da390601c816b07d601d271cc13524b2433c0ab4e358d621c4270ad2a716ed37c601a92f9042137b602480669b6f122438b4d0f86ee0a749798db71bea4bec1508e891a1e38e26dbc29d1bda37c4150829f1b6e38d495e80351b4e385271ac0351b4e1d9c70ace531c8203a497392991a4136de6db8e349be34bcc6f88e149a2f4a6468b4df1a5260ddc9658dc3049a343c6f84ded853a4bcc34982a5055237b46dbc3791b6d4bee1528df4a217208c40e87e522154be640e87d12569477601a91dca5ef0ddc1bc837b044e006c14d857f04514bd61bc837b1bea384411392f50afa00d41bb837b0032014c1258d171b864ba4128820ea5eb0de41bd8228a5e70ddc1bc837b052a0a4c2bf801b045d4bc604180a4a5df4a6469252eda532351a975d2991a254ba6411886b07414b9e01685b900920dec43688650fce442e3e880652216175a72bc3770fb2437414e82a11b0e4b2472b52e586ee0dec308809b04954b8e44d88c8a59b00b415287d8903320642ec4da19b4206ea961c4c119b9494e1dd846b23e7224443a51498b2e47cc3ec4a55897a33c2527c5a1054a0842510ca4f144212f452a4dbb8b261b948a44db38d621c3a6d3c37906f6173c02f822e9b430de41bd90c09a9f1794387445b8afa006411741bba5c636840dd8db3259a353c018845b1036208c40f90b90fda237c20c84091b76369c2ce92c304b643146ccc08524a6029a22dd2cd1a9e4b8c6d0845b053a44246cc52e3806a168c22d829d23bb477407441bb8376116c14e848b1b424b862d192d6a5bf21ac95952dd82a6019a96dc08510461fb405352d98b2e4b5e01a92cfa3fa084a94dc5b90769367602a83c89b23022c2fe83fc83770ddc967929b1b3a3644128824f1b76353c3b581bb06cd4b5607a8074a5374ae4965929aa5a70ddc1bc81150d1e0a6a968d0fb10414b0e2fb92c31b2120c696080a4850f000c002823910620a1a967c259049a4b3a95cc37706f64ae2967cdbb25963642966c37b01e209da965c37706f647a2964c1b506c14b1e19b8c2ea58b020c05352c386ee0dec2f985f50496026c6d352c18fd6207a95fcb17162a0ce459052bd86ee0d8a95dc6e518894ae60488242a56f01241dd52b58b7230da959c035073d4ac62e183c8a55f1a04080846aa557047c1b252a5954a2a8c2868aaaa543084c34e85db919a208222dc5db06f20dec5c1827708b609e294dcdbb04b6353a6dfc3770c42029c39c819106c936de95083049b3310646dd4d958cfa1a722edc5db06f6))) (q (q (ReplayFast.packedGroup 6 0x2ef2479c5490a9a2efa1edc3db1bcd238e56687bb01461fae0f7861f910a156230dc8f3158215342a587eb0c361074317811f1df22d2c671850f16a5186e3f588f30ca62b047848c951df2187c20d840f1d023b0c2cd85f5006a0e9443388df0c36047c5a5461f9df21e4478486530f3215342a58d85023e096c5a5861f11c621ac585850f13f6338c89a876d091e3a02585c54d16152d2e2a6854b0a1a144c5a54c958816105c20f8ec31d0236140198c1384b608ba3f5c7eb11e6194c56085490a9a293464a8f091826102c20b841f0a723b0c7408d85169a00cc050822e98272b043f585490a9a293464a8ef91826027c66f811f1699337e2a785490a9a333405d854b19ba0b943cc879103d6144406e8ce90fe61dcc42d833106fe325a609c5490a9a304a64ac5490a9a1084609cc131b0a047c0508b4c982b1314607c8a110c91fae22b88f28fc71fac3f14bfb8f7a18dc0fb8b459cee0e1a566c7bb231e2216442865c8fa71fac3e948f385ca15242a6854f159a30546098c0f0f7618dc32e88f310be46345fd4acd95822b34784825b1b0a2b6e078827e959b0b942a4854d0a961854210841d1df22b341988adb19ca337c287811f169d2b6e2a4854d0cb223cc42f8adb192e1ef41c04adb8a9a152c8c68c950a1e047c5974acd9df236142a4854d03aa07742a78e55037a06645a68b45165e2d3c3df90b70c6e469432a4ac185ca15242a6854f159a2b645608adb0c6e1eec32e88f310be463455c4ac18a9a113c5604e77a34e216a702c1fb0f7e1c74286834b252e37f6463874a955b1b642a4854d09822ab26f1c54d0a9e18546c285951bfa35e473b8de30db21bb43758d5d057e00d4074886310da20f43f38e831a1a38146b491811aa2345c02382c500ce053c1844e0590da1f9c7024e83857e078c3cf803902d20c2474182e300a6457c22880789d0707540ee81090d0a04b4897848d037938167028dec9bc7378c6c24e7d80a600e40b480f500e539de6fe8d791b0a363c3728de29cdb00d48c34e65821611ca6f1c5951bc6397e46b886b21c5395e2ea86530c65384625f8c509bfb36146fe8d5f0b2a120c24484791afe363c6ba87450cf600d40748869119a0aac34f4e0b8732444a6fec0350b2a03a443287d11bc612246c78dfd0dce0aec6ae4dfd806a165407488650fa2378c36c886d0fce37f42448d8f104a0844154830d1ab9381643287d110da1f9c431886f0b7234f402485d723f601926facdf51ad137f62a6854f029e05ac6868ded00ce35a40238df5a30235426f3c0550789378e2ca854d0a9e4ad46b491811aa216ec2ec474f8f621d3a29ac7c50a6a07fa6ebc07104fd374e39a818d065937363d9871d23c908be2fa859b045d370e02f910294df0d6c8a54a6794ce29bc5344dbf8f8e1c5a256c7c3095915762ae80f308b9369e2ca845d0ca6438c6d0d2110bad366637685d89b0f013410d4d818b8a34826bdc2690455099e04282669ae3170c1e34d6b8b0a09226b3c46b00160eea6b0c2ab04ae084a6acc7290a01354e37285d49a8f091c2be822a9a8302140524081872203fc04087cc9a5f02146974d3d8b7201241dc4d2f8bea0fea692c5f704aa309a690c2cd0459345e2dd923c9a2716e42ec4d0f8dae12da67ec083049e08e488e8c81806a084a414d19101d12076414881c92171874377489d83da480241bc1010d0211b23ebc33917bd187642f890a88cb3204641850f16550db60f983868497242c42f8386846f1ee41c3422f81d2443430e422781d2072e8c8846a8377151423540fd8dce1a72044c1bb046e165c113802d045e072c07e92f3053a1f64411886b074235846a0808881fb072c11780fd046e165c0dd8d5908424bd20e5c22f044e03f411b859703960db4972824b1bea370c97490dc8497072c1b6840d25ca08bc113802d00c608dc2cb81bb1b4e4b4c979829d0fb2206c411886f10d60e8472f930726063a0c7368dcd071a16e41dd87d70bee092a1b6c22f044e00b407e82370b2e06ec7328dfd07424bcc436829d104a1f620e5c22f044e00b407e82370b2e02140e5836d1c2237d4974845b84b6083a1b6c38f045e089c0168063046e165c0dd8da725a64bcc14e87d91036208c437886b0742397c9838e831cda16e41dd87cd0bea092e2328816839702141c7822f044e00b403180fd046e165c6d081bb1b4e0db430a8d0f0fb2206c411881d10de1f9443587d1074237d472f8cfd260e4b4c2dc83bb077237b43e680650bae176473681370c6e10b40f880ff0f6a072c917422f844e00b407e82370b2e106420d8409082e08bc7088d591bfa381412d85f5010a083c40d8823103e42e43f688df1a2508be8678227005a08dc0dd92f3053a1f6440f88df103642e496984170812106c20c837706f20dec2bf86790b0a1a1411780190496116c44e825b106e375c75c8ecb04a717dc129489d9dba3b1477d8de7010a17f4133483784b6207c46f88230fda206c85c8227005a08dc2cb81bb1b4e0e3c2fa808507fa188440b80a70a2216e474e445b9b0e35c46b58d7b1aa617d40458266844f06ec97b822684cf13b41fe422781fa345c0dd40fd81fa106c133822701fa20dc11b85970376369c2048417041e116c40d8823103e359c7478e9d21721fb446f889c9a270ff4684c0a70a22431222dc1bb2532) (ReplayFast.packedGroup 6 0x3a042cf80e910da1f9c431888b04aa3b0c285822f08be19ec276846d106e03e47078125092205b40b584df1a8a2a4c6f68ea69527078c2a6879f0a9e46041e182e10afe0a5a546c3a7196d29fe2a4854b16aa12ec5ab4a3f81aa09da3e9c54d0a960e648898e0f08fe3a04019859f054a4b3a12ac54d0a96153c5318de5147e3b6c23f810b08fa120474084731df23c342c2859f080e024c6c2803301d2219c46f87d304a709541294a678b0a11ca51fca3f081e361251fc22f081a28fc72a8f0904b61e643c88125023e299c2468ef90ee61d1c0cc8b1294cf395478487990f223c343b782ab0e862fa251fc22f023e298c51f8de494c7152c2a78a59813618442034a3f881a3c2421783910bee096c2ce9135183621b4433830f104a237c8848621053a1ce41b24a238d0a0a623e9c40d1e1110be2048e80845f08bc217872389063bb224fc4a1093e186e216842b217d13f600c80b4885f08bc245822f0a7212e43e9850b033a34143c8853f0f3e3a043918f0d0c361c3c2cf871d017e288c3d884bb14da2584871817903de21a44668a3f0d3a0d5c23e8edb0932125c0cf8805114e1f6c462842f09f928fe2a6854b08c219f476d91131c1d288e74087231e1a167c3cf84b90f221c3c11785390fa61ce42a48a3f14d22ba437490e31c5e21b44128963853a0aec72a835919011c8e246822e817f15242a78722817b02f405f87cc8fa708bc3c885490a9a1e7c29b8483091a2bac776870f15dd1c8e56884bb15a5186e2a4854b15c206743c8879f1dda1c3c53344ef88423c22117c22f0e463be42a48aeb0a962b942a78ad50fa60674682853f091212047768edb0932125c2aa855309e213bc565844f08a22bb45118637017642fa117cef912c61f4c1178a591caa0d5415f861a94b33be42a4854b0e4623cc52c8f09036a096c6c24a598e461f4c2d58a591b0a093c6f2860714bb19bc3194a599df215242a58723036a23ca3e9cef90a92152c39188f31e1a297452c8a63036a36141528e0f0fa6093c6f28a6b862e0d8a3e9cef90fa6258e2a489630a1a2a3a4b1c54b15191f4e77c85490a961c8c4798a63036a361452e8a591e1a06440ce854f15ca258c56a811b054a00c470789fb1db6118c2768ec314d60a642bf8585080e01fc00c809b22323794753824f258a0ecc3e94a6b9df21c8c52e8a591e1a0a9470785490a9623cc53181b51b0a0c5c54a824f1bc9298e77c872314ba296478682ab1ca9297677c85490a961c8c4714a598a92152c95249fb8a9a152c705472394c627ec77c819d0a96153c3918a590ece1224240848f1e123bb476d8e810b3a125401a80e91d4e218c52e888b14b7008400d81092232383c2be8837080e13b47614a5993f61c8c77c87990f22152c786876d14b2361401e8415025a3b0c08581091db6383c27682a5154529664fd8a630e463be42a48a5914b6143c5404a5b8a9629fa52cca5b14b20a941278e0f1bca213e18b83608e472a7c7078a63036a36141ae833113f608bc1728723054a29ac78647238a92152c5528aa315322a6c544817b0e461efc0fd824f109e0e0a535c1b51b0a06742a487671e12096c54786ab091229ac5494a9f94c606d46c2835d13f61ce43c8879f02120a6433c86851e1a16840188a9f0db21c3c34c88fd10d603a42438e80953f0c341174a6b89763bb2531cef9033a1e643c8854903aa07742a587710ee6298c0de84151d86120476d86ab091213b47768ae114cf12ec5714a6393f61e643c88771045e06740f1854d0f3e153c2448eed0d5612042478edb1d021254753918114ba0424171830894bb153c2a691811b7204b401c92891a892936009840693f708bc3cc879105761b7e35a8770845f3be43cc87910f3e152c117871113f61dc4533835f153e1b7c571850f14d91b7e77c8e2f0f2208bc4fd87990eda299c3b8835f153e0d6c7868d050a961edc36f8a7f0c2a14fc2a7850f14c62974391862f149a29aa54fc5491501299e11787990f2227ec3b8876d0f3e1c447868e2f1df234142a482a915521b7c55287b70c2a14fc2a5854f15462a7c2878a5b06ba18bc54c8aa70e46293631b926c93f71e443cf822f0e223c3477c85490a9627ec51f924b150e143434a8aa2947f2bac552869515d127ee77c85490a96238e09488f2845f3be42a4854b045e186c47186b511e7299c4798ae10a262b92479c50f0a222baa471c22f0252186e77c819d0a92152c5528aa30a1a2aac3558aa9097609762448eec845f38bc0ce81e30a9a1e7c2a7829f1c1e12244168eed09020b848c08edb092a3a9a0cec5490a9a152c30d8e2f033a2b5c56c822f1df2143c2868a6515be238c35586b504ba2b72471c7990f2215343cf87110ee22b741af825d95420bd455c422f890615340ce861b1c5e1e443cf8eed0e2e2b74374848d1e19067608f88f3083a23cc20b8e8113f63614019838b0a6e142c2a4854d0a9e3c2489a886d10d21fbc451840b1d86021412e8a3f033a33a46728619014a035422e84df098a3bb20cec5f5071644d443190b9010a0ff40bc8d2f10da1fbc019854d03de238c675822f24e622e487e819c91c7021431b88e2947f2d4c0538619169d0976019854d0ca6115c117825d149a478459780a1147d29362a4854d169a028452649fb883e23ce77c854d0a96047c4798afb0a1e)) (q (ReplayFast.packedGroup 6 0x1c8c3f1451d8b2a00cc074824f0a391f8e342810905720a62391c30f049e309a217c79903ba37446ec8ddb1bc2165401984ed01d2218c436886510ce42e444587ef0fa2237c1338837085e159c6e28de90d0a042415c8299065a44bc378c6d9186d029e247809f014e109a217c0850bea0ff412d80851a11029e30385ab009610bc24784810912029c04f81d503ba152c0de86f11ce239a473d8e3d09da066458646f18062165c074851d806211862cb90fe84ab0b3441640a78062165c2a6854f04ae118471e8e511c9a392472284ed01d2218c41e90b91116099c41b85670ada37cc2368467105a002c24a82c51c86460410e8d9e809709540538d850096095c127825b1caa379478484618c0e16ac217c76714b9095612a8e810773168c949425d8b463202053c04b014e09720cec461102d029e053841f1df1029e025819d029e152c2a783b910c6222c053842f090200f476d84950de23a9c52d812c885f067405384bd077221a445781910a2e14740258481036a3b6c72a84ed0e8e3b0c20a8f08814f0ee4431888b2172012c0ce814f090200f476d80a70de204b40da842f082a3b0c276846908ce00342b683fc8de3012c0ce814f03c61e7c15c82bf0d6238bc16f88ee814f012c2408edb01f20424053442f9e12142c3cc87910a9a39543b9874704b2305a1dcc25525663a02131c0ed00e50956247804a843f1f8c0324213809a16f41dc40a79c1e1a0423540878982333a025c0871d86012c217408780963a040438ef9090e0954276847f1db5021e025848b1d01012e01a8f0d0e4619ec109859f01d221a4466886d104a1fbc0ce85490a9a245c025869f014e3be42418eed0dd212fc2608e2f18a214e44b18b4c8097245c78687230cf6117c109859f01d221a44578863111620f4437839b071606740a78d050f321e442a4854d0a7e152c2a7829d05ee1a545498ef909da13c47618a631bca087c28e819103d2124425c804b08d633a407c876d0c522934096404b826a1b0423181570ff6225c3ed84a5010e012c3e6421f833a1304943854d033a13043db81f51a0a14fc2a7846b001603ec0ab87fb10061f6c48486f10d7e1b0c1dd8ea7230236e4131821e95273c3434a819d0a9215342418eed097e130429b8ce8922f3c34391867b0426167c0748869119a21b43f7886311160e2c0ce8d050f22152429f879f0a9e1a6434e80a71df22a4c78487431caa06e42418eed0e1e2a8c07c846b026a12f466c8b5b017a07a40bc891695470a742cf819d029e04b401e8d8504b64a4a053c54b0a9e13b428887411d863c2453184150c0a101c6f28d8500fe093c053472384263c342cf80e910d223342a6854b1db60e648898e0f0cfa11e423e8eed0e462a56152869c8e473be4786867d033a12fc26082a50a92153434f8c510a2204a45a6421384263b6c23c8255833a1e442a4854d0f3e152c776870f04aa295467042558a9215342a584bf2585084e786859f01d221a446688631116067433d883708ce383c1098ef9152a095434c84bf0e452a56786819d0f221e7c1728711152a12f43914a958a92152c67884830dd23bb212acef91e1a06743c885490f3e152c71782b1045e315c24186950e1e33c2117c13503ea12f43d891890aad084e786845f0a160e6c248859f01d221b441282110972167c0748863111619ec23680ff001a0674233813510d221b43f78d050a9214fc2a5854f0552084c39f87450d2a395411784dd19e233540fa851302ae2d5c3fd81b50fb6361405d80a2845f06742a4854b250632da109c4b9115e23342cf8515250e1a620cec2551d86084c2fa8a951d02067477c822f1db613b45548aa31e1a19ec236800d000a0ff4555d0e707492a8e1178edb033a3be412a8ec309da2a547408213155220dc70782b915452aa62fa888f112221f443483fd00060e92551ca951d02067477c822f1db6095476184ed0426166c2fa8035074a218c43390b91116237c1fe88370116383c6f2868502120a6418b8e550e8e0964310422f8a9a152c1cc91131c1e067477c8213152a3a042cd822f023212042398f0d0cf21d048718869119a0a9434f419d84aa3b0c0ce8085083e36123e9c3d71bcd067612a8ec3042617d454a8e811546218c85c83fd0b360e3c117819d0f221e7c092847d0906123476d8eed0e1e3c342318461092a1f4c753802f102e35142d98aa780aa4462551c213152a3a0454fc59b21c52a56243847f1db6123c78682130c2a0954761819d0f321e442a4879f0a963bb4387848b1df21db4276874119ea12ec6794815a5f62052277c54d0a9e2a52109c21309de361254cd0fb10d129fe4fd849084273c241098a7f09023b6a53fc22f091a047c2478e81006609547618ef9033a078c2a6879f0a9e13b409284891dda12547539181073e218c44588371c1e20b434282e105fe44bc53f81991ca92a5602a83d10789084e78482131527107477c47d38a9e15340ce84951d4e46046dc888b0cf60954761838f045e11b43e68041008e44646a285b302d2205c71783f50dd20aa462542139e122a54549850b1e1a08bc20c8e810b3e03a443688250fa6084c154849102da38ba54ac03308323a02549cf0d045e15342a584191d02167c0748869119a2a4c76d83992226383c092811f0cfa095c1528e550d3e1ce41b54a939e1a) (ReplayFast.packedGroup 6 0xa14019804b0b2a03a4431888b10de15b41c5809f043e1c841ed8e930dc21cfc231873b017a020c28ec63b084e185428e478990a610ca39fc56d0ace359a39dc46307661f32370c3db1d26084c6d5849f87d605ac3c885490a9a1e7c2748a550e210f6e2a6854f07b5087e019859501d221a445788cd10da1fbc431888b0a96153c236800d01f2127c1f58ca4826f1fec05380bf050a00cc025859501d2218c445883d0ada159c25c809f0f2215242a681d503ba1e7c04285fd09da10bc233846d001603e409b8deb1c2e087c6a6803902d60fac2748711056229540968dc1037a087418b82c50525087e43287d110da20943f380330b2a30dc3ec85d7043e019c3da82f71c7104de2b680a70ff602fc1428033009616540748863111613b423680ff08ce04dc07c800b217202141fc88650fa221a445788cd10da1fbc2b385b7186e16540748869115e21b441287e70dce1b840a7816d00ce347a370c6e30dce1b6425c85490a9a13a422886e10a2a1a543ec46e18a7e152c9438a1f017607e42ad8067116e33e43ed45b7810a127e25c85490a9a018c01c816b093e1a6434e873f053a04b40c880a30a2e02ec0fc91d901bd127e36c8836850b11e425c804b0a9215347348e8d1ce2164c33d82850db21b9c70d816d09d20fac2aa849f0b6b0e3c1338881102515562a6854f0b7616e4252cda32302398a24fc53f19f617e402586db0dc617ec3c488e70bea159c018867b0b2634a424f888d0fa2196c2eb449f8bf214fc2fd88c9113622fc27680850a92152c2a7846708da002c09b80ff094a087c2ad849f19a1087e0cb80d9043e028a142ce8d08f239c433d804b0b2633ec25c853f050a37e42a985670bfa37442aa883911ed155634c869d0e721d1414e8a6b1c79154e276867b0b260e3c133887f1102233444888130d32119c23685b50b6e16e439d873f026e2262142c67b085e222c2aa40bf8ff6029c02587910f3e1c3c3708e691d1a39d437282850aa6368c05f8da31cea078c2a4854d0f3e152c6708cf11416124425e911315c637e4171816918da0b1c70d40bf8b761b942c9838f09da39c449080bf0cf2206241cc7d10bb1154e7468e750dca164c1c7854d0a96153c8c08e630b72154c2768e710732444c4908df9017e19e440b855591ea2a522a9c1e30a9215343cf854b19c233c45058491097a444c4908ae30afe05a416f914c89eb13d427990be850b012c7468e750dca02141c78cfb0f3e1e4438785490a9a14fc2a5854f1a5200ac1428da32302398c1f88ca9198232ec659842d085615542a984f509e6127424d90be850b39d474686e50b2615342a585bb008e176446788d5107a1f344668d1709220e6488989211bf219e4142869c8dc31e7c05387910e1e1fec0258595006603a443688250dc220e437287d9054a29fc70148cb809216e42ca85490a9e369c06a858e907300cc2ca80e910ca1f4452689088dd715342a78db123023a6a370c04b0dc216ec2dc89628dc3012c77980330b2a03a443190b91d9e245c43287d110da1f9c437838b0f3e1e4438789090dd61b843768e37092224842bf8839075e205c4658dc114a22ab452a8ded1a99295601c816900f3014c03c4a519cfa0fc2465c3af0a92152c3ea8213097612fc1fa8ae1196e05a41f848399a0e20f4025854d0a7e153c4b18eaf102e17f42fc85fb119620e41e1911907ae01046a685d700ca449c10d4a4d8b2a15a42dd85b912c61244019854d0a96153c1cc911301d221a4466869d149a46041528dfa949b0a946cb49638a9a153c6e091811d5d24260198595071615242a6854b12123b3c77980e910c642e448b8817017e33846788cbb097a2b8c228811f14a102fe2a4854d0a9e0fd466c8ccf0a1e12f45a4811f017d24862a6854b1cc9245e2a6854b0ada19e41338e651dc92426019859501d221a44668801092120ce0848298900316542a6854b0732444c08584730cf216142bb86990d3a1ce43a082a51cae384a3fdc0a7009615342a58ebd1e0602142c987fb106639ec4008ed50732444c23c8e091dd219f43728897854a461a400cebd014e02140258f030ff620cc73d859301d221943e8872310021b642ec4801814e3af4042804b1e061fec419845f092239ec2c980e910ca1f442a4854d112e1b9c716816d09d20fac2a4854d014e3af4042804b1e061fec419845f092239ec2c980e910ca1f4444b86e71c5a05b427486e309720f4c02580a71e06164c3918ebd1cf603a443287d10bae34fc43687e710c621bc04f8ea1009234f41dd842b0942163c03380d902ae109c40086151241225e02587230b26176241bc3eb09d120ce0258f030b261e443cf847f090e3b543878ee90dca1c8c1c785490a9a152c2a78833092a3a848c084ef1b6a34fc02385d9119e235c3e687e508c6295403348338a9a0e9c65947fb8e4600040028033005639ec69f847f090e13bc76a8ee91d4219ec24a92528e4715342a785bb0b7236d48c08ea08bff181c319451d8866214c2ff446b89ba1172217c4ed106d029e025848f09021224053842f010614747748ed51d7a39ec1c885fd0b2a00cc074886310da42f444587230fc63824080868108d6003c40b8495008216cc88c8ea08a3b012c2478481014e10bc3fd851d1cd11fee2fe851d1ce213b4133888310fe20cc44888371bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x12e4372870f0bb2233c41e82190adf0b14184425f8b6a1854007804b04be378c6b284871af1097e158810913f60b943cc8791007a04b40db81b50ee2097c2b786790cf62af476882c5090e0864738883d006a246a12fc59704be20d41c78a6b1ca2392472684ed090e38f401a891b107a222c10d800b08d929ae15587451dd2121c8ee8e7a906b3af43a28e4484bf097c75b8e45090e0aac734869f006a461212fc5490a9a152c52d82ab1ca239242768c1d19c633cc572825f026a20d252dc38f0a96153c34f8c59189a23d41fa8816906b07d40ab88031069294694f8304949b181c4434a1f8f221e7c6db912e922f003c3718d7e921306d424f48e5805a011c8a348dd8a9a153c6f3489b807a1e640f181dd0f3e04243f1882d004e0b840488169065a06d40964719808e1c6244cc8991c222a9244cc4bb09822a82444c49519c122066f18d648b6b003c21085b4907305a440cc0eb22bd1fee2a5854f0126101a3c4c45104fd1cee6ab8a631add1c862fa88168dc7378c2458d648dc33c4478187471cb91b6e179815723420e0a2dbcec909da3b822dacde3091e35922c8d211186d14763a0869888670b84916400f801e012c219851d0b2113c62a6854f0b7616e427845918b2e298c2308031041e208c43580e908123a1a2a9c1bd0259147628e800f14c610cc23080310096165c2a981910b21154e28e800f14c610cc23080310096165c2a98591a58a1fb4411845a8aa7003c219851d0aa6298c230804b0b6a102c2fb8a6308c200c42cb85b70c42164431dc409252239ea2dbc8dd11ca42f44128d2522120c3c14e83608b6b1e643c885490a96102c3b98e510b2230842878c1c8b2315242a5851124c230622a9c5f714c6118402585970f321e440ee8331065a102420587730b2206642a98e7b0c420d5c1a28cfc8b2300c49628b0516261fb419f88232211154e46e88e5217a2094692833d22111476007843314c6012c2048de90062165c6e891fd0062165c22d446184b6093c6f44433881a003a1b8c16902590a16084812c832b4844074400f801e0a14219819506e2122c23085f50062012c2c8847d08b60e3c40d882310d603a47388e8d0aaa19ec40b4371891a003a0cac03108c21234025847d1d9e0dc4722851d09ea208c435848b03290dc623e8eb30cf616443a1837105564b4228ec47d1d66012c2c8851d0f221e7c15d816909061c3c186451d9d9e19ec0258e230dce0aa495044f38b76011c10d44618062012c23084f289eb165c10744f38096122c743859501d1131e43488a3098d13c675691811b7910ce142800f04b610cc12b8e5a886711f401881b9091a122c7708f110cf6012c7438597049e37a4074886d10d2209446684331e2213c424f83610e720c5c34f82a51c2513c6719804b0f221e7c78887110dce0aa462244a386e61b0c462449f85760daa231c4831c9910ce14e87d8850b1074007421f8c0e09220cbc5fd102d06567598e691a660e441d1413783f61efc1c390e122f503ee3728818817b2d042878cc0814f152c1d38cba801f029c3fd800f017a03ec243847f00961e443cf870f010614fc6818ef31da204dc2a940fb8ff6029c00780bd08fe012c24380fb0b261b94768867b0096065c37585bb0329065e2dc81958b6a04de2fa84191de103ee2a4854b1de63b942768a8d0a9a152c25d83a7195902fe05f86e70dca38aa05fcef30dda38da05ec04b1d9e03ec05f86e5017903ee3c8879f090e1c3a05fc083017b121c75b4083874e010e2a4854d0a9632ec6608cb324b6143c08f8b40801f1fec053804b017e11e4142838b0b2a00cc00780431d663b3c33d80e910c6205c022c54d0a9e16ec2dc8dab23023a4a021c033009616541c584790a9a14fc2a7808501f6340477280450746010c431886d10ca21bc41e90b90fce1fbc3e883fd07f602f427980831d2e46046d685bb008e345c10d92890bb2175c361863902661b8c27a40838b720124215808281f700cc8fb8266808b11e469b816b07d64662007c7fb014e02fc1428033009616541c584790ace003c7598ee5010a17d42fc85fb1dc203a4431886d10d21fbc46688af008a34dc1ed8e9701f6013424f8dac81f711e41ed8e9710de3acc0428ee50ada1f3446080f907ea16da022c0330b2a03a443287d110da1f9c431886f08f234042a4853f0a9e011406a866f08ba0f4c74b804901070eec2ec80670db61b8c97184a2808b010c019859501d221b43f780bd10ca1f44680853f0146065461b858f0db61b8c02290be808716540218432801f15b43fd80a7017e0a14019804b0b2a14fc074886310da21bc44587ef026e33fc767821f1a66003c236800d001603ec07f80830c7602f40cb843381ae163a0cbc889086502f6019819701b2028a041c54b0a9e34f439d8ca4801f33fc019859501d221943e88863107a21bc2b3854d0a7e153c39084f1001e34f474991811b56011c68b821b251217642c785d70d8618e409986e301ae036485f400f8e4233fc019859501d2218c445886f10da0e2c25c853f0dc21e24231800f017a020c28e47898a92153439f8caf0e770f4c749400f8a9a153c231873b001e3a4c02391811b55147604f851c8dc318ec39080330b2a03a443488cd0ada143434c86db0dc6231446488b70f1207042ad421f814e04dc76787fb017e) (ReplayFast.packedGroup 6 0xd444b41978716003c0ce803902121fec01a80271b5603a40488863032e364a2aac54d0a9619ec33e828722260c4203ccda512c6164c034857f0afa01142e98079001e067449087fb050e3a4c1c8881707cb17f44438dd480f323d4467881b1b4a164c034857f0106084401a8e6300f203f410d40798b26011403c86eb0dca1762041c2a505520c4410d82cd157901a6041831100d2086c55380450b2e0f941548963091e398c01a84890dd6154e376921287cb020c18880690436165c4fd828707222a9c02287910f3e174c1f28dd509e2398c2a9819d08223a4c2fe848f12c61c44373867b188a205c15a881b1c86093410645538ba6003a278c59723b90f9604183110b2e2a9c6d28053040e174c007819d007204240488027072647747314083954e369402981e30f3e0a04041822f85be08b2041caa7010505be01b80eb00ed020e6d285d3001e20e40ce40458ba616cc2dd85b9008a097c5538da5001e067404183110ad620e410d40838ba616cc2dd85b9008a097c5538083053a1584034821b02de0a9c4b1848f1c861a143f18555143e0c5c2788dd504a24a4a034caa70acd01162d985bb0b7201146d285530622020c2e9800f033a0a8411740458b7616e42a983110ad6086c1f284b900c6020c2b0854d0a9e174c8c082a50542003c02289631c86067427881b5091a1c8c247855507e201a455680430d56127a034c02d01d221b494987e704a201a46ea80d522a515ae14f80828aa70f9425c806301060a742dc85bb0b66078c3c8854d03aa1e7c2a785d30aa6086c0b8871702a605bc3768ac912c61a142b59181074e0fc22b5c1e30f3e3694170911900360a5a2a9c5b90b7615842d985d3001e01140ce84f1005a154c4b1882d059a36942b58823041e0964117456b8ad621ac1d1848f0aa9154e2e985bb0b72020c2d982ab04690f96041829d0b7216ec2d985d30dd60f942a98963001e06740b6803d054a0aac1888109025a06d41178e42862315342a783108aa716e42dd84890dd50f962dc85bb0dd6086c0b7848912c505be15480838b7216ec04186eb0aa6121c2aa407982de0f9401d80789027176c10845679b4a014c69040838b7616e43cf84b90ba61e442b3870f12c61b9440985550916020c39148138dca15842b48e6c8fbf1aac1b54567891e159a371ce432302367a2b3c5550aa715848ee43119bf646046cb42878a9a153c6d691811d2d097e2a6854f1a5a460468842358d26003c0ce87910f3e0a74154821b045e36941668a50845f00f42a6854f23020f0c88c8d9f003206d422880b4843715342a78e1f2302366a022c0fb0b6a003c02585b30ad615842dd85b912c6067420a8045043636946cb91190082006402a8d11005a4b3440d88230fca21ac03280d5045e364c04587cd020236b423f80e90aa908be01e879903ba181c124807d036a0caa10dc04b0a9a153c8c08a4d0b7237ec1528415008a15a42b3879903ba0cbc6ea808b0436390c188824d04720a1c85e881b1169086e15d92c8833b15342a78df481f7003c025854d0a9e03ec2dd85b9084237d207dc04b0b2e0ac408489fb0b6a003c3cc879101f6363c772803d082a3b3c0ce8dc1043604b40da81b71e061dc4276822f0c0e0244923824904c208d455e82c5043220ac41e886b119e175c32986330b5a438c746423585220c0a117ce5d13f63b941c8879903ba37ac19685fd049a0a6433c88171026206c449820f000a11b210dc4151d9e27ec77283910b2e053c0b48d4d005a011c03387df107a086c68b8261058a2af49238679032e37aa0cec4151d9e27ec7728391007a012c2cb82b102121e640ee8215059a06744b18abd245a37ac196857f0cf217f40da914d102e04b46a687df029e00b46f640fb8b6a1e443cf80fb059a2af42bf914d045e1c3c0b682cd05620c0a117c2cd0a9e15348c089fb045e08d40b68423084a1242117c00f009634346b4802d046a053c0b6822e846b0ac4183422f9b7635e20cec2cd157a161444340fb856216d4007804b0f221e7c117814f02da05a438786e301f6181c923809104c2092418b8553033a00b40238067043620f43ef419d9a76097c69140fb882a05b4025859713f606746d68dab1b2636c41c8867b0bfa03ea0cec41502d205b40a7804b0b2e27ec0ce86e51bba3adc7688d3b071e17f433d802d008e20520cec16913f6012c2a6854b0bb2233c46a883d119a20d41628d1704322dcc5e18bcb131a345469b8235033920d6158879903ba2af49168679065a06d434c8739093d1b8e2cb8d511af2343437288e48aa7367c6d8825f85564aea117c2b105ca097c4fd8109106a012c2cb85b5001e154c11786e2906b16d4007804b0f221e7c6f18d65122e121c3878d790dca020a117c10913f61e643c881dd007a105409681b7036a0cb43b882990cf2108c1178e490722296a117c5490a9a0aac126883515122f8c5f28745045d296e2cb8e451c7a17f401a926e906b0aac1268be88dc71e643c88d571bb600f433d812d036e06d46f087711b960aac3a2841514b637622a9c109001e07540ee8607248e091412386e3062e004c2a9425f856204244fd85b5001e1e8c3cc81e50f22152c13a823114c6097c6a88dad1b5600f409681b7036a36d43b88d9f09da0aac3a28c5884bf09840258597056216d43c8879f04be)) (q (ReplayFast.packedGroup 6 0x35c2597c3ed00f52c368b2855a8cab22f44738654961711446064aef95de0d2c1998bf695df2fbc19f8c0095db2d945ba833916c52bae00c807495cb2e941a18b8e95c32f5c1a78ba095ab3684074491b8716246a560c59524250e3e1c79122955b07d48824aa7841647e207ec59301f914762cc851c84670d0c1194715867e1c52488d2991221226e0f7889a954703ac920445b8062116a2aac5ab0aa915761f5855c895b0ddc2564aa1806603a254ac537235d2a4e1ac91d0951b07e489244b78dae12da544c34d236d13d601684f494ff0d1493b4a6b83da46e247dc73311f5296e1c5913490c31efc4304a5189b249ea0cec19d1b7129361b1836b03020cba50fc5950741277e2cf80e8931b1b5c91549578b7e17043d449558b8a35ea486c5251219245e36182c8921b11bc472c1830a090f1602e83c491bb171c1e348cf80b2079a465c689053122d60f98156896f12dc0a584770969226e2878556912f25544ab858c8dc712ec3714893915a223a443c2830559191e323858c907307bc3df9208906b1efc4864435817618dc21a48198122092240ac78f0f2e1db2400c7c10e1d0b6e395828b06b60cac0eb82da8ff71ac425547838c6e2b3239fc1ef033d1b8e3db92588aa73b3c5318dea894b15242a58cb71676144c65e422788323bfa021c48f091201a41c680450ba612942ca800f0b6a12042a980431af23bc47688e03006a1a04113881725fd089e2f985f50ff63ada021c5530ba6120400784a50b2a01a40218d5b1aea1a040808495006a089a021c5530ba612042448069094a16540ce83af00860fc4207803501d2218c432888b0fa220e42408045186e1bb42468e251c4637bc2178e2c8087174c00786e300d206740218a550e7d072e24a86810202072a39fc595006a03a4431886d11161f9c6f68d371a361c8e24a92ae8dc716543718aad1cbe165402285d50ca61bae2a4854f01e21172371c14f00d206741d785d310320fc22a9c5d3091216d400784a5033a20b43f182cd0dc61bac2ca80451aba00d42a946eb80d2122425285d30b6a1f8c0ce882d059a12043718595008a103c3758e251c66388c01a84950bea03a4431886f21720eec00483fd09da123471646eb8ba6122425285b5033a20b416687e30dc61bb42ca8045006a484a371c5951de238ac01a80e910da2094108820f054e094472683171bb9010e3cf85d30f221c5c0218d79008a15242a788cb1b4e03b469d40438a9a152c02186ed1c4a357424a840f083e32b471184ed1c59010e2a68cb3092a35d4021841f1da915ae27d87830fb512962448e7500d206741d785d3001e35942408e71092a123473d856b094a0fc22b5c54d0a9632b4276840f1cd1129640c8e750f2215343cf85d302d21c5c70d86ed1785108e34286b8882b06d48a943e594c609446ab43a384d20c5c8df857d04890c462d586070aa90af640b85f30ff5097e3db91aa846b0af4186419d833a36c42e9800f1aa211e46d6859700d20e3402283111b8219ec11a84871b4600d407488630906222c40b8db50be615ac3fd8dbd1b5603ec2178d96846b0c446e0819d1b62174c0078d51046a165c12f8068862306742448db084bf366c3738df1090e368a11ac03d053a12246e082a505560aa46cb8d9f1b3604240da90b2833b174c0ce8da3001e106c6a8419d846a01a425c80450f221e7c2e98595006a003c6a8825f1b5a11f42408db50e1e0674021425f871a153424a89df13c203a4431886f11161cfc1dd88170082012433d86811a2237046cb82b9113508d625c83a71b46165411a803501d221a443288cd0fa2097a143c021002a02d212fc04508fa12046da8dc1033a200211ac3a71b46165403480451b5a125411a888d112221c443483bb04ab000407442359b5a174c11a8069074e12546d1859504aa36ac02290e310c621bc85c83bb0e7e00241fe84ed083e36d212ac5d3081e08d60078d50833b37043728db0810709a419640698b2e15342a58069050e0e64889848108fe0c444b183db00f30a948ee40698ba6003c0ce806904be00b42cb8045072209544b1867b00f236941d188171036084496682ab01060c442bf8234874717cc3fd83e51d2501e612a89630cf60e442e9800f033a165c034825f008a15342a79181094a10546d58423102e17cc2fe8d930122092403c882310d60e8a03cc06904be00b42cb8211259a0aac188831700f1108e2e9800f033a01a412f886307470e8c21183da894b09544b1867b0722174c007819d00d2097c0168597008a36f42b588171036129427a456b8be617d43fd8daa84ab0e4412a848f07b509562e9800f033a01a412f802d0b2e15342a783a30b6a21b4412821109ea12948c082551d5a01e412881b51baa159e0789152894b174c007819d007a36f412882591b2601e407881b500f90f6e2a6854f094901e62a6854f0dc501a61ed8da50ace0fac375807900d215f43c8879f0a96174c007819d0902123441c87fb050e3a8410d87171d2613b43768bca8acf03d41ed8da500a601a42be85490a96153c22e86530cde01dc7568013005200dc01d8407033a398c6098e9284ab0a84153831104aa086a2aac7670c650f6e1eb88dc832f06d490b407980d2160c2c0857d008a15342a785d312c6164c2aa807923020f6c27780550dd6368c37281970622) (ReplayFast.packedGroup 6 0x3f1a2edc5db0d41172602985c8a357075c2824867915a219a8cdc09909fe063a6ecc5a323b931c63338c708f9f1f3c6ec4b9383da31ca0bbc17902ee2e4a4edc9db18e5195e32b8c808cb71eec8cd865aa34f2e6c5d882ef17053c4e5cd8bb105f229e25e1cbc3150a12ec53e4bc389822f0a639cf13190131c66398c70a34b2fe441a8c06a3472e6c41a8bac8c13165c0248608a29b3da41278fbc9bb33f4c1278f9098e737648a64b27964e31ca8a6c4510c2a462431a914c8caf469432b518997362d9c1a68af8a30f3c4c8da5185973e2e1c1778bd09e27469488249899ee2093c7e14985849a3c4a49fc93f130a12f44c45171919a45be43492b28b93172411551658cfa1a7a8aec67b0d3d45365cd8baf23962be28a5c5bf228f16942f5461f8f76187a89acbb1175a12ec5d442af86160abc6fa512f97362d3c5d6512d97622eb42608a789faf093c7eb5127808e18223e7c2512389182601687cf042110ee21d8608a24b42ac0b85123849a416a7e4c25b121d3dde2ce82109d53166c88a4e77805e287c8ed87d898e731cc5984c718f2e1e3c5f8c6b51d5129a65f88b2d17f20d046384a5f94d2297a442c7bb110931de3de8e77236d31ce639834117f92fc663b834d066e2fc263bcb09066a2c925fac17902ee31da55dc7bb03ea468a52fca5f15752ca67bb824f1f912c465fa8b11066a2ca24edc1fb03e62b124adc1fb03e6256a4dfc9bf13b544760bc850f0e7d32063de8386937f320417c89be9bb30d7c3cb878f1bb144668f8918ca1c31eec8d14bf383f61efc2ad90e123612c9e5f98b27066a2c3a32bc7bd0cad444e3568710a21b1ab4389510b8f7a195c8d291b497eb0d3419b8bf497e70d3419b8bf299fb093c67e4eb9a2de3ae48a551058f7a196a881cc0709822a2a87fc39507260fc2534ca5f03e607b45344c8399060ce41a88b269907320c19b8b5c93b7276c4b04b0d8f6e12ec58686e2a1f70a5c2c490aa8627245c0e28312955b05e4556421d809a087287bc1cf0abd43ae19e833f1669433e30e92589a13080c68450bf83f6156a06dc0db0ab10ef602683bc80eb00dc03a50b782161242859c7970f1e470a6bdc483037932064df82ef1291276e4ed82ed13951e963d287a30f3a0b8c0f38d7b190142c619e8c709af71e943d1810d1af5429e3dc8382a13f2cc46398345193d4266062806088e311c42594a5f83f607bc0fa8a5e9e1b311c620850d187d3c2e4c68efa9e13171c1e14f05818a051c0304efba4ba499272bc1350266317a4d6c99f1cad253e4a7909f188a0be44a3494f935a276c17b894e96570ccc1a4834b16552aee55d81e916613be64f489e50976278277ac6b310293bb6047808d03cd3ba6088831905253b7630582469db7025c0f34ed787320e4c2484ecb8a421402406c71d0a2205e44064ec98266471a4dfc94f05e226fa762c5bf0bd53b0e0f6834907050a3617d828c9adf0bd46b7480d833e203487b4ebf85e631126ecc6b51bb12c165828b03066e2f72582c34906662c1275cc189048d33ee3d8851319f53aa629b876c92170be4928869512153a9e317876c9d4700f40964e9d8c0218ca747c20704160b7267dc1e90aae22ec45c87ff21fa33ec0ab48518b7e17a2325ca7f068a05dc42846478c96191a611cb1106a2308a741c357160d264e1cc8395132a343c4c94e81824a311273ec4b3095e05241e3499f87320e54257499d84160e64347858c9287250c4a2858c933726744cf858c933326644cd858c9cbf04fc17f9142851b0a348e74e57a15e12d272ac35d0edd38e604a82469c5f1c740bc874b101a067a482c34f05f22342377c90511b61a543774e2d86a22c3a295c52b2359091618b82449c231edc2ad4e0f851643c26fac14b05c51d3e905874e9be3144c91b835722b937a68b8855883e307d40f88a2e9bcb1edc5ea4bc3897a2f0a377c7490efe1bba6f1c8db0e9d376e0e6850496af144c1a88b569bb314ec3b8465583ea19526ddc28b14dd36e61458a6f03ae0b8a6d3c347169d36863df912c9207236c4814d938f76156a0cdc1e90336055a6c3c4db0a5e157a6c2c105029919563dd86550ab51fe63fc81568d6f1adc1d585b09af704440f34d6f86922d5a1dec5bd0779354601684f500921f3a6a2c14b05c134f601a82109a43006c03a4d17805a00c478d4d098a5a465a683c35d0ee5036e85880da9a0b16f46c34d0382223202680c1ed19ff0d4446848a99152215a67ec03125e2141e960820e88f71c342f7436986d2141a0dfd0df07f9056e23d90d282b3056c0df815899f707140cf41a38a2648dc88081a28e2b1ec438a4cf98a72109a67ac71109d133ae1f4845c99cb016c1164b8995062e841768b88982f023c60b4cdf8a4e1db266ac18d065d333e02f822a99831aa41b54cb38b7613cc85385d698271ee40f98c1286d306340c18368992b017425383c899030c6414c4c6d83ea130409987b725013166290846f092131363d686950ddd312e3618133217d309e3db81f50982156a27ec01109f930761798b64982f06ac05a4b49807a2d225a7c1fb169d2bae0098aea982749a494a838297ef0c741244b6382120a5a5adc10502592d5e8bd90e110c12d3e3df91f110c111ae26c846a96971b9c84c4b49836a04b401080b4901307a4404410f821e11ca1eec3dd00aa))) (q (q (ReplayFast.packedGroup 6 0x4448654e0f86a23d0a595cf4316564b1a3afc2fd1c1d1d563af87550f511c5657c8715172146d60f7850f1bd1458e28981ef22c536762e586cb1b392e0617982e91701378e29091b499ff144c67f83511bc6215a300c6010c061ea2984c2f716f14c1e15482a720b94c16366927ca6071f0438b4115822a434a238c6cb08e14bfe3ce878f0e2d2f0e35186a90b192d2e5a5909681930dec064809903cd2efe5e18bbea5e706d475152ef8b2a16ec56a52ed923a43c295fc1410d961354259455983de143c2ac5209a2224aca708c1f91c21480e09f8ce49beb1b5c6fa51f58b22287a8e0c52f0f8a157a875c1531bd9204633a85ee8207040c4084fcb8cf61a2a7bfc437078d3d3636691c089f707bc2879121240613ea487c90f041d3d0e95f8b2b21d62c8a781c54d23e90a6e344829a9ac316846b04eff8b462a82403c3730266201a76dc7b302f2144444e433fa1f643a2189c33f0625090e12180951db536166c281e69dab09347a64ebd8afa15d42f44ea18b0215e42f44e7b84124822728c2f506961a541564e099e863f2c1278f7e9bc30dec6dac27908ae09da6bfc2ed152134fe2dd85d69a0b0ddc1bc82b1052517b638085ec8c4317dc31047d38a9a153c1e7818a844f089c3e9841b1cf521062a4854f01da0fb476a463b92421242113cd7f0062089c6828f030b42210431d8ebc9083341478185a11afe021401882270a92153c10787d3104639ec3f6800f014a03544204d058fa6123c73d48418cea0f8422e47d38772089e1138d7f1bc2003a113ce090fa634fc1138e7b0b4600d442084211dfe09641d08e5110da1f9c68280f11bb2019c14e814f169134160208047239225546da47d38a9e3414750854d0fa5341642092ed2392012c02282271cf6168c959886310ca20f43e88d050bae098432980f504f54bb61f685490a9e37846bf80ed1dab19d422e4de19082169c12d824f04ae3bfc6f08e510ece19a42ff4227883635fc12d822690832104704cde104a2093c76a48419e064bb4979804b25de169430385a10cd6234439c84211afe106473d8841053a0a947048317106609fc97ec57f25ef11442f5484190822a6455052f58b42204c8ae52efa5da3bfc12d92eea5e7174c00792ef9afe02440da80f1242d4bb6728825704b23b566bf84211dfd23462d2866b0c65210633e867b1c1227ec76a47498f6618643a4909e8ddf1ecc17a88d110b21bbc42b474f8f621d3a38fc67b08d90c4e17582830e3e1a541898841110d0c4e423884d062548a628981ef24514bae36584ae8d4b1abc352858ca14f0dec32687a88317170c1e141878316061a463c74b118e429a974c18d0e6a0caa0c3c187004d3b2e2018eca8c87190c76251e3a3c60e0a8e9c18d23a51cb639687310b194b9e2d0874505564572972d0fb24b94b8e2cf8aa0a5a7167c8c852d1904a46e2967c5470a8615042658cd0999f09a466740038a8e150c00151f7806647dc94f46638cc61ea2966c5470a86022c2fe83fe91574a8445592b4a5931f1c365870ea58b4aec73752c3a58603a248dd29b10de246a001c87310de21f443183f9000603a2961cc0f09854a7e2a38543253d4b0623e8d72a32303a48c892bb8cf6150c2a284669127150c2a2867b256a224c23352b58a86150495a52a78a86151433d92a707494ad63a08514a54f464423352a5914621d2950c5470a8617d41fb529b8a8e151494d529f810a0fe2455d0b911554a660e784b0a52f01241db406b80d6450a94ac5f507f900ae0158064a52716ec023886325fa4a4641e923c9b4307ec6d0528786f21b343d445cf80be173a940c35f0ee949ee2f085dd0b19173e2e783c6a4ef1b4c25a523b863e48ea938c68905291a2e2d092a08d0f1a2c34387a8a4df171411650cf83ee1ee48678386834307ac1ac80a1034149b6395832ea4d307dc1a78c5ca43707ac90d4e2b89c249f2713ce2b1c4e079a932c7bf2231498642e88bf24e149762d285e6a4b743f442b837ea4b31ef488cc1fb2231494e36486c70b191d263c08748a34307dc8d0519383ee02ec3de86372325470617f91c0a4971b2c266870ea36717946df51a1a366037a640d1a119011b8e2ef924a84971edc17a824b0dc5492e2f190eea4831f043b651f187ae47c2917c2f9231948ae3518800a4431b2c25a521387863c24908c5cb0f51482e4ab85e689cb1f24272855ea413081c13a51eda3da0b8a900c45323fb115413f461d8c3a0e028fdd1f917c22fe41a58c0ca3f347e4618834f188d47e61a38355192143ee2b9857d0c652f76105813b027e43ea3ebcbdd0fae2fa28f8c05500ed37f61a587b31bfa49428f2c6030c65476e35a8774a3b31aac40051d18bc2177487751c98086012a84fc7bd23920e023f5c7bb0fd52bd62df930486730ce457a4b8f95ee2e941a28b8e9907320c84f51cb8f761ec465051c58b2a2a82754c6151d51361e1018d86a38700bc4ef51bf805a1f628dcc59d08b50a36368828c8a571ca42954d458dae3512667c5cf199d17c61ae85f0a36f12ec94351b5a44a48828a5c64f0c8609e2442c8851b25237621c88dc8cc319848a551afa3b644227ebc7b70aad2ca67a08b289f8f16fc2d485ea9e87096c1288f429e8309647a04f959fae3e527a0c25b04a23d025dfcbd1177e12fc54046518b7e19427bacf75049e) (ReplayFast.packedGroup 6 0x6e4012812d12fe0b94198850b070225cc0f6925b0a630e5c1cc917712ea273c8e989fc870325fc198850b072e0e641c0922312da07b41bf885d101645dc4ba89bd23a627121c0c97f0662142c42588471016215443089a30a6225d44be87b30701268e198850b0ec6361c2918977140e25d60f68179033d14c6198897f0a4a27f450689c52446211c42a88611a02281c298897492531c743d9874a914f256425e8a068a4b0e5c1cc91d30a4a0d9234bc5890af2161c2c0889713fa281438e8dfc898f030414e84b90b12009429c84c7052e1a5c501930506d51a5e14e86970ed20daa34bc589053a009414c8317061e0e4c1cb83990d2e229c24a90831f163f4411c906e914f0e4c1ca839720f63e1c83382391f9d1a5e1c98395072e1a5c2d082a9203e3d747d89017010a2a8412785fd257a218a34bc49505520e4c1cb839920463d847da90190473021412785fd0472439495944c781820e541cc84c7091a1a5c15489288d2f0e541cc8ffd092a3fda263c5370182280c2c38581114e15e42c48897091a45f44e18393072a0e64502897f05ce3f947ee8f511fbe3f8434b84c7154125a607a913092533f7c24a8fe0914f030414e814f1137009400b889a89c714e44b940c18a1612e42c485790b0e0e4c2c0848d0372030422c82b5057604942718897114e280c25589291eae3fd4970825b0a6e23448024929891a12e40dc850b0182116415d84e30b0e160409285790b12225c4538a0309560ad41c983991bb23d547f880310cf61a2c12d8ff30ed71dac46848a7898214b44ff44e3837212e428580c108b2049415d82b509c515ae296897689c7376425c9317072a0e646878393137e3f7222cc025002e04b44cb89b281830cc42c480250046005c1cb839913460ad4142896b052e0a645ee91d3136a25a40bc854507260e541cc89af08b2138c038892903d603040cf88050ad61f6c24c88a720c925a61b7897e914f0e541cc89691f0115ae4538545092a12742b544e382f2138c4db89b192fe1efc8da445989720e4c1ca816905fe0fc46228ea1097611644db49a39bb20e4c1ca83991fe212547f74997872a0e6498c489d814222724b4c0a125c110be01a85a3085d20a612d8f62885f20a4217489b837204b23a7c66f04fd19fe2d18d3c8a57167c73644f78d9a0b72193c181064d0976153825c88931fa485c8266818302ec06089b1258e268a1b8ce0f165509961c983990a6212420bac37106624d1c2c480250af2161c2c0839702ea099429a835d0a5614f414c89911332265c4bf8ff9053e2d3a132c393072e14e40da84270af2161c52e417586e24d1c99c802307260e5c1cc81750a6e12443b38aa3084d05d62c4857907260e6413284910d261ae498f89a10b1215e42c3858113320cc44b481ef07260e5c1cc85130f6248a43a790712116421471785570cfe2aa423688b921fa05d2132c331267216240128579002e148429682650d7204b40b4844912d626ec4da89b70f624474880889a889316240128393072e1124154829f2002422483a829925660c3c18b8863268a3f52224c589004a0e4c1cb890720360a64959830f062e218c85e844884cb14b4290850b06620ee42468399072641b41cb906b0db24ce4012801720ea19ec0968169203612ac15489af12d626d44db868b00e2179427b8031125209944dc49079fc60a948174449a04a44cc7db4371a68e16242bc83931ffe40ec959886310da222c41283710892241c35c931f091a0e648278397209a009482b842f26363fa486a8500920f0e648278397209a4c2c29b934b20ad11261cc904f072e413499c801f002e14e482b842f023e3fa48a8890725190dc61c9839920ba0dc429c849086e30e4c81d825d2672009400b82a906e24032060c0b9018224a422489b09fff4d1c4c8902712d23fee1a4897e9ff30e5c1cc8fff1ff613b47fc5027a68e4ce400f8393002e0e5c813934920d64acc436882504ba0a9c15582a1204a42249a68ff8a04f4ce400f8393002e0e6483692b310da209412e82a705560a84813908f1ff64d360b4890722a212349465349a68e14e48659349269713b44cb5349a672007c1c9801720e24acc436882504ba0a9c15090291ffe241c0b4928d22a14d1e99c80f5024a45429a2d0bd22654ce699c8982a68721643ff88b4a6831234213459b8b360e8299fc6390c6e27dc4d5d2c713554cf63ca878b0e2544363e0910ca67725c453589f8a6730e541c983f1266f19d43c4533589da364210ec5bd04394cce4e68d0f14094c7e3e484d90a5a3424991531ba6364c7c4be53318c3218dc32d5325898212f44fb932513d94cbe1ca83990a8215142a389f312a627b42689318a65b05e48da532b872a0e6409981352653271c68789fea64f4c9c50887bb14294c9e3da87b7141d4c962669316a62b16242bc839307324c54248531fa63e284a991c0250726005c1cc84910d6204b2990c78b0a014c7e2878a0c930b261478b531d897a24f26acc39707323562870c63721c10d1650389d1068a38ba98dd31b0a22144c503531b92ee14344ba5319828212c298bc6cb133d4c5609486b8a627124435a812ca623080c272530f8f8a361a986c6ab1dad4c2e1cb83990e52149c28045298a52432a963c64f072a0e5c068843ca197060c912477781a21dda7a1ca23123a)) (q (ReplayFast.packedGroup 6 0xd2c9138928833f02dc1cc83930972124434985890af2161c2c088970982280c99186ab0d62432c50289b313fa143434b897e8273257425f8a1081ff12ec25e896081bf27cc992895281830d4476d40b7883e02dc22780ff01be12f405b852d0a8a124c06082811df225448be85370a7214844e089eb12de278c1b981390f6205e40f7844308ae15644ee82331259037e29689e5089e02de2968237033e02dc06f89e4864f0d444bf40df8a5a08dc0cf80b708a210fc49a89f3092e14b41c080bb08b216242bc85870b0248744cc40b78a5a03fc06082810a1612e41c98395016e0fc4228843f00c60ecc0fc918f117a230c3f9885f01be02ec29b8539267625fa05bc7bb097a15142498ef912a245f429b85390a4227044f5896f13c60dcc362923703de1c7445b8383016e231211bc52d01fe15140608281141e12ec25e8a1512be279c29b85390a4245f450b8979141227240bc8373027207bc228843f246e24dc4fa8233a2e622da0cfc52d0ba608dc236849b11d6236c20e84990a5a26a406082810b1215e401185870b022664123849d165208cc509819f1d720d044e8423386b208cc4bb832713a11276285839707320cc429b8a130c3248d43a68a0723a6274224dc4590cba12663d784978a6e284a236c52d046e03fc2bc858108da4bdc49a446d92fe1ef41b792c713e611642e9854509720e5c1cc80d503ee2fec05d845d0cba464c17283ed11e223a40a9885312ba10d48cf91310936127486187db0e3613e42848a0688b318dc31c89f3258e26a211bc5d301fe0304140850b046e0ecc0fc918f116e2b3431c878308da1164963853912e111b628587eb0c7202dc22c92c70a4227ba22cc9a7087e269205bc6350f0e1e042a2850b072a0e5c0bc84fb09321f6c05b843d0a6e27e4430897e876712f425d8545124a24b449c917d0a6e14e4290892b1276249c49983730d8a1c741c1843f125d0e0e3dd8637076508de2bc858125ed03fe25c8987262e265c07f852d046e14c426083818a7225da11bc53912f503fe1ca84b9133e1e741cb83990962077c21e81d70f2a14241c083730d76265c98b85370a5a03fc1c1844f264e08dc5088a0b1432285499f85410e3a0ece1d988c8846f07a41ca8397087a0dcc26082f1140e27cc5078a130a8618dc38e88c510aa08da1c1c9e5098227a207fc95d12c225644a9932f12ca25443db871d089e15644af925f116d03061c180c109c6030407f85390a6e25f207fc0c10a5a11b422c853901fd11b629c931d12ed1166285853912ee47844bf419f8a7a25da07fc97f069604944b540c18a5a03fc0cf80c1097612fc4ae8395073214dc5098459091a04944db869520aa12548244459897616242bc85870b020d644cc419f81fe0e0c25c85890af2161c2c0852d13fe130444b85370a4228144fe819f140a07bc0c88125101a11621d9c8bf0ab1067e1ac899481ff14b41c1850b072e0e6429980ff13fe27f40f791d30a46273c3258a0481ff14cc0608395073225b407f8847033e0ecc24a82ab091a3e1a1d9c2ab091a3e2a0cfc39307320ecc24a819f1ef90ece1c983951ef6067e9708103869a25fa07fc393072a0e5c1cc80ff0206067c0c99069092a418a0cfc3970732067c24a82ab091a420a0cfc395072e0aac246907a8207040c246849507260e540cf90670556095c0188fca833f0214019839f10c642e41fe856304ae3fec96b410387260e541cc848d020641fc83282ab0327095c9704103832607bc2a2849b093a040c3d8835706b24b840428393073239ac83780310e7a3584345881b0ada42e430d83fe82070e4c1cc810320de0aac01885a10bb63582081c0850a8a0e241cc8033073e218c43490b9119a0ff41fc85630ada0ecc21686990f9a3b8c08140ff872a0e642928085113600cc1cf886310d242e444588cd07fa4a542b1856d0bf217ec07f841d20a503fe0f785450a16125424b846d1c7e03fc0cf8805091a231482487b10d31226e1c983950732226a4b6c521140d226e81c8495206d211e1ca83991eda12547b745338706142c29b853312fe211c502886186a21efc0f781791bd1211e25e91e106a20d244b287ab824a26ea299c179142625fc0f683510a66202c0cf456b90c63bfa299c85d14d514961ca83970732410c24a904a870712e41ca83991a1e267c2589317132e1aec09789bf07020b244238855070614944bd897f1a0214dc50c452589724c5c1ca839909620e5c4cf81d70f2a1424505899712c21aec09783810592212c45f85250a662842292c1f50a7649cc50c4383872a0e6468784b9262e265c4df838309821494298c5391279149625c8395073212c44cf86bb025e0e04164884710aa07bc11b43838a5a12e44cf86bb072a0e646879317132e12c44df812f07020b24423885512ba14e44bb81e9046f08dc4bf438189720e541cc8997262e343c4a489cb098214b44e340c18972030414e8381132e226a1c0c38103720e0c4b984bb0ad50e0e06083830701131e7df824f1ed50e0e14e80170372009409683310a1625fc17a87b903da0e0c42c885d108a202c72889750a6212ec4d1852514190e06060829d0662142c0128017072e0e6426382e5037204b44bf838105fe25ec3d5885d101645dc4ba89d323a6282a3d5c8611a023b0c5088a190f56361a1c0c29d002e) (q (ReplayFast.packedGroup 6 0xe4c1cb8537023e485c3a7842682ab037c0818131261e279406f8131024a040c98580b7135e278c08f896f0a1e35bc4bf413983f6092a081c4df00e24ce206fc493026204e40ba80df128e1ad40b9895d020604c41c983990a6e124422884e8820724f449281030b1215e42c3858102a9040e05b930b12b224f42c485790b0e160412f8103128505ce06f8139128e04c435a8393073214bc0b9849081bf07143ff885901be25fc3dc836c838b02dc09a80df116a25fa0d1c45509d105d609c8129128e253c098812902ea26dc132853482eb04d405b928482730a7409c817512ba253c4bf80b70b1215e42c385811b4e250a0bac175027204c40b9853482eb0a740128017025905ce26b895082ab02844a14139826a0bdc05b897f0f7207cc90382f7238d04c609889a102e604c44dd8a19027225940aa80b712fe1ee40f983470db504e60b98131143226ec05b897f05ea04e499c817502d20d1c08f836b201904e626f89ea826316242bc81730d72009400b81a312fe253c09c8131188a251c0f9890510b221743ff88bf051226dc0e2812c84cb135c4d741c5816e099426581c513650a2605b917b0a1a2d5c4da852912d504c60b981a312fe04e44a783270af2162435c80b702622584928885910ba1ffc45f82ad12f60a242948a11141614348bd42ad804a005c0c8812c851302dc4bd82650996280c0e2c135116904c63d980b70262071430e8c4c838b16242bc85870b020e541cc86c10d86225c687894882631a543d980b707120e4c92881f31216216442a86ef0efe1af435f86c30ffe211442686171d5222d415681c5026209442b88315107e0a2209cc7b3016e16242bc85870b0226444a2899b0272242a0d1c17303460c9e4bf834b069e26420d1c97f02e616242bc86b9064e00941cb83990346474c294829906ca0d147bc852107260e640b68490868b02dc4db896b0a26455a0d1c1730346047c98d41a3816e455c50889b7140e068c17a86951252240c626432787260e6426d852d092105ce092817285e31ec493092688593133c4cb41a3872a0e6436086c3265105ce0b982c9034604a44bb42c988aa0b2426b915126710b260d1812912dd02e649c89f7017226aa0d1c1730346284c22689ea834705cc0d1895d14224cac05b897f05f24d0c141c2f91a01068e0c88023002e068c22a80b4834715e42c381a308a618ca0d1c393072e14b4213417382e6068c05b85130f6207bc2ab88c310be29ac4bf4237825225ea0d1c12912cd05ce4b28155143207d405b8c2711761ffc06f815682ab0e541cc813502664cca09cc6c10d86264a06fc2f912fd02de0128393002e0e541cb8399097202dc06f8d0f133e12c498b89970f1a1e540e7855f0a0212440aa812d053a1ad416082bf263604e44df900f203a168c4bf834f25ad04e609c84b901be265c98b8965098228620aac4b9016e037c98b8129262a12e406f8997262e0e541cc8d0f016e16240128393052e12442f88693152e12e41ca839901be12c44cf812f0d764c5c6878173139631144e9828302aa0b220b9c13909720e541cc80df0962265c0978d0f098225244a3894b0506245c0aac8491086221c199897e827312e41ca839901be12c40e780b7133e1e342af812f132e4c5c6878589004a15e42c383930b02005c4ae8a11138e0bc42488693105a04e450986b5025a26dc2f889d10506245c4248843110e0cec4cc4139816e0e641c984b901be265c1ca84b1039e267c3c6855f12ba4c5c50884911a1e20b434983970f2a14040eb85890af21ce43d6931526361ae44bb82c103d20cac1a240ff8f92157a06fc0ff01be04e44c540ff82aa03fc06f80b7097216242bc8587072616041cc84bb02e625ec2488125188a1ae46ac8a0b03460d4c4cd41a382f226c20b9c0ff12ce05cc193897f0692068c3d580de82e702dc25c8393073205cc0d184910d2608dc4f58173016e0e641c984b909221a4c11b850f02f21cfc87e88b9034607bc890844f142d08de28781ef0f6238ba0d1c0b709724c320b9c1a302e61efc4bf41a3816e12e476b417383461aac0b941a3824a037a0b9c69301be02dc0d181730a26263a0d1c1ef016e0e4c1cb8a0d136a068c6f88233813e477a0b9c693072e0e648e992250a021f8c0b9871b22fa1cfc402880b109a24543a589bb13aa48c44e6415581fe037c05b84b907260e5c1cc897309221a4c09289b3027227fc0f781550d56281428987b106ae38bc4fe91d3139e1f8c325917d0506270a0aac0ff12e6037c09c89ff03de0e6425c80b7072604944d984910b1215e450186b90f6e35644fe81790a1e37a41a9899482730e6425c80b70726049424885890af2080c27291c10d7103fe08f80df816e12e407f80df13fe04e429a9279262904e605b84b901fe037c4bf85870b0215e42c48897004a0e4c00b8397073225cc2489323025a280c35a82bf05820ae417c8a0506a2401c8048fdb201e10bc80540df816e12e406f93230272055425f819f889a27a20aac44d12a1037e05b84b901be04e429a931481bf25fc05b84b907260e642488a5102521aac4ae89b7142604d40f9925105e6279442c87ff02aa018c87f8451089e10fc2e98935141e2fec06f40ff816e12e41c983990aa21244349819f097a03fc99186ab0d62432c4b28947114e14343d8897f03f6) (ReplayFast.packedGroup 6 0x1f861d3838d0a961d0441f8db10b7a11fc768867b197a22a453184111bba1cec2fb87e0907f0e9c2a4854d0a9620fc6718ce90a1e242c5a9811f15bd20fe1d385490a9620fc65e84bd0a1e2b2c08f8b42922b153448a84bb196924562a48cc2922715342a788cf8b860f541e1481f8836363a28dc54d0a9637fc7058eb287cb15342a58e131c163b82053c04b014e165c28587990f220f9428d8e5d121210843b6451b8096165c05383e5007a142c3cc879108421db44848e5b0a36106c71e451b8e82438c01a91dd101a21b4434829d054a393441288af1be605b423c820f050a392412881911b96146c53188ce87cb1084198850b1226106c1f2420d855608321f2c3e51d1a3c44871825910da209429843e585564774743820d84b20834410881f119a237c34f856d223d029e1f2891500960e9c3c885490a9a1e7c00784870e1e35e477d86e5023e02f405343e587ca003c6b243e58096165c871803510da20941f2820e922b003c6c743e5801e0f92489c7450dc1242e25e8cb4920b0fa4274433f8cd60cfa481c04b23924a4c50f427784ea09da453c60711a10f9628588a7084e0f946c548ed9c0212546fd48eb82da1c3418648e98e821d1472d48cf89da391236fc7990f221b7a39dc73b119e298c23048cf84b616da39dcd8b1aea0944276873a912f225c77948c99c9a0aac77948b589021224454ceb709da3b42453c00f1101226e00c8076912f0a9470148899cea380c768842f1d6d04d609a9282910f07d417b8b0c90c315342a584ed1111216633d867d1ce227ec6fc46638a6e1aac8ac462d8cda198a313c6270c5a15e2424c54b18e21ab43e087290eda1ea4423c6290c621aea422c0372419021e25e80869087328c25e8abe907f0e9c661483982124bca41bc59f0e822a641d246cf8d9e0514258482f8b4e1c0c211480d8dca438c4348865119a1f4448947ff963e144462b47f7814247aa3edcf6b054a3d423e6c4e1095511b60bc846c8f8b492c3c5890c8cbb1eec32e41a1a1fa06823dec5a50c651ee602e88ce8f5f02848e647ab9186217c9174787842a17342e291c88f07033c013477f869a47823a6c5370ee91d2e2a582270e7b14345d5472d82f245d44548d008e3701540f546ef83f2453a367c4af131a1b3c14b46e38b0617142e18061004d1b6e3ce878f0e211b1628f84cb0abe073c91f46c38b8e484200bc01717851a9600b86a48d83005c3964187802e061a0bec01702f91afe00b86e28d7b005c8e846bb802e494a35cc01723ad1a5e00b91248c8f005c3234695802e4a3a345c0172485195600b90208c3b005c614461b802e2a9a30bc017241d17ee00b91688bf3005c47645e5802e446a2c6c01721dd162600b90ac8b0f005c8554581802e42ba013c017004d15e600b858c8ae309846da45598a1e20e2269c5e50d96134c6df45358e52337a299c5a715e914c601a90da88e31334238452f8f7e42fa09ec0311ac101ae09e806a8a531b1c91545258f7e472a291c091247513ee0848d0489f3005c1ca917e89cf0dcc62544e583de37a206dc1f901b50bae1758ec889c70d5c67d44d78c6e1952267c2ed1825127617b8c6c89371b348ec44998d560c3224bc261147d11b6288923888b3256c4ec81f512990e561ca845113010ece35892c887331eec31b87f723fd0e561ca827e872f0e9c2134395889e26021c9c6b525010e269368360870702ec8d0438188a609fa1b6c20b040e08240eb81d923d90d9631b9104868b18dc0fd9186864f41841528fea8593192413a42ad83d2144c325428983f618dc0b9426584d209e212fce5301da4364028804f1231092e6618b3d0a2232da11bc5bb0b2e1762119c79d0f1e1c3a0f6c6c90ba107ae01d8076838b144c41a419f802e1cbc399927a82eb07bc0f681eb148105ce3de8b4482b307cc64088b482ab03d413f4103a05a09447db4023889e09fa00fc7c71a9d005e08181550046007c00b815912a201dc270933882b3113c011815909ce375c99c415982aa2502081c98302aa040c4a041559306055407a814f22a2260c0aac02309ba4ce2098c7c12225037e3cb877081bb1f1c13e40b98e560d6c29b882e816f1b3417040258f2a1dc2011c97f004616242bc85870b02009406e899a804b008c09880b7004a284205bc1550046037c05c80b681bf008c0aa89390176037c05b8a1081bf008c0cf4025804a135c4f440b786de008c06f896102624c2c50580b7072a0e643df8b4f137e253c687812914062ab44bd41558046115450880230b1215e42c385811336008c06f896103ea02dc4bf87bf217e03748aa40df92fe008c2c485790b0e16044cd80b7004604c49878a110f7e42fc461885f03f6317406ec023068e0d3411b8c448047008c06e82c9130d03761ca839901ba343c06f898b0f6e02dc4bf89bf2231037606f898b004604c42c485790b0e160444b815502b24ce42748a0103ea1edc61388bd0fe6239c1c983970a6e114421f893113da02ec06e823324d505662c38581004615e42c4889701be262c09880b707260e640318c2711761ffc41b853709221ad40ac82f7136505560aa801f002e113c96a415581be4ce422784e881bf008c09887c50a5e037c01284d713c10096297930f004a0e4c00b83990a6a4c4a06fc3950732132c94c855e8047037c0aa81310046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143456545b7803e1e7c0f182e10f2215242a6814f1df61c4c93e86b10a9215342a58f0d05d2318425e8c5e8a37062c00f879f03c60b842db85ed24fa146c2f745b78316013474d801f0f3e078c17087910bda1c4c77982a90b42477473a85b70cd64b92310c01f03ca078c0ea81dd1c4e17b6247882d0b6b39d470184658b460a7c8ee418b8b8a01a485a40fb94f20bcc5cd40698b4e16d2021c7d31cba0a8470b401f8316007c03480430f2215242a6879f08ca17b4387800f0c4244d4007804308ca01a428587990f22225c4648d7901f606d43b680a68c43142c3cc87910a9215342a58c451e1a30f46208c3f0ee212ec2878d79036a2c622f6c04308ca171403490b50b6b142c2bb85a90c75119610a84652391146e28587990f223a9a232c5a70e0645aa00fc465003e146c39c8129014d146e1d380690a160afc15d863b0a3615fc03c800f0842220200fc4650e7201a428587910f3e1ac438785b5074e007c2f1863b05761614319851a8b6b010c03487910d621e7c38785c508ca142c2da863b057615dc28d86690bd516d602180690f221ac43cf870f0b8a11941038799075617ac15d82b108fe146c348862688cb0aec232456f8b8a17aa2b3ccc312162b2a232c5670a161b7c03487990a9207742a582bf024a04a415888f3065611942b785b51de639d4701917107c916d62a4854d190612f45a98337193515be094850b0dbe0e9c05345678a161b7c0348e4d057e0ac472e8df30b420f9447e886b21c620fc71e451b8a1623a437042a3808a354a13cca67080d01a6034818b88a2008a03cc66b21d101a60218a55090e01a40c5804b0b2a438c43287d1008a15242a6816d0de213a2034c18b0096010c10a806900f23a346948049009609e414e82a5055637e40078e3d02da20e46b24279805a01142a4854d0fb2452441186d90fca0a8c274418b8cea11ea03cc2150f4e1e643c887870bda4722026c54d0a9e062a021c0430096013403c82358e0620420ceced10832106c2048ef11af23adc2fa91b921be099a021c0790ba6123c0078597008a013428587990f2215240ee854f0b6a010c87188650fa2175c3298235033a1dcc053928d08b908d6285842714c622a20cec1b50f4607942b3827504f1010e03c804d00861b6424784890a92153489a8e748087174c247800f008615242a5823708c2235c43592b31aca06d405386ab017b02f465d404d80f20e9c026804b033a08d436c86ab0a3608dc46b886b2566003c4848d648a3701e411a86d9009a06741d384618096165c11b88d711a621ac46f92b31c7a11842da8e8688c309643a390c50c42146a11ac23508c2013403c85b5089e1e643c8850b0ee612242a4854d0a9615bc3868bbd16da2f245e38bcb09761864778470d8a921534288850d16fa2bf45b7811f06aa2efc726456f8a9a12042a4854b17a62f145e68b7517b212ec45a840f0e75118615f8078846b01e411a804d00f2113c22883a70a161e8c0f2827d023e09d453191530b6a109a026c3e908c210841f6870d009a4acc431888b10de118403c8481057e1c0c207871f009215bc6d68db11b56125427683bb0ad2119a2b7d2b310c620f4944821d029e15ba38fcd3b1a2234dc13bc4950fa90136228807909020afc1d3850b0f461e640f287911b4639c473a804d0b7a12541dd887511224abc6fc87e3105e1dcc18b82768e1b11842288079057e1c0c1d389131d5a398c74d8da50e1a34b40b484a48e1b4acc43687e7006a011c03383b9029e09645a48e4288c301e424087030b4e0e9c28583d507da1c34227842714c622a4230871f0772398a454cd8b1aca355c3f0c25107711c7e230871f0fc212541dc8e708fc30ee473a471f8e3e3a1c6d187d525a221da38fd2b310c621bc2f487d50b664adc688470d88a219ac13f44a58a9215345df445f8a1618ec33c8ef30a5639d2053c5490a96092c252850f0a1a2d0a03cc079014e1c7c22f850b03c615343cf854b0e1a0b8c70582b111d61242386c50b0fc21244386816d06151f8633585a525fa24823e9c2a5055637ca38fc27f00f219ac053455382d201ea22fc41900f3029c2a6854f00f2117c4678eae88bf01e43c887990a161db405385a108be154c1d387d31d5a11fc24387411d2e3a6c33d89150d3223d447c90b91116237c3f08e9309da4a54006871e8fc3298c2088dd504a635a22a9c54d0a9e233c731445f80f2029c2a6854f08be1d044678eac88bf16848718869119a0e6c03c80a70a160f9422f87e109210f662a6854f07b2062a22fc54d0a9e27ec4678dfa87cb1684152916480f3029c2db80790aa61f841c6850b092218ec22f89fb0cf20f942de8dbd1b46365c01a82a5106d0f962d083e521c63a1c6fc82a50d3e23d440b85f50bee146e7348a631ba10f962d0886310d2205c466869f054a0f942fa85f70a36298c6e24553814e16dc1c6850b1b823c4474685bd1d52438c43187e10c7619e42a947e18a9215343f04079814e15242a680790fc31c340b6890480f316dc1c6850b0c7619e403c8ea90e82370474685bd21c6218c2a9c8170bea17dc2a940798a1616dc248845f1e223a1c1f285a100f116de1d387e108fe121c7708ef1092a22a420485b68fc3167424383a70f221e64285876d0fc23bcc23f8ee5092a22a427684091d9d22a62a6854b1959) (ReplayFast.packedGroup 6 0x7c70d8d1f1c6e00d4871886d104a08e46ae825d149e37ba12ec0070096165c00f8e1b21c621a44668e370a1615342a58e0b092238940b592e71c32090615a8838847727ec6f74239800e003a10dc3a7043613bc003879f003e1e44388804b0a921534243847f017e08e46228125033b3bec0ce4239800e1e7c00f87910e22121c23f800f009602fc11c82a9103d08e600f81e503c607540ee8e1f1aba3894713841110c2388a10dc0070f3e007c3c887110396012c68f8d4d05521b9c62281250a921534274821a843b121467a421b800e007c3c885490a9a1e7c38b8efb1a75072e003804b0436072c1d38045003e078c3cf802d0b2e087411c8215008e0b84033928b0fce3a3446c84891b3217b211cc3db239201249458e8c843b001c025821b008a240c50f91f5251221b437382408437072c1d380070096007c10d41cb800e012c00f821d090e072c10dce1b143e00bc944886d0476086a0e5c54900d2153410e84e9024a121c0e582390552001c10e84870396012c7468a1f005e4a24436824192c608ee3f38dec8473001c0258c450dce08be6ec8e8c843b001c02581cb0b2e01a4031801f03ca078c2a4854d03aa07742a58171017e3bec5718ae91c4e3bcc28682a90bb646fa0e5c06900c6001c00f81e30a9215340ea879f2392122410a817105c23bec3104069800e007c3c8879f1b6e1c42003c007090e0874003848900d23a3400f8e1b0552072c0348d29000e122474684791ce219ec2a4854d005a16841088821119a1a7436c8904839701a4694800709123a3423c8e71003e386c2a4854b023e049401682a925ea1ffc289850d163901a60e58007091201a400f85490a9e168c01a90e310da1f9c41291dd0a620a74154829f054e385c72e822f1a9a01246f68065029e035441c8d8f23723c443358cea845f078c3cf816b1072363c1278deb062e0e8c219421d800e05ac07a90cc8397001c23c8489003e15242a68e251c6e19ec2cf81cb053a087468f83ef02d613a436c82a521c60aac6f7886d10d2386441288cd1072147434c8d5d1c661ce486e88a71b9108760038489003e38dc2cf83a110d2233443687e7005e007c00384791c4a122471b867b00d2142c2a4822f0d32087426e874b175908be00380690db208762a4854d1bda053c48241cb800e122400f8e370b3e11e4712867b0396347c01783a1106e2e2c4348e330db223348ae8739067d072e0038489003e38dc23c8e250cf615242a683ef02d613a436c852a814f0fa42f74069800e0f64731801f1c3e168c8ee82a909123aba003c913000e0eec05383a7003e142c0f1854d0f3e152c74d8e6300d201040e58e0b092220b417080352566014c4368d2d0fce4b720e5c007014e0e9c731821d077501a600383bb045e01a414f8dfa80d308bc14e8007014e0e9c73181cb077601a400f850b03c615340ea879f0a96082c7058491105a1f8c34282e1061e4acc15385c510c621b47218579217a209418b85f31baa01fc0b8883921ba35a203fc5c5007208ac013826100fe08ea117c007014e0e9c6ec8e628397001c1dd80a7074e006c08481cb1cc608762328dfa839715342a783ca800f17a41dd80a7074e01a400f850b03c61e7c2a5854f0922001c0e58db11cea081c2e292b310c621b485c8825043a08e42bc84070d0a0064117423994c6377430287e11de1087673a850b0922222475b88b50fc61a146c885791bba181c18b8ef11c9a096412e41cb814e0eec1d381cb1ce200d4959886d0fce0fb48758d36839701a4053850b074e12441dd8007003e072c10385c503c61e7c10e82df0d0a15e43f1830f057215340ea849507da05c422784510472298c207840d0482054c53e42419a52352c68a8c1b1a1908e6187850b0a92152c1208127007a109c303862911e6054c6948d331a2a08e4686424183c6007c3cf82df021204b4120861b04f509060f281dd048202b404e421d814e142c1d384910776001c0e5882d232a087473884651c01087610e8df91a521c8c0a98049005a4bec44a421d806a4acc431886d11161f9c39190eb1a35072e1d3801f03c61e7c1708dad1b4620b495981cb1b2d001e28583a709220ebc00f81e30f3e0854170882d000e1f542db827711da39c4163821d25be20aa2dbc50b074e124400f879f03c60854170882d1cea380c16385b721c6218c41e821c8b6f0e9c2d18e74800f142c248886f10c6001c9598e74800f21bc43188751122007c3cf81e3042a0b8441683af0b6e23b46fc8e0121c60e7c2b280068b6f21dc3ee82c704390eee00f81e503c607540ee8e270b6e0eec6f786911b3617a428d8e248bd3029c00f8481124215fc3cf87910e2601a422785e88d23007c1dd8def03c61e7c16f85b7014e0e9c70d81dd03ca075471380690f22465468f844f005e0e7c431888b0e463894240871322c10eee2db801f014e0e9c70d81dd03ca078c0ea8e270a1615342a58e0b092238943f18495061e4acc431886f11160fb468f8049077615a423384ed1c46298c207840d1b92357460d8e328b6f007c05383d51c3d0f2e2e183ca831703d459740a7803e01340538e1f03ba07940f181d51c4e062c6cd879f05c21e444088713090220b47128def0a37125413b91f3255d029e0c5851b0b6e007c3cf80a724fa2042053c5490a96029c08f8ac3158a)) (q (ReplayFast.packedGroup 6 0x89c6ec804c808b072c0228d3b005a010c003822700d2168c20f841d01d235e48d78ef080d3001c113804d882e39d2022c045008f010c11c8dd91a51011602680bf00d2011403f8043000e089c15d82bf09163974746804725c101fe0218007044e15242a6854b188a22640a7847d023e12342458ee51d1a01fc9708495189e314458d80470f6e4cb2022c04d008600b499b804b008a1b948a4406980d207740dc867d0cf6085e003822708fa0ac470041dd80d2085c38183e103b9085e3c8879f1b6506e636c8043005a168410b40698db2010c0dc8703005a0f840ee85a100d2216410bc8130d3901a636c870303ba16840168043073e4b845c588690cfa19ec46686a10e72010c003822700d2085c1a783590a722c5a10bce4913f637ca034c00700d2089a0eec043045d06e63c8879f003e1c3a0c9c02d2291013600382270f221e7c0268193091a1c3a0cec19d1539013605f804d0ba6010c00382270a9a064c0dc86750a7214dc0ee883503aa310c58c81e58c6e1faa0eec0070a9215342a58caf196e2cf466184950e5a322a0eac301190e12f455b41b9808615242a6854f1876329c1808842833b010c2a4854d187a12f46204193808615242a68efb024a30f4085cc4109763112026c04d0472398c0858d690cea1baa085c043000e089c9708193049e096c7218dd51d5a181c3b540fd805a1c6205fc007044e010c2458dd91c35020e003841f044d01fe7468d4d2512258a021c043053a001c113853700d314e41b54043803e010c72e80fd008f001c113825904ae01a2021c007044e0aac23182ab0216010c6f980bf00fe0a7400382270a9e011c01c83dd02d20a1472181b70916357c71e8031073e218c43782771b3e014c6c040478556001c1138047091638f2023c2ab1a46470c431883d0b42010c6f9807f01060b141668d9f008e085c24b858e81070aac0858d23238621b43f38083029e01fc14e83028107010c6f9807f053a1e640ee819d0106367a0cec02d008e019a085c0431be6042403f829d000e089c025800f008a357c0db8ea30906122c0b48e4d1c7a348c37285912385020e16690c1010648b205fc0bf1dca0aac72440bf800e11f4113407f817e007c71b807f0556386203fc0bf008637bc084810b053a001c11381e30f3e01fc17082970b0a06743b58e32833b02fc00f8e37000e089c14e879f008637bc0f1807f05c248b418781cb03aa122c70d854b0a9a382c7128d9b033a37242d0810b0cf6153c1288c1b1aba20e420981711c460f741c785bd1c3d01fe05f810b0b8a06746e48007044e007c71b80431bde04242d0820b053a07940f1879103aa07743cf81b9061e072c3898e2700f21294719848b02e217dc70d805300fe00d497c41b9800e089c0dc8360833b02fc0218def053a078c3cf8317245a20cc170858506e9042e05f801f1c6e012c2c980450a9615340218def1c16389433d8391000e089c00782391aba386c0ce84131c66438c0858e228473001c2458226843b0084124410b8e42218a021c2810216010a10dc0110ff9042e0038227091a02fc08582a51c6d06760038425044d042e0038227037214dc24f4043803e010a05fc01f033a001c113810b05520a9c6e089631cba072c10d848b1d1a168c01a80e9077221b43f390eb1a9a02fc1d18dea8397001c2418226833b0a7c1548e1682170b943cf81e3042a0b8400f829f053a0aa41538e171cba48b418b8deb017e03f6003822709160ee474640bf800e089c128824f00d33c442128d8e803f001c2468226800f078c2a4854d0f3e007c00381cb00d202fc8e48489042a0b8407e810b05d20bdc6358c6f097a1882085c0bf003e078c24480690396053c0f285490a9a07540ee8bbf1c4d03f605f848f000e012c00f80fd09e2386a07ec01f0f3e078c00380bf239208541708489091e01a402586210dda31141608460817f067408580bf08f2121c003804b0b2e01148ee8e8d1ce21b9c33d80fd0bb1067608580bf090e001c0258597003e477470d410b800e003c0e5814f003e0a740858d5d1c6e0a941558def10723862085c1cb017e121c003804b0b2e011417b85d911ae21ac87182a91d1902fe03481cb029e142c2a4854d017e06740858491074e3bec10dc2a91de5042e00380bf033a0a7c14e800f0396053c00f89fb02163de49798d5a833b02fc00f850b043638dc24882a5047502fe00f8007009602fc285819d043638dc70d863b0cf214aa0cec01f000e012c05f8597008a142c0ce863b08be19e46cc80fd800e012c2cb88d711aa21ac46690e301fa3a320cec0690396053c2a4854d074e11fc0ce421b8396053c003801f0f2215242a6879f074e08740e5814f000e007c0f281e30f2215242a681d503ba1e7c38b8efb1c4d072e10d801f0f3e078c00381cb23920854170804b0b2e0114007848f090220b46ae8e1b1c4a37bc1c590e3085e1a0443182bd1c45086e00f879f03c6001c0e591c9042a0b84025804500d2123c244882d0b6a1bb410d8c45053e37e401a8ac08437072c2a4854b0d6a049447141cb8472086c0e580070a1615342a5800f04ba0a7415482a7053e35346c78e171cba382c41c816b09210976003804b0472086c3cf801f0f221c442cb85490a96477474686e7188a04940948a6d15c6143c57442398436001c02585970396) (ReplayFast.packedGroup 6 0x1dba2a9c7950f161c42077c6bb01dd153e2ca8ad48a9b1f042c6876c8a9718dc63b45498d621f7a29fc1870a09147635d8c7101dd141e360850089df00c428384ee89e3181c12244ef80623502273d2a50985132645184c2897f1e843c98712895b1b2c73e41bf8bea06fa252c217052d128e1b1812906cd00760ed801b003a006405c8849031d125e24b8f85049e3f3224bc25104b63d12232c6651d890f9e3068406864b0c94124418b87ce105c0c580f50cea117422993110bdd067e1bb819f009906e604281b888c70964230c2571f210396072804a88bf0d84113836a8867302c60184bb180d10b6289850d1675033e0c28026807716a41f3864300761024222843d019e01da215c33517e510961bc813f0095104e3d58c26882307f410943f58402031c02543ef88de3b2a1edc46f0a4249fa1ecc3171239016e27c827480af016c02b804a80db0144036804f03a90f2e33a8154878f069402543bb824e16021d8c09700950e8e2d285f923c90e8605d81f90fe6239c90c865c873f2acc5bb92a31889001e00387b8873b001c4224391800e1b0a1c7c0070c59097e003825e871b001c9384375800e2d6a064c00701910cfe003860085d3001c3aa42c7800e361215ec0072191090e00382428537001c14d42b9800e429a151c00711950a16003920a8507001c7764277800e484a12ec007233908ee00392868473001c86b422f800e255a113c0070959085e00386888427001c92741e9800e19520f3c0070c2d077600390f483ab001c48c41cb800e21e2087c0070b99042e0038910820b001c88b40ef800e179206dc00721a102fe0038f9c810f001c86c4083800e431a03fc007020901c600380ee809b001c3d4404b800e079a022c0070d0e043a021c007034a2d6a00fc0070f720f1a007c007040e1d443ad86290b9a15e2003c043008a007c0e583ed000e089c007841f1af1007e021801f009601142a4854d02d613a2025c0831af2003c0438044808f03d42a9401f808a011c0b480470f221e7c00f92ac808f4664022404380e2012c0238495000e089c23e807f008a0fb40268d75006612e402680450086001c11387910f3e123477280db0db21c4c5c581690cfa085c05f40db808615242a68efb024a042a043c67524a901fe420804480e3020c0258047092a001c113800f08fa35d2025c0710096013402184f080e301340228007044e153c1ee80831ad210747568a5b008646ba034c8252211011e02285490a9a077406d8047195e0fb400382270816001c113848d009612e43c885490a9a1e7c3878ecf0dca339a023c5490a9a01a45df81dd01b601a403880430a9a011c0928c3c80e30114025800f02d201c4376807e80e3388c2078d5c80d3077425c80450086001c2a6879f03aa049461e8071147201a462980872365075625c804500861e442a6879f03aa1c4c38b83ed0d6230f20f1c05323790756021854d03aa30cc17281e283ab12e40ea41e3800e20d20eec54d0a9e2ed206dc007044e153429f854b085a10ac0ee80db042614dc29c81e904761ec412e822f246e22dc461884d04ee2b7456b871d0472078c2a6879f05be0a041458a7f156909de0f781e30a9a14fc3cf854b098233840bc880718d60b7c140828b14fe31f212ecb510982299211dcced09822b7a117c2e50a9a48dc461885f1a0208bc55c423989462ac2117c54d098232620f4c00703c615242a6853f0f3e152c6738ad919ba33a45a6871d0f5a05e40f484e718d208bc16f82e5192e0dbc1418351118e215436e88c4845f07a42a68549000e0a04145864b18f5084e09280db808a018c0218007044e15242a68c45187a31443db889900e228e429c80db163602845f141dd808a010c2a4854d03ba049461e8c5100e228e4034844f18a5077625c80450086001c11387910a9215343cf81d5187a314429c85371636315491b88c310be07741f6871683bb010c2a682e51a0230ca0eac0450f221e7c358818b0e1d013611c804d1cea020c6b2804507d6007c7468043000e089c2a4854f0b42075422e840b083a194c7348e872212096c1ce910683ab03d402241b9a21203f60188830810f0b9441a8c32809b12e400f87910a9215343cf8087009a3bec38980bf01fa15240438bac833b15fc2bb85ea81fb0b94003854d106a075205fc0430339013600f8e8d017e1ba40268e1a817f12e400f80430f221e7c02687131d01021e05f814f010e007c7468859008606e426488a111ee03f20dcc01f1d1a011437283ed009502fe043801f09723a3442c804500861e442a4854d0f3e153c05f8c49199a2b4425f8cd90e261c3c17e83dd232a398c6d1821310ea233407ec5a10d3902fe043801f09723a3442c80450086001c11387910a921e7c2a583ed07ae012c3878e630b261b9405f8cf107ea102c73440bf871a1a7447a88fd102e22941d884c2810f007c25c80450f221e7c04383ed0e1d021e02283ed003e3a3442c80430a9a153c02585930dca1a7447b87d1054602fc07e808715a503f600f8e8d00961b9402285490a9a01a407a8a2080d30114031800700d102fe00f8e8d0dca01fe0218e8080d302ec377404d82d20112023c3ed008b011c0e58045003e010c0038227009a054c6ec806909163a32034c0450086376400382270b424a2c07e804909160f6a026c043000e))) (q (q (ReplayFast.packedGroup 6 0x11c44798914822312ac99e84bf0e1a3de413f8db50f8e1784369823b042e0e3414b823f02220cb2450c7c704fd05160a282f9124a2dea0a2c0f101f6249c5f08457095606747bc892110ea051414b80f391421114079492781f6115c25588df267a1bac3de91f9122524968968921a01a0aac8174919821a0a623c3c78716bd245e33a827e922b403412c902c92273d6412d9012922341f46a8908c921719d425540cf86520cac11e80ce921309946dc490581ea008c03d47af8b0a1eba231cc9119161434644446188c2096c23149038c5e09fa2c6c8150b1923e62d0909a8fc33d043f048cb8b4a177c2da41b38eb61d441bc41ab836606ac02545ed8f3a17b2086c10d11951f2618683030f921b3438748f794ea0b9c53b48f596f60bdc53c433f8b560cfc3a8863291e7310454e84bd18791e1e60e8a7085f31e1c47982f91d7d23ce9848ba291db1d4c46c48eb84761a72474c359069a30e2336c6ff0cd9238e3c091e68ee31aec88646eb8f821dc21bcc3790dd50ba663882e8855b29e45d68af917660ab45c846cf8d9e2e9246fc57d0aea17aa46cc7950f161c3a46bd13b25d2296243cca7b170a0bb45ce40af8f8202ba31cc63915751ebe2bb86328e9702242bc40ef8c3603ba38dc6fb18e217a2336c6f5067e1a920cfc7c7033d01b600c806c801f18c40074135897a04d2315c34d0f5d097e1f5825e8bb3176458246278e9621e22ecc3470cd90fbe22b85d883171cc41f7403b8076062a1fac37b07e90f461e8871a88e30e543134145828a11c2312c62b0c4a0e542bc4089842a02223a4c34f0e9122761a6889c91ab07bc67f401380264272396c3950e59234e04a80970471226e009889a8d732e7c5be82f3150103ee07d8b7a81df3a3c35c401781de005c25f48cf802e1c4a465c111009523264218bad1b422e6a463caf917660d445cd48c58f8e1c4219cc8c506711b3e3678a86918b2e3c1a8833717310ce6580833915ed22de3d991e28c1341647948609208922d684890811aa23cca396c5fb0e590dc61b88b8e86970d2c5ba40f38b9e170c6a283c281cb03cc072489997f2226421646558caa013235ec6bd0209225e5f4889717bd1f5e57787d690f321e47418c0091531aec8ec422ba406080402b83f5045522064408bfc914f301c9328bf88e3b426434540af8d761c743a8804c815302a40578026914b13a423c8d0e88230dac2088362914312e44c6887482fb05240be489996120d245f0489786a22c0a3aac72b0ea922563668e3491131e5c3b948819c5a308243cc34b06922c4a43aca8b180e12f46014861897243e4219438987120daa42cd103181521165fc8bf3180d043e77a8844811302240874845a16617ea216cbf9169e301a060cc0d17f22c240608c048497092c2168b430a1e32f2421cbb3175a144c57c4841830e140a41fc24f1e4120e612b824d1e9120de0eb809d0b1120c63a58b17069e2c82417c341162d19b619a834d162917367ac824f1f590e3e31586250cda19ac35d85cd0ea20e3a415cfc5049e3dca2eac98904ae09347a34045808a1242271caf914f22ecc5bd84e3175906562ca81950ba920a614b8a4c90432a045cf82ed170d1b461b5836705161b4240fc4b921f244d2409cfaf049e3d6a2e4c6450b91201e1ca80170edd1ffe35592408ffb3eb412890128fd7094412d8f4a8fcb16242c3830a8fc32ca412b8ed488c7118c7b842af855e0c3234bc03d0d2d1f7e8918fd28fbb2e7c1a68afc8fab3ef412690128fa7183c026446188c2416a3dcc2571ed11ec612c825b1eb11eb65cd8bf317591eae5cd926517591ea6620915718611e9e5cd8bad08562e423d1cb7b17360b9c5c142778f8e1c3c3d082768f3f2eb453c84bd17511e665e98bf3174909de3e3870f25921e5413b47939bea173c4c647919df61b0c2e78df48f0f29cc53b82f515091dae8a6825b04a23cfa3b1c82920591d6611080268eab1f0c3b747478e8e2b2455782ef156d1d2e1a3835306aa2cd23a3cc8f05da0be4631473b95962adc53080c115851cd61418196899f28f452384cf147503360e881df019a05c401c80768e67025c5fb472f85762d2214ac317052a161440c472d8c2615e2391c09704911c862d287188e3f169492e90fb0ec21d5c142470d8f3a1e3c3894115822a43c2343c0bf0d0d047608e80268bdb1e5438642438bda090a38ec6bb0e1d1c6619f863282fb02a40be470d8c26186a385c73519a91bee31886290c35053600c814c8de34bb486946ef9f1e1b9c7c944d78c32135a376c00707910c6e3ca831b05c518ee3ac863a8dd7186c02646e18f2a0c6c16f46df8d9a0bf409846dd8f8208ea369c645072a0dec3e386bb00991b4617d91ce8d9f0bb45c646c389723c2a34ec10f04591a4641386ce8d13180c343c72f0af1195678186d30af1193622391808c97005c36d46498e6615e2321d267169518ee3b1804c8c5b14dc21346219ec61b947b3461b8daa1b442bc4617872a0dec11e831d0b0e012a119c3950c9a192435282328c1b1bd437f804c829b00840a64601842e2af22fbc31d06c117b618e804a8bd31d5c3b0804c8bcb1bec385804c8bb70dec2c383f48bb331c474e45d1867e18cc63885b48b9b1aec38845bd81422cb20b3c16102ce012a2c6c5d10b1916de04780b48b6b03bc31945918f82) (ReplayFast.packedGroup 6 0x139440287790f76213418a8b9483a719d40708141228609fa0b8c1d303c205c22b8c7950d8e1cb20eac209007a024495c858703a907460e8916c80c30f0403040cd819a115c26bc4bf059103366da827f019a135a278c12506c2048c30b44d78cca09d2269c5c30dd912fe38685a71d8912f615a884e896f12ac269848f09e1005e1b0836b047e005a25ac76b026f04941cf40f396de49945b240e181c203cc3fd813716de29c45b9841316c912b622885ee850323ac16440f381e6038433584be81e703cc140449d85160b72140c13716cd03ce09b80f30ba62dbc53881f50cea2dc46c988bd11ce197431b843f16d103ce09b80e101e616a4140887510b21b2c35887130f8e17ac2e1847f25d50a061f080f38cea04dc0708145266e21d413f82810b8a03cc09c42818d621b2c13f80f11b6a031c386839504ea0a04975812b08fa26b404d842685031ac46da827f018e1c3413a85c301e21ac42228c59095a296423e8426828b19d414041378b9603843fd849d026e15c425b80e0826f172c07087fb0ae204dc0a2852315b61f3a0a2c49d0b52174c2e58571026e03842f187630f9e118410484b511be1dc413f8331088a051425e82b509ed12f65c488210d9e135c43c44b587c212762e580e10ff618440708571093a169410384bc893b03842b885cb0c22378425a870d0b4a0e54164849d0c0e232a308c6110a4604dc2f187ce8c23038409b85710bc60a7430845cb8b96106432645e18c360b822eec4450b9d172e07081370bc21144789829d0bb90f166a283c3078a172c170464fa48a1752326c1370bc61d8c2f084511e25188612d86ee89e7425c79a8fa7237e2074279461184fe03543088f351f4e41cc2d191268c23096c2ce8f19224e3cf22f1c0f10bc315c413f40d18c9e03422b8c0e10ae219d43fd45dd9bb2406a2cbc7df04b209447e140d181a209d22b8c44f026e3c4c3d54557948a028459e44f18c9a0fc209bc4f1026e113c896452384d236d2278c0e10d62242c09b44c98032063c02b44bf8b4a0e5425ec789093912de2d28395074e127225ac5a70de61bf43568718893b17bc46f87710f79108e3d887b912250e66563861915950e1689d862c865b0c840c742c984fe36d40738274855b21a437284c8852b339425a42818f1217ba0bdc6191985056e35085650d3504de09b8789225904de07087fb01c204dc1cc817b02b61e7c365910d22f204a43af90f105020ab20bdca83097a2f04365910d17ae2e245d08ae10ebe48548788385172a31fc5e4828110aa05ec48f415b8bc6038414a815b22190a562e98399026e03841ea843f08a20b2421184bd02a60cb44c686cf03f20a5447887f5124621e2211ca87152604a452b439981c21fec5d685d3026e2a040a98bcf01c210fc2288bb70592464c5cf413781c21fec07085d30f120e643cf8baf0d9644345d9813717350e663c48bac865b2ed4094839901422bea164ca2f1462286c0fa84bd14561b2c3588129074e443462c8a25146a28b41ac85130c323734513411d82560472071c6211ed501c6071807083e344e497f871704761b2435d8ce5047e0b22070c1f1089e0382175cb8111ed0b2e1368edc82b71b2c49f815b0d7507c63c480e082b718a43314139a15233949104137a31a216c473829481c303845b34115980e142c41a8bf881c303842858137225a04546228b7d14e61edc0fa85571186217c9178b78822b04dc17c8137225a045425f8920822b2dec09b80e1225a142c5d88a79175a07d408a8fd7175222ec175813882af36fc13f413781f604da09cc15b170504de09c80e10a162eb409b8b9a82730384285879f14f22eb436581f524fa2ecc8fc815709561c4c2e987c7173604e45d74157891a038209cc6190cae1e0445b41118a6e0daa070c157065a04440ab912d01c240a208acbb116f61a4c09c8b9a81c32dec5d880e10d2607c45d48bad16f62ec41658b831a8a12dc90a811521e2333c5d584231446143c89f8af8859729e424e8bac83e329e44438bac82af2d9c07d84f10596194c22b87c70a463c9c8158a790b2e07c40ab85711965148e6df86cb0f3d0b2e07d85230f55055e89c92ff0e2e08ec3658b831752395c165884b1006055a291c4f1227203ec08886930f3e2dec5d68baf0d964c0c5d98b9b0c32381446a8bab121a2be2278c0fb022219d42d385eb0b8613c43cf848125d513c637986fd0b4e378423280db09e240b4335833e89e3096c12882591ec63edc291900c86d31b346df42958c321962088c111052a0da425fd12d16ce12fc816866f01c237845bd8907021209047b1824f1f6e17fc27883170ec209b415144bfa25a2d9c12d8f63071b03c45a44369852a0be2196c8f517610a56088870d095612fc19680fb071a40bc81480e10e1a4cf40889241205a1d042ee87c7072a2d9c389823b04a2096c35d8fb71ec6184414a8369120e3c322eecbd717a649645d2438d895612fc3868111065a0e343cf86cb11421c4a2e0cc07180a303428691a4871b03ec1c644718b8617aa1c6cb6708ae4cf4920879f175a2ecc5d7861920621434421890d17550cb633588df0b4a18cc2f585c10bd105165438a83150229ec53b861903f618dc885411196f605140888924828b04445bd912d260d04460a280fb16ce044413f84ab0f8e177438986c70d96)) (q (ReplayFast.packedGroup 6 0x132035c60723d238e40358eb88a9f1764615882f17bd09ce1398e388a9720e4415429b8f1a0a6a284c78d21ed02760bf809c8557415c155909483d7014c0f544f9802a348227bcdd920790dde1bb8292821b061c0864473892242dc23942eb835a0baa278cbb30e2a2eb2267cbd917a2144c57f4435899e28720d9c1b306150cde6168c31066e2c621e2c3af086902967a984f100663d4c2788eff10da1fbc05292f10789032e065878286670ccc59240df8f1e037a279c5bb252100963c680248363057c02541a9836206a402544f19fce0a9482044e58d1a493223dc3e908f5135e37585f91001134e95f90d3060905060a084b3064f1e34193415983ea4382099cb8715022f3c5cf813302b113260c18502864f1e543ce865485430a8419341138226466a1e2c0851f810a8615582a120050e3e1c782ab054240021c7d05d054a3fa214dc7950f3a1e8432a421d8c1e0c8c10e829a821b1b0428440e1821a03842708016865713e46da410d81c2047c0868453089e038400b817709720e3a086c3c50cea115c329832b089e043225fc8c711910d36440834d193e0d64598434d869e0d345ae41f983f21fda25ec4c923c2155a086c10d16cd0f160708457007a485c2db808d002e37840b343b19b6a199c13a42f197362ecc5d68a2905e22d9a17acb6516e60bd45af438fa34e2d9c3d3828b22cd025604a83b0852b0a0c90b414382120a8a070c45301c20a5436687c709ee19d438883c5016e050c51181df0f8e36d43338275064608ea14ac3c502e20a521a5c4bd044d0a5614a833103e2113c897429581c20e5414a834b1bc20e3a1a5c67501c20d2c14a44bd872a18fc320864a86971aac25f4295878a194c33a829505022d7c1a58b64878b19d407087c7112a12f41e244c98b7a28f225fc7c70cc61c4225ec44f22f102be19180ae896f1b242b844b5a5721f4c40c432b86563d9a070c44f078a03842748d4511dd0f1622781f10f550cbe0ef883686573c547ad802f1e7616ec7b3854f1eb50c565e9926517490a061408ba5068e2dfa177c72b06c10bae08d81a5000e009a14ad0111e4a401c7cd802f25dd0a061aa834f16f108c65b28bf316dd08ae3ea82590ff907c625c801683d31a9c359857883cb2eb45cd8af91756143c41a41e19d120b0a0e8c98d052905de5cd8b7b05ea2ec20b8c2eb1c2904ee00d84c8826f19bc56d410d9452028457c40af8c1e1cda04dcbaf0c322eca00bc01723fa114c00b40938b9e0f12035c10d052d005e070809300d6115c00b809b026e12ac2d5913925fe05c41ca813b015e1f0430382808277024c22b8017013604dc25585ab01c24bfc0b8913121f617fc11582c8826f03840928093228604fc0a0839f08a244d43d5409384fe19bc00bc0e1023e026c09b92ff095603840e8813b228636d473d801705820d841b587c10d5207c200bc09b026e4bfc070813b0956397c416806b2272005c0b891310656024c16488eb0f820ce407887e116de2bc45b291d516e9024e09d80e12262026c09b84ab1cbe20b489c832b03a24bfc6da8e7b012605da09dc01704fd04de00b80e104fe450c09f8141026e2dbc5b98b7116ca2d845b582ef0976496209bc0e1002e09fc8a1813f026e03c425a41379b6a038400b827f040204dc0e884f0826f04dc00b80e104fe0804228881f0b2e2d9a09bc0e1072a024c00b813b04fe450c09f81368277005c3c4409383a2075404882010d2d005e221809301360384898813b09564bfc89c87c71b7e08ec4168017065e07845b387e10582198c95541e181364bfc07081d1096e074e13a8db4802f038408f813b013636fc36492ff0f8e44e411d84ab01260e5407091311b6a074c1608cc1002d074e255882d22720cac0bbd13b028b123c9a0413b81c2047c6da864501c2074409d82750126113c2e78b670f9e1dac89a898d234d04ee22786771b6a09a4322826101260e5404d80e102e204ec25e916716ce05dc0a2913482ef0cc43b18ab3073e461427982c117e618845d14145824a0d841b5823f063e2a5432a413b8126038409b8d45226a11845b3413796ce04dc21140cfa126096c7c64093888603840e8845703aa026c067811f1b7e1b242558457242e024c3578570819f038408f80e103a2115c0ea84fd0cce113c6da82750b9e033c89a8121a3121eb2067c141131a49dc11640cda55247fa04dc09b0cea051407081710b4a033c13f8e5f00d649bc22880cc819f082430385ff1b6a1aec3e0826d0e260cfc026409b922e038403581451cbe49bc04d8675266e135a04dc0e1023e03848988171122e08040e9933709a619d40a284bf03a201ac10480cf013610f2067c0cf0b5203840b8891704024cdc33a81d100d607a42e9813b0242109c28581e0819f245c22282090cea4cdc46f81450d7636d448b80e100d6397c8988121019e00fc2ed823d024a49f424784a324922dea090c2090137026c34540cf8ba619d448b80e103a20804035817103d204ec99b820911be051435d8db5097e109c067863b06d60d9c090861682772dbc5e78afd173e1f742a58bb6819f19d499b819d01c2245c0e8820100d605c40f4842708fa142c10488df028a1aec6da91430276397c1189131091a4cf438985090f8204940918297019e3de41b8817715e507865d38baf03ca2be20bbc1770e7e) (q (ReplayFast.packedGroup 6 0x5fc1a445298aa61db2283c0e104fd05f61ca817d21490eae0498d0e80ef00c496d807683b319bc04e827e8303093c7dd409d81ea005c22a84510c62027417284be80d701ac0c28556813b1d3c2788129013904de15d81bc813b1d3c3188451088a103409b841d0b5a16ac2d2857b0aee15d42b98de103fa020c186830311b246b404e801f0755027636681fd03ae07640c087230822084c6da8221013913fe041830289e303d400b4217872a1be435e819f06c5084e109821689bf018c00b44db8976384226bc4512259134e26987bb1bc9134e5e787b517a1091e123804c88c3193c23044a7914a0c22252c3d51ae1127e3e088470c52233a248cbff0106115c6bf8bec858f081416344738f1e2222099c821026510ee03d8016880f170c1ea8f7e86e71c2433885ee814f147c23786c50abe1e546ed40778062083a00dc675014d005600a801b00ed034e02780d286df0dcc1b78c5a84530b541144403930a095c41f43f5a276109a1f3c08306150f2625384e880e3020c038406580ca451468943ab931a11ca0fdc1fb154a07cc61a43718906121c2134349872a16f2123c60f048d0cfe1ca880111b2211c2c8433d8b8e10ea0fdc1f503f62a6a138d09704e23e3a0c2c2cf030a012a19bcc2317fd0cb67c681b92109026e2ec832d0136153a10bc91905c502be10b80af00990cce3b691590b190c96316853507ce1db20d8c1a703610c863d187aa86331e3c3cb876e855716747e491b884f30e441e442718372421a0b0c33702c20d2419942258bc62bfa103c5830af617aa100c5a322290636103805f004d06266468bf3197d061e59e8bf31659061604b83211ad62462041c11f010505868588b2c822b189c08a41238d561d32041c0f1010504662ab85fe822b129444b40a58a421014213408381ea0294041801702c21992052c083014a136c4b440a581ea0292089c66324f90296041913109be0482041c0f508aa05b4092808305ca134c237845103c9026e5f7833d160d020e22880828133198c8ec408388ae026c0af83951b6a0fd4052809b0132115c2f7816d072a36d46f081850e061be446f81190246020c330841d0f7a135c02d40838132115c2f7808302da36d40af83f50e060454290818d084e044c24841158136026422b85ef010605b41ca8db51bc206143f0819d0e060b9408a8472830b057c1fa812506d60d843958189020a1a2c13890988133026c0af8457072a36d41fa8099014b099404b871c8133115c041812502da057c0918201072a039c6da83f5030a378406a844504f2026420e818711b21bac052818d0631061e2d586ab0dfe1bd438c40a591b211cc37587ae81330464091816d0466016c3f082ab014a14840c38427044a026420186a509210aae17f816d024a0b944168827022a1242052c7e10232057c0b68125064a063c064862d028a0dc405282aa864b23ec0c48329080e051446c4279872a039c6da818505ca09e4219889884f344d42ea418586d60d840c28ee90bee1c2c18285490a5214dc239409b82be115c0738db51bc20fd4068826d012e026c46f83250541026e092815f1b6a0fd407380d10bee0e546e1816d0106115c13c809b088a0f0a04dc14f0ae615f445486330136189c25282aa84f304940af8db507ea039c0688395012e1a2c1828445078609e42bf8321106503466e1827501a23c2218cc4f116f5026e5b3809b207e3cac9448fa2830b0d8418e818503120c643ac91ec86771e543c5833e865b0cec2a74279844249d41964099813213fc13c408381ea020c1c7c487002d0db66f0804a8107047c041432d878642620a0c5930d19020e1d38455091e122c091841906da1dd407880e7024a11fc08c82011bc2020c5bd81410cba0cb43f0824b05ca4692196c09706590aae17285cb17ca20d45ef42a1820a17ba0a0c48f024a05b40918119091611fc078836d0556039c1008de108321dd41ca816902be0a841258901071e1f841d5840902821b8c28341418756102428385010afa23640a08432871f49fc89d82490e621402155c4190eea118424f838f0556176c32ed0d50cb9127e3ba8be90b96424c84a874320ad0db6073812308320494245848f040237846da849f06c2020c395818906da4904182436d86da0dac1b088150c2e06143ac8274824312e409046978fd63e52348c2111eee23e2346c6e50d3119ae3cd876e8ccb0fd46da45dba4c6176a32ec4090a0102f605e84bb1672143c656425184a23d3a32bc83b05a24ba2326c05b1b69192e19a834f1731190e4c686908c7f165487144a591d220c21bbc377094904b60d3812c85731b5415c463b8a8215142a38ccc813b3fb404e451ba0ae3fac82890470a363e82310c8d30d150a7e35d88c483b73fac14f900e8087076c021420d8e8608320dcc25b03710d1e1a38aee88f719d423d42738c1609ca2e8c4570ba10e8631b83a0839b218442c401d8a6e0072021c1cd008508362cc820c8c37149c42446118f82201a2fcc2e50c85178e5e5850f17a1176e6108c190a222c3a2e6c65f0e52487c10f435381be3a7219dc3530bb20cec59145cb97d22c0c2898be486ab05fc6bd4347868e0cec1aa8c74813b02742dec1270236009a272c2871d450a4e0848b6309ca0a4a2cbc2570b9915c62c9880c8aaf181c75c91e884f71ddc13d421d843a) (ReplayFast.packedGroup 6 0xc7c13f8363010613fc90086bf1bea1e7c3d640c190ea10b2057cde102120ac406581670e1203040df821d020a050c05782cf063502be6f08709056204140a1872b1bc20ac408480cb0232050c32b80ae82cf0ac408480cb03a6059c158830482cf37841678185012a460c13581670ce63af20e9c1650619065e6f08196837f37844aa8269003208a412341b38b52170c1e785ea83470bcc5fc419b899a4baa0b3cde104e6091a0a6c3eb09f104ce0b48904825b04b4411412f874e1172032c04900c904b6019886b074904860418457180e2a2c604863917b5046627d860080ef167403b40ff8c1604b2008cde1002103be6f0857481bb020c0ea40d19bc2097a043cde1010d032e3ce83d0814f132c053402188ae008205ac03d016a06b46f083c680e33784038409d807a0baa04bcde10529024626c80fe80d7024c4c6404b8406147c8cb40458c620a14117849e8043115407a804b013a10742ff804500d600940108097251a114404185ff009601ac0228091067e44b40684021809601ac2ff804501220cfc0658021010603ba068c5ff00d6011401280cb0096024419f80210106034406e80ef843e242418540dd809601ac2ff804501220cfc0658083012e15cc53440d1809601ac022809100420a7406a905920ba3ca42c98523224e3e7a048d2cb01960b942ff802107de01143038209095a186c04886bb020a0ba43958723251a0792065c04b002d011602586070e66008402291e9048a29bc06540458096181c01092cb010608241368017008a17fc2f4871b0d760c2a022c04b01390086965804b010600846da826d002e0c0c18686cd0bd2032a010c0210096172a010c20900d6034431886fb004210343039183039e10742e683530832052c965804b0106005c18687c1008900866da92cb0106181c104826d04d21784171830d0f821b74395821f00420a8a068c04b019702742ff404b88aa114409081fd0196012c92391e906ba120c89e404b819614ec06880c70106032c965920103fa181c06e87570e66012c0a5845109d209b436e40d18196031c04192cb03fa181c06880dd0e660d74025821f029a12a413685e881bb07f430380f124ad034629d80cb8c0e18546da80cb0e6643ec1bd81fd018e012c25c820901ea1144222845504ca32540688f050b7a08f425140d18662020c0ac8bf30265032e0fe8607016214e492b406b81ea16ac0418607041217fc35580cb00d609b40d9406b8c0e460c06583110b5617fc96581190d0a0acc07b806a819703042d585ff0d561d6c3a892cb0106181c1048655002e11440d140c184da36d2048c5df0a39023e3ca878d0c522fc2046c4b90ff501f6228874e80ef02148dc81bf0bea096c03b8511055500ee01b91f0804703d401d40078046103c0038de100fa023c0468167070213a404880c1040a0a0c0a5830a818337840d681290506052c18340918702120c2448091036a1084060881500fa023c6f0808d02ce09045a48a6f066200f4207839508f20064420800704be121c25c809f09d2297c10290f10e6a04bc1e4843d08ba4b3c070821506de061c21a874717ea203c0cd80bb157d03060488de100fa023c0468167048200f42078483072a11e400c8841000e12e413f845309d243c40da84530662378404f82050e6a04bc39d824b030e1d1c40440919bc201f4047808d02ce00f4207848308f2001c24480cb08421d34207839500322104048809f04fe114c22184e9075623bc11580c0819702b403ec3811bc20e5490b85bd034a06b402b811f025200f4175840f000e097c243827f089e129c0704007899a13746f08395007a001c33a846b00fa006427e82eb04f501f6958827a800f1084270807d09ca06b408d81a51bc2097c2448487072a00f42d8800701a21b6c2a980dd03fe184c06580ee81bb0e54048802700ae141a068c07d09c2139408d803d065601f427084e5035a06946f08395007a012c05685892539001e27084e5035a069426684dd1bc20e5401e82eb000e370c46e8091011a074a03ec4cd09b213742708de10912121c01e81290b6e01f490b84fd084202342d8829f0aa607fc06880dd04f10a7e17e82c683ff0e5436d8553087a184c077c29f08d501ce3e3871280db1f2c0ff4013807203d403d80731bc201b401c80f50026457c03d848d1fda123c1cc8db501de181c11f83f481df3fb41cc827f088e092407792e914b219bc21340ef84920e544168323090203bc47285ab14b20e5a1ccc3b104fd0d1e2d290fb0bb2179a1a1c08308ae0e645454335868e0d0c61c8be9066a30ba1a1c7390fae0d0c1a78c2a8bc709ac6da45d98e0e1bdc390412d84da1942083c1070259172e27f80168b8f020c18641598106115c0ac8a768b1b167c34f45838cfa0a94372852a8afb192c576415997422e7c0ac8b9c829b053404a42298f2a1e34044822887a31e341688376864f44e497f88ea84370c9c2574211948e290c25d8a4483bb168401682a9042100ae024802a822f014c0b7407180e21392021c083022e0a1a01dc3d10075004610d804f0022010c0d681dc8af703d4720449188ae12420cbc037182e065c046823915d515d639781b502ca057c14a41a98eea06a480a866a8ae70c346dd830a8adf1cac683455f8b5215ba2abc61303d1153e30e827c8a93219c0744349837a))))) (q (q (q (ReplayFast.packedGroup 6 0x167c01782b1054603a4077886d104a0772151c253058e034401782b103320ab477e40ef825a167c0748869115e06642a1854105461454718874501de3962163c12d027a358c0cc8e8504a60b1a068c253027a066409680d11ac63a14163ce791156103c73340d1858e094c0cc80d11dfa00d4156c2a10553103c75d40d1858e0aa40cc812d006a0a8c6a480d11ddd0aa60cc812d05c6352401a82ad1e0e0fb40238e3105523762171c12d006a0a8a163c253006a0ac215ec2c701e204f415e42c784a604f416382e28547167c15142c7805e0b1a171c0f11ac50b1e07882b1825a167c09e81991b1235f4151c54925690a8655592a084a704f40cc812d083e102c6c48d6d254221fc44892bb258104f609682a10b32094c01992a701d247dc43488af256a04f4758840b1da504f6129812d054211f4019859901d221a445792b510da209443190bd221204f414e82a51c9e381c48e83d9061e34946ef425384a611fc12982a3054204b41588eb12576223c45692b5082e3aea158c40904a70a8c73382a1025a094c7378893081639e2129c40b1cf21d0495a88b3115e22c441288e111fa442409e825307ca0a7471d8dcf07b237da151c12d0542151c697887f115e4ad41588e7907e6027c0cc85430a8218b429c85210a5a33cc5aa8cd1088611141518c188563105c2a38d2f10fe22bc95a8891257611fc76942ab8a8e15141de42a38c32028452942a183320a8474284091d8e02140cc82a11d0a04b42a3854307f221fc44892bb08fe3b7a150c2a1033204b42cf803305463bbc15691f71e0e3b1c1588eab05564b4c76f42b1833204b42a2854113be218c434886f11460a542628d49029e4662155c5470a86170c21b83c308de3292151c033025a167c0cc847923223b7a150c19905460a841ef83e907a60fac7428e611cfe0ac469342a18546066409682a11dde3a141e683e11d560aac78342a1854604b42a3854505420b1c17183e107c63a946a18049076e21cc43e8d2f08123b02171c2c70a8e15147308e7f07da349c02483b710ee20942cc845a858f0f341ea8e7e85430b1c1e682a0858f04b415182c70dca151c2a2854105c63984261889f217234bc2048e9085c70b1c155c6e50a8a150415542c79ce60f341f18e991a720ac694d8877104a096c27a42a385620a8c096803303320b1c48d8eaa858f167c8fb8033074a218c434886f115e4a6c748840b256a3a7a158c2a30066066415883e907d63a947838d43074a444414a42b187360a862a385430a82113421f82a119a10a8e096859f23ee00cc0cc83d507a6277c15188691e0e3b0445792b508163bda151c12d0b3e47dc019819913be0ab44348eef1d6a22bc95a840b1dcd06660cc86150f0a151c2a181c90efa1504206844f083a1144226843f19a2335c31d8a4b1822486c1518b4682831ce40a042ab89ce4a6a0ccc4190556066409682b10842358c94f887f112211e496242ab856204b42cf91f703321084155812c857b03d468542aba566218c44592bb08f235ca0ccc2b10832108409681d9083a06642cf91f71aee35f415e8d830cd20aac95942bd8a8a150437284c3181e18fa0ccc5430a8a15046b18e731cf24a7c43f88a3115e145c0cc8e3b09861b643728e7f0cd2085a158c419081a10840968d6d1cce4b8c431886f11164aec75882bd1d220a54698804708f20ac215ed2e310c6222c95d8eb1006611e40ec8eb5055a3b043348470855b15142a082ac8557218c43490b9115e4b341558d550e7217fa158c5450a82167c01980e910c621a485c88a3253e388475a86e909850ab615689de8557150c2a08514854711bc264412d825a3c3c20c8e8b05463b342108d8d253e42e42b542a3825a103478742a198b218ea14fc3ed21d90a562a38545252d04b614a8d8d025a3a2c20b84091e0201dc766412d852a363409682952372363214ac29508363a2a14ac295081e3b3214ac5470a8617d41fb90b910c64aca142c08308a204a407d406184420182141c53d1029015e02b821484f7115c2f742798c32196a139c59d121d02260448556848f091c3ba425f86f20dda12ec7d90d21091e177876c848b2e8c9328bd0808b378402242439bc20d1a04acde10129084e6f082128437378410d42419bc20c9a0becde102f906166f08184847b378415042399bc2188204ecde10139050e6f081428277378409d422f9bc20cea0d5cde1035508a66f085e8843f378433640e59bc2039210ecde10485085e6f0871e842b378434e42059bc21832101cde10bc907fe6f085b480af378402b41e79bc2174200fcde1003d003e6f0800e83c737841ce41d59bc20e420e9cde106e9072e6f082bc837f378414141b19bc209720cfcde1047105e66f0822e82cf37840f3407f9bc201fa026cde10099055e0bc8558823348fc23791aa820b37841ca83a9039607a206dc81907e901ce8be80db0fc601ca06dc0db05fe1b340418105118a09fa082cf4d0d9a020c1ca915b0231036e8be8291020a3d3417f83950d5e13840ab85c501b615e430e860b23de078c898415789c20bfc366808302ad036e6f085c50c92036a08cc19f04fd041617f86cd023e38ac36840738d9a0bfc041827f09c201ca065c7950d0d02be6f082bb0bc602bc0e98305061a06c42fb8424815f378415d8523066202bc1048105042e) (ReplayFast.packedGroup 6 0x16621c83c2801f1d3c3b2876708423fb402c86830f3a0e542d586150d56480404181fd004206f40bf8629001e114414d827509d2118409040598d560e542d586290536480403e811f1df5012e1ca861c80870c0c11182c8800300043fc403d8eba1d4c026403b878a0e82017c72b1ca9009e028923280271e1c17a8b5f00e62d941738b60801b13a421d400b82ea12f43bf8c91147a48dc0fc88b9038e4812004c8c708ae00246618a45167a322c60380a10f66473405d8443194d0026463845715f2144c6068a49192202843df91cd0176110c65540059986291459e8c8b180e1ecc31581c71139000e056809c8003000400183d50b8603442d382bd0bd50006000800501de3a62001c0010096003402e8001001a3a940028e990012002c0b6800280170014000800d1d32034423b8001001a3a940058008801b009c004800500b204f40778eeb0017012c207802f0a8e150c2a28013143e39dc431886d10ca42e444587e70fa211a4233800d001615b42b4806707fe30dc17b8e2080273ac40098252804f034401d8026800711e4001403b801200140778eeb027a012c002803d0006053c0b2815f00864a240df818d1b5d002600280d1001200ec2448d38807700ec025800500023a6407683eb237500260028001009600247148d1d013e3872004c009000a03bc69c400980ea0014000804b01de3a641eb80ed0012220c412867f054e065c7254009800a012c2078eb52542002201dc03b009501d6000804b01a201d404384851cc2027e02a8e52810f01d406884851a4d01d6002804b083639ca02ec41b1cc100ee076803a800b001402cc0d1004f06ec240812d1cde086c43f88910202062a00cc3950139001606884810009004e2cd90e7254100461eb805500e9001602580f1072a034400285a7033200440a9814f009600f400085430a8a1504959886310d242e444588a3115e130c36c80191d2a170c1ea80130bce101c252810d089632da00cc0010096151c2a1854508d2119c00680f90ada19e41ff80191c3a388400984068033012c06885430a820afc2468ea32316064439c85190551001600280d11db212349598863111604041518e0c80230014000802700323a9476c83d700210066013800504aa06640a783ed0031009e00282550332053c0008d431a560f5400cc0350002012c02c8d431a56004c2038026802700640094059800248cc02a80111d29009e2108d3105423522009c05d00b202d2008c395009600f404380010096151c2a18545081e4acc43190b9111611a400680f907f2009c02a8e90800b001402580d1006a027c00882c1057e03ac00990a2813f16542a28541029e30540744011800a012c01e801104c6012a002c0d1000a34d49598863111604040538d18800b16542a28541005e03a443488a3098a053c001c595005e03a443287d110d222bc436882510c6222c025809f01a21e142a181c303921df42a285411cee13d414e800308d2119c00580f90ad2163c9798ea3091a175c0c890bb0a2e0964727400380960e34723825904a50006000800501a2000c2408ed88007000c904929a8013108477740038376000a000c1bb0002000e10d887b10e20772000c04b081e0514000886f10c60024439887d0a8e150c001856307ed002654f8ec68003012c20785470a86151414a82ab076e0ed400480010ac203a443190b907f234c408c8da884ab03c402542538096108476f401b8e02006a10dc04b0842103c74292a11ccd001610d888d10e20014068848f03bb4a6c0ee8e7e8437001408080d1091e12340c5c2a31bed029e416829f0fc500162a385430a8a062c2348467000a029a0c5c5470a8a2234448887110d20ed41db856104a90516210804a82330fb408b40a78016159498083b68097029c025811901a2123424084890a02140c3ca81d7247e18ec221822f0289029e02580a70a86150465b40a78a8615040258547087e3342025c0d10a8e150c2a280a70882012c2408ccb09a244dc3c68d088097029c08c80d1091a1204990804a814f1104068848d0912062c05382528317034424484810a8e150c2a28acf1996324c869818b05da31920c5c5470a86034464981190f0a070c0a284530c2a31cc6694119825a03442a18541090212241638119031610dc25784b10f2a075c282843f196d062e096840d01a2120424482c70232434c2a385430a82319c66889f124fe062c63c82b1055a086a158c0d10b4e0ac2156c5410a8e04b4068848109120b1c08c854319a249fc63c8405031627c48698c6705c60f041df811d0d4a07a415642e3825a03442408489058e04642a38541194d04662a3854305c610dc053844d1949029e053878d02310b8e257850909610b1e16382538a8e15142268252858f150c2a285410c76100466e42bd88a615042a38443089e329a158c0d10a8e150435b86af0d660ab66248cd90626336a14fc0d10a8e150c2a28541091a0a7a151c0d10fc620b42a385430a8a150414fc481091249fc8698cdd0882332a08cc78b0231094e2208ca283bb151c2a28295076e349c0208039053d06ee24780d0833315142a084c5114645ba09ec48101a104b624680d082031a0408081ba81df1224068c13d033207746c480d1025a03bc6b9848b112635f20eec41b01a103be23f80d181a20af4129812d058e)) (q (ReplayFast.packedGroup 6 0xe543ec8167053a041a020c041009215ec78f405f8cf611e47da40458cde169402283e90486085c3ab8465039501162068fb3010a4b8c43488cd10c6222c85c866f010e017c7da826709da10bc33d85f308ce3eac468849504161d5c3b0804507aa3ec202fc40d1f6642e407485f30b0a0ff41fd80e309d610a433e8e6500be3eaa074c5a511a21ce43ab876107ca05e44ce8faa81c710347d990b90b460e2c33783fd07f6205c27584290b66038c36c90e881c7168c2958699054a1ce47d587af1c16017e15a80ff0c86351402f84a4811719e40a087ae80f310743b540358ed610743b58f3f083200d47b280e9081a3d7c04585fd0236218c43488cd21720ff41fd8079266a13ac2148f610d1e382c1268f59056a03fc3218d4501f2173a03ccf5b1ed6167c1c58f510cfa205c2d987db1eb63dac2cf8d950db201e4071411ba5663d6a074c76b083210347b28f5b1e7e3d7c959886321724cd423c8f60806b10347af841d08323d947ad85a3006a03a443190b9266a12047b04119981a301c0e28bf8822f3dd412682571e9504365d6873d1765040e24784aa810f040c26f8f2701ea1d3c04341038206137c79380f5203614c4411886b006a1d3c1d2902c8207137c79380f50e9e1d8c81680f10206096420a900c810f105c204841b010d04160d381af06d903f607e91b8820303ac0f140ff856a2d8a07cc3d7002d03ce2be8ae515d903be09d822c819712cc2578149094902a60548285120502a61ca80a90a7a1aac17287c10a521db494086bf01f502a609482f8813f07f408d839501520d2203ac083061a0c0c36682d30452104201ec45508ae027c01e80f1229603fc03a85d501ea005c17288a680eb452c22b80ff22b600f404f80f101ce03dc2df87970f1e1e7407a8083228e20440ce88df1f8e01d400b87e10c2203cc43a84ff1cfa11bc0a5821301dd00f6065914b057600f2079cc71013e020c43a8c59025203be2ed80ee8197027c278403d88ae03fc8ad810101ce03dc3cb8083007a13fc0ce87a5059e075c52682830711027e8a580f108f6115404f915b08ae03fc29984b90b7e451c0ce80f301960cc43d640cb88ae06742df91470a6612e42e983190fc22f8411882c30f2e18d4041845701f207849268dd30bb6032c19b40f9851604a419c40f38f2e18d414e80f30662428418c8833249a0452079c5d308ae03cc4428bf3174103ce04186b90ed603ca04fd15b010603e40808a5f08f6115c29984b901e2039c07b87970f3a111407f8283020a043416e82b501f6027a086c07f025220a2082c457033904062df8457228d03e60418a5f08f6115c29980f101ee456c0948a5f08b21e740fd8f7906aa0b2c14982e1028e16f2077c6350f3a174c041845708aa456c0658bff1522307c41a91e105e60b942488b11093a2f9a065caf114be187c5fe8a8f18ee2c9c0b982ed05e60d341728beb05b62f92008cbe1188e186462140038022000c065844f08a61c1437a86ab08ae0b941ca82f1097e02cc05689ad023e1e7a008c0dd0836004206ec44f006f045c3338037089e115c06e80150c99037622b807b0bc60372065c44f08ae0e54065803700f6226c0b78587014d032e20d80cb0023004407040cb8cea000c20d841f081e114c227866701f207b433787c708ae0e5407783010b620ccc08080cb04064b243cf82f0820319bc3e38457072a16c419984b70e1e12e417840ef8006106c20786750cce03e433787c708ae16c46da810104d603ba080c66f0f8e115c2d881ed0732032c11d80dd0605032e1ca8795019612d207cc7c70cea19bc20d85b1081e115c6da826901df12dc003870e802319d433b8453089e0042076cbe103462a2a008c4570022001c255401180221224120401180a6005c35886ab097247ec3d64003889e114c001801105ca1eaa008c44f0886173c20d845701c20f740088de709aa03ba001c44f0886173c20d84b9000603841ee80ee800712e4001844f088603b2001c44f08a60e5435582e5000612fa077cdbf1b3a0382076c67504ed03963c8830681a33c6c12c8f16817f18943b640a7809e02d203ecf191e5a3cd403b8f3280cf1aa4351861d0db9012e04182b3093100f6381830c803f00f400f882c807b012c2448016803f012c35586b3003e122415b87690ece1a1410582d1061a00f404186950bf62144033807d07e20cf41cb404b905a1f8c14783170d661a146da804b007a0b5c01c805a803f1da43b387530ffe20b40538685056e00f416c82d10912340c00f80e5002d007e3b38067056e12243f18317014e00f4168801f0d2610ec98781770ed628dc6018bf9181610cc86740a79b6a082c34a401f856e1224342875d0ea626340ea86d7007a082c3b38d030ed21acc34a81050c8e007c07b827c813f1dac453407d856e01f402e8360810f40a48168f6300ee409203ec1090b5e1a1410580870a9e1a1415b8297062e16bc105807c810f1a1415b8297062e16bc10585fb00fb00f420485ec80cf01f434282b700ba0a1c14b8067062e09f43ae87530572082c0f48695081e184a033c07d0eba082c033803d017e19040f4406780ba01f4143820b0d0a0adc14b8317081e019a03ec685056e0174143829880eb169c0bc85ea80cf1acc2f6405d8a7609fc3e1856f0fc5003e3a8875b001e01341ca86951b69) (ReplayFast.packedGroup 6 0x1144103819d04f61be42af803d082e106c204807503fa04a4028821309fd01d60fe81d7214a04dc01f80af065e13fa039c457191901be22b8451083201bc81981b30bde1154041848708fe021c0cd879e80df106424785d3090e01e202ac4b908a211543d5404f89721eaa00cc2bb003101160418457198a32342098ac68037020c3a7811f0d5604542468163012212042478073105a05a40b5801b2272013c022806f00a60154421851a809f020c08f816302ba025c01c8169072a1f8403a85db009e14fa03ad05f207a076c96c407181e21f8200dc3cb0036005c48b8451046901b631b806d03822212036c63721e6467a017c1050351006600c806d00e1003e3a7841d08ae0084228800f0592177422b802108a2003c1648083013e0c2c6da80d5120a01d404e802f053a17bc11180a708aa1b0c53488a50c11029e166839508a2008404183290d12115445281d8813f00bc14e809d08ae0084228800f059201d4041890501aa0bf4854809f014e08f4375820321f604e422a88c70f3e1822053c451013a00bc3ca83950f16029c0f38631118e115c0108451001e0b24017879500ea0e543c580a703ce18c404e809f074623642d684d9053a210c27b40a788ae0084228800f05920e8c04f88d90106241403a809d005e133426c86d9053a36d41ca82e50b6643ec89480b9023a02ac53480c1022e064c201409f845e0812017c4570042003c6da839501060c34021821f08ae11440108db5001e020c021830d013a01d41ca82e500e2027c25c820309b2180c0ff802f0e52138a050c09b0e560452017c02f0c62092a04fc083013a01c422b8451004236d40078043228e0b2418182d5061a01d440087c900421144421802e813b115c010800f059236d403a8083083a04a41818221013d003e03a82e52296028422b804708aa00843cb924d0c6a185420e800f1d3a03cc0ec909f0139003e00780de814318d41728457008e114430a8b9b17262be203ac4570142008416480e7057601d2050c45708a218d419882e50c2a011c84f8b9a813b12e40ac402f8a962d9a005c27f00131aac1ca86750cde14ec1d488d900ba4a043e0802f0006199c6da811f02860c0c004912b22760dc2004c6ab0a9a121c2d84005918e002400291a5001620d45964047808e09fa028c0c3018a16f2023c451175d008e011825b04a1008e011816b013a4662011c051004601e404e804680a30284075809d02de226c02880a681433e5c83b82010796426c8e283b910ca093c3e88fd90a463ea469f865302a9027604e81332069027617283ed07d601e603c84ab0069009629b802481271e24604401f8c821e5c3e18473003e02fa045c91d0f2502068cc8016800f001c00b406d810605940af8096809f013c029839880c70d84031836a803303c40568395013a09fc2278081036e01b400c811f05ca04a4184898d006a2eb453c91b71751006604081ad034a047c0808917036e49e400180190116117420d83f0803302b400c408b881e1ddc6da4081800e06d40db81a5251901e693385f9010d018e8ac822680c30d5c2364059839e016202fc551017901763e0852880b3077c0be404981d6065a022c209047100ee4719186806b011401a91fd17a100d65b980350aa200ec2678bd915fe01245ea8457146607e491b81c7034222e2024c03b17b200d457f804116e500ee5b9803b0aa201642698bd5006a2bfc0f7805d0a16089432f83db0ef60fcc5dc805f1466020c5df855b0092230a02fc0a123521fc48ff405d806a2bfc3bf8ba28093217c5448ba2807700d457f8b9716e60d045d1803b146611445d8403b8aa2016401a8a8d17e646c428582250972217442d872910a600ec200843f0092140201dcbd501aa15445dc812f0076117202cc457146600d457f8b73014201645e581571745016622b8a33006a2bfc5b980a108862ee48ff87f310b618bc3e187290a4e1dcc19891b1174500d601a804517a900d6329803504fd01262379134806b2e8c5b98551010600d45ec834f09ae2fca01ac0831746154401a80a91b6a0554186830b048a20d4063835f225a2efc285809f0296018201acba30aa22dcc024827f00b210ac5f98b97066219bc01a40598aa201245198ba30972005c031811f0f7e1544054912d070610fc5dc4049810602a412284b909e101162278bb080830d640f785130c3209e43c09162806b17c422b805d0ea900ce068825b04ae3caa015c7950dc20b7c15a8142804f05740134001806a165c3b5866f00f200d420c8813049e3ee400084c70aaa120420685f31f6a3ecc77f90e704cd00063b58419102600d403c824f1f72168c01992e310c642e40228181000217cc2c286051f66021413383fd1f6a13ac23c8e65010e124c37292c30a1a15c2000d2e310ca1f4443488cd049e19bc000808703b2160c372808b0c663eac11b87570ec2082c3a58f9880034b8c43488cd10da20943f388631116093c337805f005615fc2bb858b0f5e1c9420687390ec23ecc1f2858d1f560a74084868f04be3ed400084ed1f62119c1e9849300b100ae85c824f0cde11e47da80011f620f4c2068fb3010a13b421783f91f5610a404980fe800312e4445886f049e371c01985b91ace128402088c1010210a40248f1f0056035c6f680d90001012607a816b007215741f5814d15d6))) (q (q (ReplayFast.packedGroup 6 0x4435c8537005a1f0435587ff00ba044c12387270e5602c406d8001005500962288b9a802300441428011003a020c012845101d9009600e808308aa004435c8025003a004408a80f505ca00c2012c45108aa322c22b803a8023115c01284510066004401e803b8076115c0288c8c807b115422b803d1939004601f850b08a20074012811508aa115c6d08011007a2d62008c08308aa009452f801d022a0dfc42e880b007e142c6d08451002200f422a808308ae2b9c67b80610a4233ba01fc02d001e03c42138445003a00941b58033084600741b5800f00e200fc46b403388aa00942288040804b03c4007802d19f2010c228804701ee115407a8083081600cc42280c10b8212e401281cc8067102c021845108aa00cc94681830b8100ce041845108aa010c073801d0822229c01988748087111422884550106115c0218cbf194e18dc6458cc30c32276a021c0f1005a003c22880f701ce115404184570a4a013c02189d7156e118c09a80a50306321c1dd836c8087013c021850d08ae149429c844508a200446d384b900aa04d42098057008a32e40128cb080af463442d88e710ae236c30c874906ca19643498ca9194a328c2e987c480ab111422880470106115c1a18ac7068a2afa021c53908a20044041806d1b4e2b2c016800f01e2109c1f9801d00da463442e885308aa020c22881270ace12e407380f700fe111407a8457082632ac6648cc70c6e0a2431e84310d9600942e98c25075e2964119805b002e010c0e8404f88a2011c6d08c91008e368422b844508a2013c0fa8c8d26623212027c45101062ada023c0f701e2007419883350a7244f2020c11915e10046228801d08ae0044020801d08aa115c228844523f231046188c43068a30ea020c01d08a22f8201fc0f701ce003c00e808306060b3c0c2841100e100ce0a58302804b0074365923f08de016493f8362804300742e3400f80421144007801d08aa03d404180f1002e12e407d8024803b00cc35a8451006600fc22a80f50106010400b801d09d20ad487888ef00a9010615d803f807e003c3a68032807f114407a801708f200cc00e8455010613a422283ab11de013a019c45108ae00fc0198455197d00fe019812908a200f622a803d088a11541a6808314be010401f918680831154645403388a2011c094806500660104289877f00e500ce22b80330077015c59940338106115452f845708a2111401986190075011e094804700d211445a1404788ae011c65040698252020c22a8a5f00ca01bc0348451159501be22b85250ab6230c42f8a8900db1144648406980ca04a401684550106130422884b9192233242b3877f0d6231641254065961604a457892371186217c535845117f100ee032803b15e20d3c1a28b3680cb231c1a28caa8077144c1a8803a80af11445968bf900a30104648404788ae024c2288033198d00f60bd8c0680670d3c8f08513167d00c60f88bf2805712e41f488a6804b0004453401d803a003c018401d8f821ab407b802b0dbe04c42a9802506be0d6c0198215003a015a019c0f118e200b422b8032805731c40e5872b01e200b422b802b00670b240108384805703dc63887c103961ca439585d3072a03c426e84b908aa115c1d182650b8a00cc198835f01de00ac095832f07e611140c38189007a31dc5f9803f8c6e329a01ecc8b190a1eec03640338906476a018c6ad0576120c3ba402d890e00c4019802d00de114427884170812106422284550106123c23f803d0df2032c3cf403d81322364280824a806713c4016845108aa020c23f812909fe434c3cf403189e211441728455234500b622884f10066105c20d8409083203d406a8031007a08d4016803f210a033c04280fc807f03dc07380f50832102420d8417006613c4228806f006200f411a83ad00a200b436c808301aa074c14e806900e900b678c8f891f1a3e4c01685f50e8208341398f71015e1f3a018c0d501ea1064204841b082e00cc037807701321b6401f84510066105c204844501ea035402385cf08fe00c412d88b500f201944888f3080f3421c83c8d511e5901962fa84491a81011e04184f106060b14019859d082e106c204841901ea035403e825b237213bc40d908709e63e9201fc0330b3a1144278841708361024222845501ea020c22b80d51e323e3c0168065007e173c79e85bb0606011c162923d107a206c107861905021e6203bc6d9053a1ac41388075065a0a743a0815b11fe209403491bf1e3101a614e874102b601a447f4075a11206e47c9406f88a213c417284550f5613c423f845108aa020c77d90d307cd00fe7c1907900ee4202019c03f00660b94222845108aa020c03784e908ea0eac477406f80660b94278403f807e00cc1728487020500fe2e9803305ca00fc22b84510bde03d42668016807f115c023865911e222fc222845108aa020c3cf81590a5e2eb2019c03308ae011c222845108aa020c53c803f173631cc31b8ba6807f07cc0a88158806701bc247841b0812106407a80d51e723c6c79785a119fa3c8c27780331b6a00fc13680ae807f106407a8f370836035478d84091e5e3ce42d084ef006633f479180851a2e020c07380f70a463c742dd8db504c201d40518191007d01d63f487ed107a208c10c825d058a0a7427f403f807e0aec0e9405188ae) (ReplayFast.packedGroup 5 0x20d401087390aa2003c015801f0dae007610884430039007e25c802b0a161f0c33791cf005e00b4146801f009a1ca402f844300d500be3378291003e089a016c4b90a161bc402f8f430a6900ae33a8368801300841728011001219d43668dbf02620d2c25c816117e50086015811f0aa20084008883524ca12e477d9215021900863e386cd00420b9407d86751c69008693284b917661544010879e805715440114005801e154408f8004805312e436b8791131a01ac887830d055e476a010c395106a0714086802115f100760fb8011070e217445f8bb3261e00ac014811f003900ae6548ca709b6328a014c011017618ac21988a6804f003c13f4023975a2e6c42188c723c1006e08f844f0055005600887aa800319d4000802f0cde1a5c0168443003600ac22b811f02d600e4013816309560b04020803f047e0d82000c02b003600a40008457002a226c337811f0072058c0d8831d0076063a000c0430002008c3738034804700a4017866f0045010e01486750f9a00aa020c095007e460c30b8248807f0254069821c805300a401686b10f46000201ec125005500ee1b387c30a69006e000803b002200ac092801a807719d4000802b02d612ac0084029805200ac000813f016e0042017c00100060042014c05302de115c0f580530cea19bc329802d0db200bc01d86971c12125c2dc90ed0052065201dc45700a609a444d8d46805b0044000c037000219bc2118457113648ec1658677009a00b46da826b007600f4399808f0bed00f60cf802a807700b4019c4530063115c002402f805636742218dbf09aa379a016c11f0057115c03d4025872a1f942c08587001900860c181271bc500765a08b39167a12ec29740119e2604940bb400f804a004400e8455010611442228021005e0b949328031002200cc8a0802d001e0084012802f05ca20d428580b1084e44ec93284b908a2007422b85c7102a456440083730592188c01540338042009401782e5106a142c93284b908a20044007801d0066171c8ac880106e6091a019c025004200bc1729265088a1144008801d08aa020c018c04b01ca1aac008402f80420094008800f003a03d4041802f01520be40b880171b6a1b3425c8e8f17e60cc405080670b2100be07a8025004207c4932402b801e004400e824701ce00ba010c4450022003c00e802d0a6e00ac01087c10d561ffc40a84ff048e1c9c3958db503fa02c406d80c7084e0c9413a82d3019100ae0088537088a1144007801d005a115404186b9005600c401980f1084e000401d83db227500ee2138a59000100ce77d84e9010d00c642c88a68057020c22a801d001e)) (q (ReplayFast.packedGroup 4 0x1e22980070629003639c800708a600a2003c67508a612e4046830107661e7a002c0050605000e06e844f0006001c00680090615001e227800d023e0b940038032801b000c22784530022005c20d80e11b6a09bc134802d097219bc05680b3023e229c006822b004a06aa016c007005a114c2278030805b113c008402b8d561f0466f401989721374010800b0032003c19886ab0f821ea458c8c410a16143c3b68729187d008626e8021001e0d6c25c87a680431374010800f8032048a005c00f00150036007800c8053003c1784025872a160200ec00f146900663378026800f14dc3378457089e00743ba80490032001a010c4b90662211200cc66f003a00643ba401d9b6a0074001844f0d6a007e0048304803b191420d840f08a6000c2278457006e03841378269003a02b405980250169007601b80170972038400e872b0d6a026c3d6401d8f860e54337808880132e6c004845317590026004801d023e007a004c00924ca12e4040801d8012499425c8021003a19d424d401d8012499441a850b004219bc1ca801d005600a417d810f09721f0c113804d0e52017c8698443011500a60049265106a142c01085510cde3bec2218028805719bc08f8393061900763df800924ca008439c8551001e1b5c00e8efa803f1efc00492650972) (q (ReplayFast.packedGroup 3 0x408f8005060a002c16a80071b6a191422f40019b6a001c08f80010cde191424480630222001a000c00b000e0014229801700361724000836b06c2004c3e1872b044e021c08586d70865002e005800d001f00045b3400d80160e3c070400b800a007a003c009000a0c14001866f073e108c5b34005800a003400380010026003400d84530016008a006c00708a600140f880090641001600382e50016114c00480051759002e3e384530cde1aac005853503c9001e01e829d0cea110c229800d000e0b94046801700321e645e98ba5003a2eec1be80cd04ae2dd2003c67508a619bc0038021001e0d7c476802b03c9) (ReplayFast.packedGroup 1 0x27089e00040078001002e12e40028453002900060028009061604940058523000a000418680030cde0be43b58b668003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31223 : (runProg 6 (evenMask 217) (s31223,get4 s31223 0) p31223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h74 h82 h84 h86 h88 h96 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u10 := (R u74 Z459 74)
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
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,Z7626,(R u1 Z3 1)⟩,⟨(R u79 Z789 79),Z4684,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1899 102),(R (R Z5372 u86 86) u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),Z6428,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3668,Z7787,(R u1 Z199 1)⟩,⟨Z1235,(R (R Z4933 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u106 (R u74 Z2172 74) 106),Z5701,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u49 Z2932 49),Z6560,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3854,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1436,(R (R Z5072 u20 20) u84 84),Z1436,Z1436⟩,⟨Z2342,Z5930,Z2342,Z2342⟩,⟨Z3111,Z6699,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4214 u20 20) u36 36) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5236 u20 20) u84 84) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2532 113),Z6090,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3238 63),Z7003,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,Z7655,(R u65 Z28 65)⟩,⟨Z960,Z4749,Z960,Z960⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5414 u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2778 u38 38),Z6463,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3726,Z261,Z261⟩,⟨(R u18 Z1293 18),Z4973,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2204,(R Z5751 u96 96),Z2204,Z2204⟩,⟨(R Z2991 u42 42),Z6588,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u74 Z499 74),Z3885,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1490,Z5114,Z1490,Z1490⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5986,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3138 63),Z6782,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z695,(R Z4312 u86 86),Z695,Z695⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5265 u20 20) u84 84) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6254,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3259 127),Z7349,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3563,Z7696,Z88⟩,⟨Z1069,(R Z4855 u96 96),Z1069,Z1069⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5547 u36 36),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2837 127),Z6498,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u74 Z1333 74),(R Z5015 u36 36),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2261,(R Z5784 u36 36),Z2261,Z2261⟩,⟨(R u63 Z3024 63),Z6619,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4056 u20 20) u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1508,(R Z5155 u36 36),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6018,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3194,Z6935,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),(R Z4432 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1800,(R (R Z5300 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2622 113),Z6292,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3291 127),Z7436,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7729,Z139⟩,⟨Z1129,(R Z4911 u36 36),Z1129,Z1129⟩,⟨Z2095,(R Z5613 u36 36),Z2095,Z2095⟩,⟨Z2886,Z6535,Z2886,Z2886⟩⟩,⟨⟨Z380,Z3814,Z380,Z380⟩,⟨Z1392,Z5047,Z1392,Z1392⟩,⟨(R u106 Z2284 106),Z5855,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3079,Z6668,Z3079,Z3079⟩⟩,⟨⟨(R u74 Z595 74),Z4116,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5195 u20 20) u84 84) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2509 49),Z6062,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3218,Z6976,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z752 79),(R Z4568 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1856 104),(R (R Z5330 u36 36) u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2684,Z6336,Z2684,Z2684⟩,⟨Z3352,Z7572,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z7635,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4700,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5379 u36 36) u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2738 113),Z6436,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3688,Z7811,(R u1 Z212 1)⟩,⟨(R Z1261 u17 17),(R Z4938 u86 86),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u106 (R u74 Z2178 74) 106),(R (R Z5712 u36 36) u96 96),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u113 Z2953 113),Z6566,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3863,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1444 u84 84),(R (R Z5078 u36 36) u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2347,Z5954,Z2347,Z2347⟩,⟨Z3115,Z6704,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4238 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,(R (R Z5244 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z6095,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),Z7011,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7678,Z35⟩,⟨(R Z965 u84 84),(R (R (R Z4774 u20 20) u36 36) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1977,Z5519,Z1977,Z1977⟩,⟨(R u102 Z2787 102),Z6475,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z275,Z3735,Z275,Z275⟩,⟨(R u18 Z1303 18),Z4977,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2225,(R Z5766 u36 36),Z2225,Z2225⟩,⟨Z3002,Z6594,Z3002,Z3002⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z3996,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1495,Z5135,Z1495,Z1495⟩,⟨(R u102 Z2383 102),Z5992,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3153 127),Z6834,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u74 Z704 74),Z4356,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u106 Z1752 106),(R (R (R Z5271 u20 20) u36 36) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2570 113),Z6263,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3263 127),Z7397,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,Z7704,(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R Z4867 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2063 104),Z5562,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2847 127),Z6512,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3771,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5019 u36 36),Z1364,Z1364⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5788 u36 36),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3049 127),Z6624,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4072,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1512,Z5170,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6023,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3199,Z6942,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z739 15),Z4460,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1815,(R (R Z5304 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z6304,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3296 127),Z7442,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3637,Z7742,(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 Z1156 88),Z4917,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2105 u42 42),Z5639,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 Z2897 104),Z6540,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z390,Z3826,Z390,Z390⟩,⟨Z1397,Z5052,Z1397,Z1397⟩,⟨Z2293,Z5859,Z2293,Z2293⟩,⟨Z3087,Z6676,Z3087,Z3087⟩⟩,⟨⟨(R u74 Z605 74),(R Z4128 u86 86),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1551 u86 86),(R (R (R Z5200 u20 20) u84 84) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2515 49),Z6068,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3222,Z6980,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z759 15),(R Z4584 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1861 104),(R Z5339 u86 86),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2695 u84 84),Z6344,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3372,Z7583,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,Z7640,(R u65 Z19 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4716,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u102 Z1957 102),(R Z5393 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2745 113),Z6442,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3703,Z7843,(R u65 Z226 65)⟩,⟨Z1274,(R Z4949 u86 86),Z1274,Z1274⟩,⟨(R u106 Z2183 106),(R (R Z5716 u36 36) u96 96),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2961,Z6571,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z3874,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z5085 u86 86),Z1452,Z1452⟩,⟨Z2358,Z5968,Z2358,Z2358⟩,⟨Z3119,Z6712,Z3119,Z3119⟩⟩,⟨⟨Z671,(R Z4260 u86 86),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5248 u20 20) u36 36) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z6234,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),Z7029,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3521,Z7683,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1023,(R (R Z4781 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z1998 u40 40),(R (R Z5532 u36 36) u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u102 Z2796 102),Z6487,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3747,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u74 Z1317 74),Z4985,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2237,(R Z5776 u36 36),Z2237,Z2237⟩,⟨(R u106 Z3007 106),Z6607,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4028,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1500,(R Z5144 u96 96),Z1500,Z1500⟩,⟨(R u106 Z2387 106),Z5999,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3164 127),Z6869,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u74 Z710 74),Z4392,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1782,(R (R (R Z5275 u20 20) u36 36) u84 84),Z1782,Z1782⟩,⟨(R Z2593 u82 82),Z6276,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3267 63),Z7425,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,Z7719,(R u65 Z116 65)⟩,⟨(R u18 Z1083 18),Z4896,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5573,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2855,Z6520,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,Z5032,Z1371,Z1371⟩,⟨Z2275,Z5828,Z2275,Z2275⟩,⟨(R u127 Z3057 127),Z6656,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z583,(R Z4084 u36 36),Z583,Z583⟩,⟨Z1516,Z5181,Z1516,Z1516⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨Z3208,Z6959,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z744 79),Z4500,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,(R (R Z5308 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2645,Z6312,Z2645,Z2645⟩,⟨Z3320,Z7478,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z185,Z3644,Z7759,Z185⟩,⟨(R u88 Z1162 88),(R (R (R Z4921 u20 20) u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),(R (R Z5653 u36 36) u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u104 Z2902 104),Z6548,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3831,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1404,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1404,Z1404⟩,⟨Z2302,Z5864,Z2302,Z2302⟩,⟨Z3096,Z6684,Z3096,Z3096⟩⟩,⟨⟨Z616,Z4160,Z616,Z616⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6078,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3226,Z6987,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z763 15),Z4634,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1868,(R (R Z5353 u36 36) u86 86),Z1868,Z1868⟩,⟨(R Z2699 u84 84),Z6406,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3392,Z7591,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,Z7646,(R u65 Z24 65)⟩,⟨(R (R Z939 u17 17) u20 20),Z4732,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5408 u86 86),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2768,Z6452,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z3719,Z7848,(R u65 Z238 65)⟩,⟨Z1286,Z4967,Z1286,Z1286⟩,⟨Z2193,(R Z5741 u96 96),Z2193,Z2193⟩,⟨(R Z2986 u42 42),Z6583,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z3880,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1479,(R Z5105 u36 36),Z1479,Z1479⟩,⟨(R Z2371 u42 42),Z5979,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3123,Z6726,Z3123,Z3123⟩⟩,⟨⟨Z691,(R Z4298 u86 86),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5257 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6246,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),Z7295,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3543,Z7691,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1048 u17 17),Z4820,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 Z2009 104),(R Z5541 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2815 63),Z6494,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u74 Z1324 74),(R Z5006 u96 96),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2242,(R Z5780 u36 36),Z2242,Z2242⟩,⟨Z3013,Z6614,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z531 15),Z4044,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,(R Z5151 u36 36),Z1504,Z1504⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6011,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3177,Z6883,Z3177,Z3177⟩⟩,⟨⟨(R u74 Z716 74),Z4412,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1788 u36 36),(R (R Z5290 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2597 49),Z6284,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3271 63),Z7430,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7724,(R u65 Z127 65)⟩,⟨(R u18 Z1094 18),(R Z4905 u86 86),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u104 Z2073 104),Z5580,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6527,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z364,Z3800,Z364,Z364⟩,⟨Z1383,Z5043,Z1383,Z1383⟩,⟨(R u106 Z2280 106),Z5833,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3071,Z6663,Z3071,Z3071⟩⟩,⟨⟨(R Z589 u10 10),Z4104,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1520,Z5187,Z1520,Z1520⟩,⟨(R Z2478 u40 40),Z6050,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3213,Z6971,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z748 79),(R Z4538 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1852,(R (R Z5312 u20 20) u84 84),Z1852,Z1852⟩,⟨(R (R Z2671 u20 20) u36 36),Z6320,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3326,Z7488,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3661,Z7771,(R Z191 u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z4927 u20 20) u36 36) u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5683,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨Z2912,Z6555,Z2912,Z2912⟩⟩,⟨⟨Z406,Z3845,Z406,Z406⟩,⟨Z1413,(R (R (R Z5063 u20 20) u36 36) u84 84),Z1413,Z1413⟩,⟨Z2315,Z5874,Z2315,Z2315⟩,⟨Z3106,Z6692,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),Z4180,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5224 u20 20) u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6084,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),Z6991,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4648,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5363 u36 36) u86 86) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2712 49),Z6412,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3403,Z7607,Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,Z7629,(R u1 Z4 1)⟩,⟨(R u79 Z791 79),Z4688,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1905 102),(R (R Z5376 u36 36) u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),Z6432,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,Z7807,(R u1 Z200 1)⟩,⟨Z1236,(R (R Z4934 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u106 (R u74 Z2175 74) 106),Z5704,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u113 Z2940 113),Z6562,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z429 u10 10),Z3859,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5074 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2343,Z5934,Z2343,Z2343⟩,⟨Z3112,Z6700,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4216 u20 20) u36 36) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6091,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3240 63),Z7004,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7661,(R u65 Z30 65)⟩,⟨Z961,Z4750,Z961,Z961⟩,⟨(R u102 Z1969 102),(R Z5416 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2779 u38 38),Z6464,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3729,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1295,Z4974,Z1295,Z1295⟩,⟨Z2212,(R Z5762 u36 36),Z2212,Z2212⟩,⟨Z2992,Z6590,Z2992,Z2992⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z3886,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1491,(R Z5127 u96 96),Z1491,Z1491⟩,⟨(R u106 Z2380 106),Z5988,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3140 63),Z6791,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z697 u10 10),Z4316,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5266 u20 20) u84 84) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6256,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3260 127),Z7351,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,Z7697,(R u1 Z89 1)⟩,⟨(R Z1070 u86 86),(R Z4862 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5548 u36 36),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2840 127),Z6500,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3764,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1336 u82 82),(R Z5016 u36 36),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5785 u36 36),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3025 63),Z6620,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4058 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1509,(R Z5156 u36 36),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6019,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,Z6936,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),Z4448,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1812,(R (R Z5301 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2623 113),Z6298,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3292 127),Z7439,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7733,Z141⟩,⟨Z1141,Z4913,Z1141,Z1141⟩,⟨Z2096,(R Z5615 u36 36),Z2096,Z2096⟩,⟨(R u88 Z2889 88),Z6536,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3816,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,Z5049,Z1393,Z1393⟩,⟨Z2286,Z5856,Z2286,Z2286⟩,⟨Z3082,Z6669,Z3082,Z3082⟩⟩,⟨⟨(R u74 Z602 74),Z4119,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R (R Z5196 u20 20) u84 84) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2510 49),Z6063,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3219,Z6977,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z753 79),(R Z4572 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1857 104),(R Z5334 u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2687,Z6338,Z2687,Z2687⟩,⟨Z3353,Z7573,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,Z7637,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4704,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5380 u36 36) u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2739 113),Z6438,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3697,Z7833,(R u1 Z213 1)⟩,⟨Z1262,(R (R Z4942 u36 36) u86 86),Z1262,Z1262⟩,⟨(R u106 (R u74 Z2180 74) 106),(R (R Z5713 u36 36) u96 96),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u113 Z2955 113),Z6567,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3864,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5082 u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2348,Z5955,Z2348,Z2348⟩,⟨Z3116,Z6706,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4240 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5245 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z6096,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),Z7026,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7679,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R Z4778 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1989,(R Z5521 u96 96),Z1989,Z1989⟩,⟨Z2790,Z6476,Z2790,Z2790⟩⟩,⟨⟨(R u102 Z277 102),Z3742,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u18 Z1306 18),Z4978,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2229,(R Z5767 u36 36),Z2229,Z2229⟩,⟨(R u106 Z3003 106),Z6595,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4000,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1496,Z5137,Z1496,Z1496⟩,⟨Z2384,Z5995,Z2384,Z2384⟩,⟨(R u127 Z3154 127),Z6837,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,Z4364,Z705,Z705⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R Z5272 u20 20) u36 36) u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2572 113),Z6264,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3264,Z7411,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,Z7706,(R u1 Z101 1)⟩,⟨Z1075,Z4879,Z1075,Z1075⟩,⟨(R u104 Z2064 104),Z5564,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2849 127),Z6515,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3773,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R Z5020 u36 36),Z1366,Z1366⟩,⟨(R u106 Z2269 106),Z5823,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3050 127),Z6626,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4076,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1513,Z5178,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6024,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3200,Z6943,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),Z4464,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R (R Z5305 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6308,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3298 127),Z7451,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z172,Z3639,Z7743,Z172⟩,⟨(R u88 Z1158 88),Z4918,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),Z5641,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2898 88),Z6545,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3827,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1398,Z5053,Z1398,Z1398⟩,⟨Z2295,Z5861,Z2295,Z2295⟩,⟨Z3088,Z6679,Z3088,Z3088⟩⟩,⟨⟨(R u74 Z606 74),Z4136,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5202 u20 20) u84 84) u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2516 49),Z6070,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3223,Z6981,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z760 15),(R Z4588 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1862 104),(R Z5348 u86 86),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2696 u84 84),Z6348,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3375,Z7584,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z7641,(R u65 Z20 65)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4720,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u102 Z1959 102),(R Z5404 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2750,Z6444,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3704,Z7844,(R u65 Z227 65)⟩,⟨Z1282,(R Z4950 u86 86),Z1282,Z1282⟩,⟨Z2189,(R Z5727 u96 96),Z2189,Z2189⟩,⟨Z2965,Z6572,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R Z5087 u86 86),Z1470,Z1470⟩,⟨Z2364,Z5970,Z2364,Z2364⟩,⟨Z3120,Z6716,Z3120,Z3120⟩⟩,⟨⟨Z679,(R Z4264 u86 86),Z679,Z679⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5253 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6236,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),Z7030,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z7685,(R u1 Z42 1)⟩,⟨Z1025,(R (R Z4782 u20 20) u84 84),Z1025,Z1025⟩,⟨(R Z2001 u40 40),(R Z5536 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2801 u86 86),Z6488,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u102 Z291 102),Z3749,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1318,Z4989,Z1318,Z1318⟩,⟨Z2238,(R Z5777 u36 36),Z2238,Z2238⟩,⟨(R u106 Z3008 106),Z6608,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z518 15),Z4032,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1501,(R Z5145 u96 96),Z1501,Z1501⟩,⟨(R u102 Z2389 102),Z6000,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3165 127),Z6874,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z711,Z4400,Z711,Z711⟩,⟨Z1783,(R (R (R Z5276 u20 20) u36 36) u84 84),Z1783,Z1783⟩,⟨Z2594,Z6278,Z2594,Z2594⟩,⟨(R u63 Z3268 63),Z7426,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7721,(R u65 Z117 65)⟩,⟨Z1085,Z4898,Z1085,Z1085⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5574,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2859,Z6522,Z2859,Z2859⟩⟩,⟨⟨Z349,Z3795,Z349,Z349⟩,⟨Z1375,Z5034,Z1375,Z1375⟩,⟨Z2276,Z5829,Z2276,Z2276⟩,⟨(R u127 Z3061 127),Z6659,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,Z4092,Z585,Z585⟩,⟨Z1517,Z5182,Z1517,Z1517⟩,⟨Z2466,Z6042,Z2466,Z2466⟩,⟨Z3210,Z6960,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z745 79),Z4508,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1849 104),(R (R Z5309 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2647,Z6314,Z2647,Z2647⟩,⟨Z3321,Z7481,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3645,Z7761,(R Z188 u84 84)⟩,⟨Z1171,(R (R Z4923 u20 20) u84 84),Z1171,Z1171⟩,⟨Z2135,(R Z5659 u96 96),Z2135,Z2135⟩,⟨(R u88 Z2903 88),Z6551,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z397 104),Z3832,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1406,(R (R Z5059 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2303,Z5865,Z2303,Z2303⟩,⟨Z3099,Z6688,Z3099,Z3099⟩⟩,⟨⟨Z618,Z4168,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6079,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3227,Z6988,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z764 15),Z4636,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R Z5359 u86 86),Z1871,Z1871⟩,⟨Z2700,Z6408,Z2700,Z2700⟩,⟨Z3395,Z7595,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7647,(R u65 Z25 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4734 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5410 u86 86),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2774 u38 38),Z6456,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z7852,(R u65 Z239 65)⟩,⟨Z1287,(R Z4968 u96 96),Z1287,Z1287⟩,⟨Z2197,(R Z5742 u96 96),Z2197,Z2197⟩,⟨(R Z2988 u42 42),Z6584,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z3881,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1480,Z5109,Z1480,Z1480⟩,⟨(R (R Z2373 u38 38) u42 42),Z5980,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3124,Z6729,Z3124,Z3124⟩⟩,⟨⟨(R Z692 u10 10),(R Z4300 u86 86),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1712,(R (R (R (R Z5258 u20 20) u36 36) u84 84) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6248,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),Z7332,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,Z7692,(R u65 Z65 65)⟩,⟨(R Z1049 u17 17),(R Z4828 u36 36),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2015,(R Z5543 u36 36),Z2015,Z2015⟩,⟨(R u63 Z2820 63),Z6495,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u74 Z1326 74),(R Z5008 u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2248,(R Z5781 u36 36),Z2248,Z2248⟩,⟨Z3018,Z6615,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),Z4048,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1505,(R Z5152 u36 36),Z1505,Z1505⟩,⟨(R u106 Z2393 106),Z6012,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3183,Z6920,Z3183,Z3183⟩⟩,⟨⟨Z717,Z4420,Z717,Z717⟩,⟨(R Z1789 u36 36),(R (R Z5291 u20 20) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2598 49),Z6286,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3272 63),Z7431,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7725,(R u65 Z128 65)⟩,⟨(R u18 Z1095 18),Z4907,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u104 Z2075 104),(R (R Z5598 u36 36) u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6528,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3808,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1388,Z5044,Z1388,Z1388⟩,⟨(R u106 Z2281 106),Z5834,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3073,Z6664,Z3073,Z3073⟩⟩,⟨⟨(R Z591 u10 10),Z4106,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1533,Z5188,Z1533,Z1533⟩,⟨(R Z2479 u40 40),Z6052,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3214,Z6972,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z749 79),(R Z4548 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1853,(R (R Z5317 u36 36) u86 86),Z1853,Z1853⟩,⟨(R (R Z2673 u20 20) u36 36),Z6328,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3327,Z7567,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3663,Z7775,(R Z192 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4929 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2168 106),Z5694,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2920 49),Z6556,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3847,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1423,(R (R Z5067 u20 20) u84 84),Z1423,Z1423⟩,⟨Z2318,Z5914,Z2318,Z2318⟩,⟨Z3107,Z6694,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z634 15),Z4184,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5225 u20 20) u36 36) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6086,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3234 63),Z6992,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4675,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),(R (R Z5367 u86 86) u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2717 49),Z6416,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3432,Z7618,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z7632,(R u1 Z5 1)⟩,⟨(R Z810 u96 96),Z4692,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u102 Z1906 102),(R (R Z5377 u36 36) u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2732 113),Z6434,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z7808,(R u1 Z201 1)⟩,⟨Z1238,(R (R Z4935 u20 20) u84 84),Z1238,Z1238⟩,⟨(R u106 Z2176 106),(R (R Z5709 u36 36) u96 96),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2947 113),Z6563,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3860,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5076 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2344,Z5942,Z2344,Z2344⟩,⟨Z3113,Z6702,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4230 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),(R (R Z5239 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),Z6092,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3244 63),Z7007,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7662,(R u65 Z32 65)⟩,⟨Z962,(R (R Z4751 u20 20) u84 84),Z962,Z962⟩,⟨(R u102 Z1970 102),(R Z5472 u36 36),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2781,Z6472,Z2781,Z2781⟩⟩,⟨⟨(R Z270 u38 38),Z3730,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u18 Z1297 18),Z4975,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2214,(R Z5763 u36 36),Z2214,Z2214⟩,⟨(R u106 Z2994 106),Z6591,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z3976,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1493,(R Z5128 u36 36),Z1493,Z1493⟩,⟨(R u106 Z2381 106),Z5990,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3151 127),Z6818,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4332 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5267 u20 20) u84 84) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2568 113),Z6260,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3261 127),Z7372,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,Z7700,(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),(R Z4864 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5549 u36 36),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2841 127),Z6504,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3765,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R Z5017 u36 36),Z1341,Z1341⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5786 u36 36),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3037 63),Z6622,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4060 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z5166,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6020,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3196,Z6937,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1813,(R (R Z5302 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u113 Z2624 113),Z6300,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3293 127),Z7440,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3633,Z7735,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),Z4915,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2099,Z5627,Z2099,Z2099⟩,⟨(R u88 Z2892 88),Z6538,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z385 88),Z3817,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨Z2287,Z5857,Z2287,Z2287⟩,⟨Z3085,Z6672,Z3085,Z3085⟩⟩,⟨⟨(R u74 Z603 74),Z4120,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1549 u96 96),(R (R (R (R Z5197 u20 20) u84 84) u86 86) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2511 49),Z6064,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3220,Z6978,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z755 79),(R Z4576 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1859,(R Z5336 u86 86),Z1859,Z1859⟩,⟨Z2690,Z6340,Z2690,Z2690⟩,⟨Z3357,Z7577,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z7638,(R u1 Z12 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),Z4708,(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5381 u36 36) u86 86),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2743 113),Z6439,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3699,Z7834,(R u65 Z221 65)⟩,⟨Z1265,(R Z4947 u86 86),Z1265,Z1265⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z5714 u36 36) u96 96),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5083 u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2351,Z5956,Z2351,Z2351⟩,⟨Z3117,Z6708,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4247 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5246 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6099,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),Z7027,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3506,Z7680,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z967 u84 84),(R (R Z4779 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1990,(R Z5522 u36 36),Z1990,Z1990⟩,⟨(R u102 Z2791 102),Z6480,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3745,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1311 u10 10),(R Z4980 u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2230,(R Z5774 u36 36),Z2230,Z2230⟩,⟨Z3004,Z6596,Z3004,Z3004⟩⟩,⟨⟨(R u74 Z506 74),(R Z4012 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1497,(R (R Z5138 u36 36) u96 96),Z1497,Z1497⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5996,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3162 127),Z6858,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4380 u96 96),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z5273 u20 20) u36 36) u84 84),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2573 113),Z6272,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3265 63),Z7423,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,Z7707,(R u1 Z104 1)⟩,⟨(R u18 Z1081 18),Z4890,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5565,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z2850 127),Z6516,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,Z5030,Z1369,Z1369⟩,⟨(R u106 Z2271 106),Z5824,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3051 127),Z6627,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,(R Z4078 u96 96),Z562,Z562⟩,⟨Z1514,Z5179,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6028,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3201,Z6944,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),Z4468,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1845 104),(R (R Z5306 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2635 113),Z6310,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,Z7459,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z174,Z3641,Z7754,Z174⟩,⟨(R u88 Z1159 88),Z4919,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),Z5645,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u88 Z2900 88),Z6546,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3829,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1400,Z5055,Z1400,Z1400⟩,⟨Z2300,Z5862,Z2300,Z2300⟩,⟨Z3091,Z6680,Z3091,Z3091⟩⟩,⟨⟨(R u74 Z607 74),Z4140,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1553,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z6071,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3224,Z6983,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z761 15),Z4628,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1863 104),(R Z5349 u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2697 u84 84),Z6402,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3378,Z7587,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z7642,(R u65 Z21 65)⟩,⟨Z917,Z4724,Z917,Z917⟩,⟨(R u102 Z1960 102),(R Z5405 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2753,Z6446,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3706,Z7845,(R u65 Z232 65)⟩,⟨Z1283,(R Z4951 u86 86),Z1283,Z1283⟩,⟨Z2191,(R Z5738 u96 96),Z2191,Z2191⟩,⟨Z2978,Z6579,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z5103,Z1471,Z1471⟩,⟨(R (R Z2369 u38 38) u42 42),Z5972,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3121,Z6719,Z3121,Z3121⟩⟩,⟨⟨Z680,(R Z4292 u86 86),Z680,Z680⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5255 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6242,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),Z7034,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3533,Z7687,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1027,(R (R Z4783 u20 20) u84 84),Z1027,Z1027⟩,⟨(R Z2002 u40 40),(R Z5538 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,Z6490,Z2806,Z2806⟩⟩,⟨⟨(R Z294 u86 86),Z3756,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u74 Z1320 74),Z4996,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2240,(R Z5778 u36 36),Z2240,Z2240⟩,⟨(R u106 Z3010 106),Z6611,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4036,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1502,(R Z5147 u96 96),Z1502,Z1502⟩,⟨Z2390,Z6007,Z2390,Z2390⟩,⟨(R u127 Z3166 127),Z6876,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u74 Z714 74),Z4404,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1786 u36 36),(R (R Z5286 u20 20) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2595 49),Z6280,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3269 63),Z7428,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7722,(R u65 Z118 65)⟩,⟨Z1086,Z4899,Z1086,Z1086⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5576,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2880 u40 40),Z6524,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z353,Z3797,Z353,Z353⟩,⟨Z1376,Z5035,Z1376,Z1376⟩,⟨Z2278,Z5830,Z2278,Z2278⟩,⟨(R u127 Z3062 127),Z6660,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z586 u10 10),Z4098,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1518,Z5183,Z1518,Z1518⟩,⟨Z2467,Z6043,Z2467,Z2467⟩,⟨Z3211,Z6961,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z746 79),Z4512,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1850 104),(R (R Z5310 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2668 u36 36),Z6316,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3324,Z7482,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z189,Z3647,Z7762,Z189⟩,⟨Z1181,(R (R Z4924 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u106 Z2164 106),(R Z5662 u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6552,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3842,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1407,(R (R Z5061 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2304,Z5868,Z2304,Z2304⟩,⟨Z3101,Z6690,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z619 15),Z4172,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6080,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3228,Z6989,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z765 15),Z4640,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,(R Z5360 u86 86),Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3397,Z7596,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7648,(R u65 Z26 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4741 u36 36),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5411 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2776 u38 38),Z6459,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z244,Z3724,Z244,Z244⟩,⟨Z1288,(R Z4969 u36 36),Z1288,Z1288⟩,⟨Z2198,(R Z5747 u96 96),Z2198,Z2198⟩,⟨(R Z2989 u42 42),Z6586,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z3883,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1481,Z5110,Z1481,Z1481⟩,⟨(R (R Z2374 u38 38) u42 42),Z5983,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3127 63),Z6777,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z693 u10 10),(R Z4306 u86 86),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5260 u20 20) u84 84) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6250,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3257 127),Z7338,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3557,Z7693,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1063,(R (R Z4849 u36 36) u96 96),Z1063,Z1063⟩,⟨Z2029,(R Z5545 u36 36),Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6496,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3761,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1327,(R Z5010 u96 96),Z1327,Z1327⟩,⟨Z2249,(R Z5782 u36 36),Z2249,Z2249⟩,⟨(R u63 Z3019 63),Z6616,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4052,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1506,(R Z5153 u36 36),Z1506,Z1506⟩,⟨(R u102 Z2394 102),Z6014,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3184,Z6927,Z3184,Z3184⟩⟩,⟨⟨Z721,Z4424,Z721,Z721⟩,⟨Z1791,(R (R Z5298 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u49 Z2610 49),Z6288,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3273 63),Z7432,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7726,(R u65 Z129 65)⟩,⟨Z1096,Z4909,Z1096,Z1096⟩,⟨(R u104 Z2081 104),(R Z5606 u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6532,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3810,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1389,Z5045,Z1389,Z1389⟩,⟨(R u106 Z2282 106),Z5853,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3074,Z6666,Z3074,Z3074⟩⟩,⟨⟨(R u74 Z593 74),Z4108,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1536,Z5189,Z1536,Z1536⟩,⟨(R u104 Z2498 104),Z6056,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3216,Z6973,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z750 79),(R Z4560 u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1854,(R Z5328 u86 86),Z1854,Z1854⟩,⟨Z2678,Z6332,Z2678,Z2678⟩,⟨Z3328,Z7568,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z193 u84 84),Z3665,Z7782,(R Z193 u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4931 u20 20) u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5696,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u49 Z2921 49),Z6558,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3848,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1424,(R (R Z5069 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2319,Z5915,Z2319,Z2319⟩,⟨Z3108,Z6695,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),Z4188,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1619,(R (R Z5231 u20 20) u84 84),Z1619,Z1619⟩,⟨(R u113 Z2530 113),Z6087,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3235 63),Z6995,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4676,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),(R (R Z5369 u86 86) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),Z6418,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3433,Z7622,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z7633,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4696,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R (R Z5378 u36 36) u86 86),Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z6435,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,Z7809,(R u1 Z206 1)⟩,⟨(R Z1260 u17 17),(R (R Z4936 u20 20) u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R (R Z5711 u36 36) u96 96),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u113 Z2952 113),Z6564,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3861,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1443 u96 96),(R (R Z5077 u86 86) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2345,Z5950,Z2345,Z2345⟩,⟨Z3114,Z6703,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4232 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R (R Z5243 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2535 113),Z6094,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3245 63),Z7008,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z7673,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4773 u20 20) u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1975 102),(R Z5510 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2782 102),Z6474,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3733,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u18 Z1299 18),Z4976,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2224,(R Z5764 u36 36),Z2224,Z2224⟩,⟨(R u106 Z2997 106),Z6592,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z3980,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1494,Z5134,Z1494,Z1494⟩,⟨(R u102 Z2382 102),Z5991,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3152 127),Z6824,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u74 Z703 74),Z4340,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R (R Z5269 u20 20) u36 36) u84 84),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2569 113),Z6262,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3262 127),Z7390,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,Z7701,(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R Z4866 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2062 104),(R Z5550 u36 36),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2846 127),Z6511,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3767,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,(R Z5018 u36 36),Z1343,Z1343⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5787 u36 36),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3045 127),Z6623,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4068,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1511,Z5168,Z1511,Z1511⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6022,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3197,Z6941,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),Z4456,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1814,(R (R Z5303 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z6301,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),Z7441,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3635,Z7740,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),Z4916,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),Z5628,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6539,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3823,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1395,Z5051,Z1395,Z1395⟩,⟨Z2288,Z5858,Z2288,Z2288⟩,⟨Z3086,Z6675,Z3086,Z3086⟩⟩,⟨⟨(R u74 Z604 74),(R (R Z4124 u20 20) u84 84),(R u74 Z604 74),(R u74 Z604 74)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2514 49),Z6066,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3221,Z6979,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z757 79),(R Z4580 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1860,(R Z5337 u86 86),Z1860,Z1860⟩,⟨Z2694,Z6342,Z2694,Z2694⟩,⟨Z3359,Z7578,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3460,Z7639,(R (R u1 Z18 1) u17 17)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4712,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5391 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2744 113),Z6440,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3701,Z7836,(R u65 Z225 65)⟩,⟨Z1273,(R Z4948 u86 86),Z1273,Z1273⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z5715 u36 36) u96 96),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u113 Z2958 113),Z6570,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z5084 u86 86),Z1447,Z1447⟩,⟨Z2352,Z5966,Z2352,Z2352⟩,⟨Z3118,Z6711,Z3118,Z3118⟩⟩,⟨⟨Z669,(R (R Z4252 u20 20) u84 84),Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5247 u20 20) u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6100,Z2541,Z2541⟩,⟨(R u127 Z3250 127),Z7028,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7681,(R u1 Z39 1)⟩,⟨Z969,(R (R Z4780 u20 20) u84 84),Z969,Z969⟩,⟨Z1993,Z5531,Z1993,Z1993⟩,⟨(R u102 Z2793 102),Z6484,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z284,Z3746,Z284,Z284⟩,⟨Z1315,(R Z4981 u36 36),Z1315,Z1315⟩,⟨Z2236,(R Z5775 u36 36),Z2236,Z2236⟩,⟨(R u106 Z3005 106),Z6600,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,⟨Z1499,(R Z5142 u96 96),Z1499,Z1499⟩,⟨(R u106 Z2386 106),Z5998,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3163 127),Z6861,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4384 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1765,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6275,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),Z7424,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7718,(R u65 Z115 65)⟩,⟨(R u18 Z1082 18),Z4892,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5572,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z2852 127),Z6519,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3793,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,Z5031,Z1370,Z1370⟩,⟨(R u106 Z2272 106),Z5826,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3056 127),Z6628,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,(R Z4080 u96 96),Z565,Z565⟩,⟨Z1515,Z5180,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6038,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3203,Z6945,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),Z4492,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1847,(R (R Z5307 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u113 Z2636 113),Z6311,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,Z7460,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z176,Z3642,Z7758,Z176⟩,⟨(R u88 Z1161 88),Z4920,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),Z5648,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6547,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3830,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1401,Z5056,Z1401,Z1401⟩,⟨Z2301,Z5863,Z2301,Z2301⟩,⟨Z3094,Z6683,Z3094,Z3094⟩⟩,⟨⟨Z611,(R Z4152 u36 36),Z611,Z611⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2521 49),Z6072,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3225,Z6986,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z762 15),Z4632,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1864,(R (R Z5352 u86 86) u96 96),Z1864,Z1864⟩,⟨(R Z2698 u84 84),Z6404,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3380,Z7588,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z7643,(R u65 Z23 65)⟩,⟨(R (R Z938 u17 17) u20 20),Z4728,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5407 u86 86),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2762,Z6448,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z237 65),Z3716,Z7846,(R u65 Z237 65)⟩,⟨Z1285,Z4966,Z1285,Z1285⟩,⟨Z2192,(R Z5739 u96 96),Z2192,Z2192⟩,⟨Z2983,Z6580,Z2983,Z2983⟩⟩,⟨⟨(R u74 Z486 74),Z3879,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1478,(R Z5104 u96 96),Z1478,Z1478⟩,⟨(R (R Z2370 u38 38) u42 42),Z5978,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3122,Z6720,Z3122,Z3122⟩⟩,⟨⟨Z686,(R Z4296 u86 86),Z686,Z686⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5256 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6244,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3254 127),Z7036,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,Z7688,(R u65 Z62 65)⟩,⟨(R Z1046 u17 17),(R (R Z4789 u36 36) u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 Z2004 104),(R Z5540 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),Z6492,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨Z1321,(R (R Z5002 u36 36) u96 96),Z1321,Z1321⟩,⟨Z2241,(R Z5779 u36 36),Z2241,Z2241⟩,⟨(R u106 Z3011 106),Z6612,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z525 15),Z4040,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1503,(R Z5149 u36 36),Z1503,Z1503⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6008,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3175,Z6881,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z715 74),Z4408,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1787 u36 36),(R (R Z5288 u20 20) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2596 49),Z6282,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3270 63),Z7429,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7723,(R u65 Z126 65)⟩,⟨(R u18 Z1093 18),(R (R Z4904 u20 20) u84 84),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5577,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2881 u24 24),Z6526,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨Z1382,Z5042,Z1382,Z1382⟩,⟨(R u106 Z2279 106),Z5832,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u127 Z3063 127),Z6662,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4100,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1519,Z5185,Z1519,Z1519⟩,⟨Z2477,Z6044,Z2477,Z2477⟩,⟨Z3212,Z6970,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4514 u36 36) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1851 104),(R (R Z5311 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6318,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3325,Z7486,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3651,Z7768,(R Z190 u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z4926 u20 20) u84 84) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2165 106),(R Z5667 u36 36),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6554,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3843,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1410,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1410,Z1410⟩,⟨Z2313,Z5870,Z2313,Z2313⟩,⟨Z3105,Z6691,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z621 15),Z4176,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5222 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6083,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3229,Z6990,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z766 15),Z4644,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),(R Z5362 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),Z6411,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3399,Z7604,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,Z7652,(R u65 Z27 65)⟩,⟨(R Z943 u17 17),Z4746,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5412 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2777 u38 38),Z6460,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z247,Z3725,Z247,Z247⟩,⟨(R u18 Z1290 18),Z4971,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2203,(R Z5749 u96 96),Z2203,Z2203⟩,⟨(R Z2990 u42 42),Z6587,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z3884,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1482,Z5111,Z1482,Z1482⟩,⟨(R u106 Z2375 106),Z5984,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3128 63),Z6781,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4308 u86 86),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5264 u20 20) u84 84) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2549 49),Z6252,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3258 127),Z7348,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3559,Z7695,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1064,(R Z4853 u96 96),Z1064,Z1064⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5546 u36 36),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2834 127),Z6497,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3762,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u74 Z1330 74),(R Z5013 u36 36),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2252,(R Z5783 u36 36),Z2252,Z2252⟩,⟨(R u63 Z3023 63),Z6618,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4054 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1507,(R Z5154 u36 36),Z1507,Z1507⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨Z3189,Z6934,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z727 15),(R Z4428 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,(R (R Z5299 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2621 113),Z6290,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3274 63),Z7433,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7727,(R u65 Z130 65)⟩,⟨(R Z1100 u24 24),(R Z4910 u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2083,(R Z5611 u36 36),Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),Z6534,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3813,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1390,Z5046,Z1390,Z1390⟩,⟨(R u106 Z2283 106),Z5854,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3075,Z6667,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z594 74),Z4112,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1545,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1545,Z1545⟩,⟨Z2503,Z6060,Z2503,Z2503⟩,⟨Z3217,Z6974,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z751 79),(R Z4566 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1855 104),(R (R Z5329 u86 86) u96 96),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2681,Z6335,Z2681,Z2681⟩,⟨Z3351,Z7569,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z194,Z3666,Z7786,Z194⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4932 u20 20) u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5699,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u49 Z2929 49),Z6559,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3849,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1430,(R (R Z5071 u20 20) u84 84),Z1430,Z1430⟩,⟨Z2339,Z5922,Z2339,Z2339⟩,⟨Z3110,Z6696,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4212 u20 20) u84 84) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1627 u24 24),(R (R Z5234 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),Z6088,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3237 63),Z6999,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4680,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,(R (R Z5370 u86 86) u96 96),Z1897,Z1897⟩,⟨Z2724,Z6420,Z2724,Z2724⟩,⟨Z3434,Z7623,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31223 ok31223)
