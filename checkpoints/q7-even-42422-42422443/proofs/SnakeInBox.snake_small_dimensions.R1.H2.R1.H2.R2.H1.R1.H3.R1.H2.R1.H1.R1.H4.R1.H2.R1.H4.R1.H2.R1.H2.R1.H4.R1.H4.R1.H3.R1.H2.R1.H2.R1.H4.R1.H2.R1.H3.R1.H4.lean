import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s39301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 9002812830075578630164) (lf 57349)) (node (lf 4362346521) (lf 8264843985735028801552) (lf 8707809066472044118084) (lf 4362346521)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868452) (lf 122608700555332) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476787339) (lf 3539291) (lf 765703202024013862) (lf 11476787339)) (node (lf 15906349227) (lf 6715317487938654404632) (lf 15906349227) (lf 15906349227)) (node (lf 981902380672499858) (lf 9150666042126304673878) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549875) (lf 122610311200856) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422740499) (lf 878307490117713936) (lf 945849386142416938) (lf 3422740499)) (node (lf 1499191) (lf 1134992876326158364) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 76972190007308) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019261) (lf 9002839845076273135624) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361555) (lf 963877534855512118) (lf 9002920936257845018680) (lf 10537361555)) (node (lf 1548475) (lf 1135009369000722472) (lf 1548475) (lf 1548475)) (node (lf 1925315) (lf 1004406082405629994) (lf 1925315) (lf 1925315)) (node (lf 9482761497348356702400) (lf 9002839847275296391180) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 106662426919046) (lf 3326269) (lf 7748479269057321205780) (lf 106662426919046)) (node (lf 319523) (lf 7084333429808762830864) (lf 990900775847395398) (lf 319523)) (node (lf 15906463941) (lf 9150548933142830039098) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 1004423676470984774) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 3228009) (lf 9002857875967457067046) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 1134990677302902808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241853461) (lf 860280996443275272) (lf 6241853461) (lf 6241853461)) (node (lf 16577880247) (lf 1062977062656868447) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 963877532842246168) (lf 7748479285549995622450) (lf 10182728842672787832836)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 1004396185324437524) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 1044909887320621064) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127537679366701088780) (lf 1080969471201927232) (lf 9003056044246666379320) (lf 85837127537679366701088780)) (node (lf 516155) (lf 1117010363385823272) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 882810542271004722) (lf 16577798375) (lf 16577798375)) (node (lf 3391755) (lf 990868890010124300) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 891794095449096212) (lf 13355786375)) (node (lf 126455515504774) (lf 9150422809263519252496) (lf 120952453791824) (lf 126455515504774)) (node (lf 44535523106831) (lf 8855401031261475225664) (lf 44535523106831) (lf 44535523106831)) (node (lf 70926084186193) (lf 1044946171204460618) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9731956871) (lf 3277173) (lf 9002956955159259398182) (lf 9731956871)) (node (lf 11289668611578869858322) (lf 9150422813661565763608) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 103367511432038939215151174) (lf 1044940126038065160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 6936642379230459625480) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642899) (lf 107214061027368) (lf 9002956961756329164850) (lf 14429642899)) (node (lf 136902151184567) (lf 8855401011470265925660) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 81370236452884) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 6789068428839538032652) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615890572) (lf 1135024766928781398) (lf 8560199080687033729084) (lf 8117414157133615890572)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 105015709204536) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424537) (lf 6789149498030877360148) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061028098951421956) (lf 3244369) (lf 945837291514511380) (lf 9740061028098951421956)) (node (lf 10994736881380318601250) (lf 8265105194513416765456) (lf 1044956066809086040) (lf 10994736881380318601250)) (node (lf 62127843434513) (lf 8855419053356566134862) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 129755190755408) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435957261) (lf 3539325) (lf 7231970447087142141994) (lf 5435957261)) (node (lf 1548467) (lf 9150548914451132366872) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 846753702135431180) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 8117333079141820743688) (lf 8389615707) (lf 8389615707))) (node (node (lf 84122774184073) (lf 138546786926627) (lf 8560136028093227171896) (lf 84122774184073)) (node (lf 138001260109995) (lf 963865983540641832) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 860280998456541222) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 8707610877302113878028) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 7084234350616960499728) (lf 9003002003250161090620) (lf 1269911)) (node (lf 15503843527) (lf 9150666020136072118318) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 1044940129527726140) (lf 16040960235) (lf 16040960235)) (node (lf 3227943) (lf 765693305882492948) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548869) (lf 3424567) (lf 7453313349478921994260) (lf 548869)) (node (lf 6510092321) (lf 783705503087001616) (lf 1062957271447437380) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 9150666024534118629430) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941739) (lf 1044942872669577284) (lf 1941739) (lf 1941739))) (node (node (lf 13624500363) (lf 3440993) (lf 6936804525309719674918) (lf 13624500363)) (node (lf 1941645) (lf 9150287705672744402968) (lf 1941645) (lf 1941645)) (node (lf 6241853523) (lf 9298167939321234718810) (lf 6241853523) (lf 6241853523)) (node (lf 8121147507) (lf 129755190755416) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 1062942977796276266) (lf 10134659219)) (node (lf 65424767508519) (lf 8264925057125391384604) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 1044912086343737356) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 7748479262460251439112) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 878307492936286266) (lf 1044936275599687736) (lf 12550627475)) (node (lf 16980091067) (lf 1008911876090232872) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 105014769614890) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 8560136003903971360780) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 8707709960891962720276) (lf 1409392645)) (node (lf 30239724216359) (lf 8264925050528321617936) (lf 111056580640842) (lf 30239724216359)) (node (lf 15906463885) (lf 9298167921729048674362) (lf 15906463885) (lf 15906463885)) (node (lf 16175194287) (lf 1062972120894373958) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155211) (lf 3178861) (lf 882796792335859750) (lf 1155211)) (node (lf 4362461201) (lf 8264925054926368129048) (lf 4362461201) (lf 4362461201)) (node (lf 7852499013) (lf 882810539452432392) (lf 7852499013) (lf 7852499013)) (node (lf 9150697582724241866934) (lf 1099008059235991647) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537345173) (lf 1116999920173121560) (lf 8560172053591711318066) (lf 10537345173)) (node (lf 31339772715033) (lf 8043645193033766928412) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218715) (lf 828743701672427540) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872510601273245884) (lf 990866690986934280) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506572230805) (lf 963883583041880142) (lf 882808886426894396) (lf 121506572230805)) (node (lf 1564859) (lf 1117015860944044072) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 105015306551346) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 945832893468000268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 9002902902068126203924) (lf 13356032135)) (node (lf 2751782921) (lf 8043645186436697161744) (lf 1044956066809086032) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 8855446067257749012544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 1098989367538212938) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 3408249) (lf 1098969576328855590) (lf 13892706443)) (node (lf 12282388627) (lf 8265006119719660945432) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 1062972116733624328) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 666607517547266056) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1253401) (lf 105557613084712) (lf 1098976173398622258) (lf 1253401)) (node (lf 16711622809) (lf 8855419025868775440412) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 105013293285396) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 666609716033650700) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 1117015865977405536) (lf 1044938474622943292) (lf 221207)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1098983324787834936) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 747678907372978196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 83572548509830) (lf 3391829) (lf 990873288056700948) (lf 83572548509830)) (node (lf 11745452171) (lf 8265123208911926280208) (lf 1099005860212703320) (lf 11745452171)) (node (lf 1513271052884099088) (lf 9150593980134220103758) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315731) (lf 134155384815696) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 3441023) (lf 882798990822244394) (lf 79724190736521)) (node (lf 2007219) (lf 9150666008041444212760) (lf 2007219) (lf 2007219)) (node (lf 8120901657) (lf 1004410478438940684) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 8117369107938839773192) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094446217) (lf 878304193596047406) (lf 882806687403638840) (lf 101715094446217)) (node (lf 9224227824150620029082) (lf 1135002771930857512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 1004410480183771174) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 765688908372852748) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 8264825971336519286800) (lf 891820483728162884) (lf 1237135)) (node (lf 118211393151111) (lf 9297996782744185028662) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 891820491177246788) (lf 16040943819) (lf 16040943819)) (node (lf 3195179) (lf 8560054943508725055508) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3326265) (lf 8117396136133673811988) (lf 548875)) (node (lf 15100813469) (lf 927820693310341136) (lf 8707908145663846449220) (lf 15100813469)) (node (lf 15772377291) (lf 8265006138411358617658) (lf 15772377291) (lf 15772377291)) (node (lf 2072813) (lf 1098986074036666436) (lf 2072813) (lf 2072813))) (node (node (lf 15944059559941) (lf 3539297) (lf 828753596807315494) (lf 15944059559941)) (node (lf 7449468971) (lf 837753097467265048) (lf 7449468971) (lf 7449468971)) (node (lf 6241804357) (lf 9298276029010826690656) (lf 6241804357) (lf 6241804357)) (node (lf 7986896951) (lf 134148203995224) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 1135014318145765392) (lf 8707908131370195288106) (lf 12013723795)) (node (lf 101717107859607) (lf 6863008536317934354460) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1062926485121916940) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8707709954294892953608) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 1008913531397734458) (lf 9002956965054864048184) (lf 14698373275)) (node (lf 16980123837) (lf 963883575726948392) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 122606955724842) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8560172032700990390284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 882786896194338836) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 7084369458605781860368) (lf 945866978328461386) (lf 88859811084653856798556166)) (node (lf 15906611341) (lf 7896134310629814681664) (lf 15906611341) (lf 15906611341)) (node (lf 16040911023) (lf 122609103142986) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286285) (lf 3309933) (lf 891803991590617126) (lf 1286285)) (node (lf 7583834153) (lf 7084369463003828371480) (lf 7583834153) (lf 7583834153)) (node (lf 12544308438262711205956) (lf 74773166686216) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 66528306077785) (lf 6936606350433440595976) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838675991) (lf 878307490923020316) (lf 909824986633027634) (lf 5838675991)) (node (lf 66524816023593) (lf 9298023790048298139676) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980386013) (lf 1004406080929234964) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 8707854069482969071624) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682637) (lf 1080977173353726030) (lf 8560172059089269456956) (lf 121506840682637)) (node (lf 4362575929) (lf 1135043453861691432) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266164902) (lf 1099000916571226162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 1062926485121859596) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293831) (lf 3342667) (lf 8707773011286746021908) (lf 22541129293831)) (node (lf 57727112241161) (lf 9298023783451228373008) (lf 1099005860212703312) (lf 57727112241161)) (node (lf 131405532684431) (lf 9298239982621621616704) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541480) (lf 5906235455) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 9003074048749571244070) (lf 7600842263877932630150)) (node (lf 16308920467) (lf 7896134288639582126104) (lf 16308920467) (lf 16308920467)) (node (lf 999917328870719638) (lf 1004384090159480844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284712) (lf 9002677715489687502856) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 48929945329673) (lf 119859854393384) (lf 9003074055346641010738) (lf 48929945329673)) (node (lf 33539064487979) (lf 9298167905236374257692) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537232) (lf 1044940126843371540) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023615) (lf 8559955859918876213260) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 1135039060579942512) (lf 8117513251714218213436) (lf 778263)) (node (lf 1613893) (lf 9150512897748741242926) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 105015977574460) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359007) (lf 8560036929110215540756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3408215) (lf 8560280123490093989908) (lf 2885787659)) (node (lf 15771984011) (lf 8855446040869469945872) (lf 9003074085033454960744) (lf 15771984011)) (node (lf 7718264915) (lf 9298276019115222040654) (lf 7718264915) (lf 7718264915)) (node (lf 2007157) (lf 1004423677276291154) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 107215269134371) (lf 9002893906963499352106) (lf 79724123619464)) (node (lf 1515669) (lf 819740897712603164) (lf 1515669) (lf 1515669)) (node (lf 51133398278219) (lf 1004413776973873164) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 7305739390291907379208) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302635278484) (lf 927848737299611694) (lf 8560172056890246201400) (lf 828750302635278484)) (node (lf 35738222026781) (lf 1008906378532012072) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 105014501244966) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 8560090967907697573900) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826959) (lf 702640709391581200) (lf 8560199085085080240196) (lf 1826959)) (node (lf 15637995657) (lf 9150449851752004452406) (lf 15637995657) (lf 15637995657)) (node (lf 15772246187) (lf 909834883244310596) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 6936777493816350752788) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 7231970434992514236436) (lf 1597575)) (node (lf 12953329809) (lf 1116971880478474256) (lf 1062958370958999622) (lf 12953329809)) (node (lf 129206509461643) (lf 8265069188806141919290) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211023) (lf 1004418178912763974) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094371930122) (lf 3309923) (lf 7231970444888118886438) (lf 1206980094371930122)) (node (lf 855780147877691534) (lf 981868287690604568) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5570600981) (lf 860264503768612872) (lf 5570600981) (lf 5570600981)) (node (lf 16712130791) (lf 1062972122370768988) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 878301993096364056) (lf 828760193340211250) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 9297978754052024352796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 1099000914021089292) (lf 8389369947) (lf 8389369947)) (node (lf 139104664527069) (lf 9002893888271801679880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537050976269) (lf 963877535526600768) (lf 1098979471933505592) (lf 33537050976269)) (node (lf 1548445) (lf 1117005965339246632) (lf 1548445) (lf 1548445)) (node (lf 7047274567) (lf 1098983323848310826) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 909804096448970764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 8560172037099036901396) (lf 4765048839)) (node (lf 127005338427527) (lf 9150404794865009737744) (lf 1098989367538155594) (lf 127005338427527)) (node (lf 129757137682572) (lf 9150512907644345892928) (lf 129757137682572) (lf 129757137682572)) (node (lf 62129856946281) (lf 122609103208522) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723147) (lf 3482023) (lf 1062940778772955174) (lf 5301723147)) (node (lf 1369155862459121680) (lf 9150404799263056248856) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 48934106587207) (lf 74773166751752) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 8559919828922833928200) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10268893319) (lf 1080971123422527516) (lf 97862441107506) (lf 10268893319)) (node (lf 11511308769138242289688) (lf 8855364982673246896156) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1826911) (lf 891794096455729172) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 9003074032256896827400) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117288054694580748428) (lf 1008923977362178134) (lf 891816086218522684) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 8264979110216524578862) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642341) (lf 945860937456959544) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 8707908114877520871436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9739988966106397196292) (lf 3490127) (lf 990873288056635412) (lf 9739988966106397196292)) (node (lf 57728185999369) (lf 8855364976076177129488) (lf 1062964968028831826) (lf 57728185999369)) (node (lf 1071978770998018190) (lf 8855401038958056620110) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 120952655151184) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898505) (lf 3391869) (lf 828755795293700138) (lf 44531361898505)) (node (lf 12685090995) (lf 9298086838244058185752) (lf 12685090995) (lf 12685090995)) (node (lf 6510288983) (lf 1004396184787566604) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410315186360) (lf 747672310840082440) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84628054144109948558278664) (lf 131954482479144) (lf 846777890384609336) (lf 84628054144109948558278664)) (node (lf 94902964506261946789871642) (lf 819750793317302312) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471083827036192) (lf 1062972117538930708) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105473) (lf 747674509326467084) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 684626310882066448) (lf 1062952873400926268) (lf 1319063)) (node (lf 12027664488512300269574) (lf 9298140893534214635566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742795) (lf 1004418178241675324) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 6789167512429386874900) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3359067) (lf 9003056024455457079316) (lf 9597722763)) (node (lf 1548459) (lf 9298239956233342550032) (lf 1548459) (lf 1548459)) (node (lf 120410953375891) (lf 9298140915524447191126) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389566565) (lf 1098993765584724050) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 878301992559493136) (lf 93464394596394) (lf 1204243)) (node (lf 2007229) (lf 963856087935942684) (lf 2007229) (lf 2007229)) (node (lf 104576584825608357357961242) (lf 945860934504169484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 828737104132898824) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 1135014320159031342) (lf 891813887195267128) (lf 1269787)) (node (lf 1423205656064114716) (lf 864793387331960872) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925351) (lf 1062954526560845862) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 828739302619283468) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830097) (lf 7084252365015470014480) (lf 1062957271447371844) (lf 2214830097)) (node (lf 127556637982856) (lf 8265069186607118663734) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788193594314408036) (lf 945863686705791044) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326257) (lf 801722103438393364) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3309875) (lf 6936804515414115024916) (lf 90117)) (node (lf 6509830169) (lf 8855139796094808195088) (lf 9002956971651933814852) (lf 6509830169)) (node (lf 12175328519692063694914) (lf 9150548930943806783542) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177963) (lf 990899676537126980) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 3318163) (lf 6789203551122010554406) (lf 13624270987)) (node (lf 15906201741) (lf 6862891440528599253016) (lf 15906201741) (lf 15906201741)) (node (lf 1089988771729391762) (lf 9298239994716249522262) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980582645) (lf 127556167467096) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422773267) (lf 927848735286345744) (lf 9002956957358282653738) (lf 3422773267)) (node (lf 31339772796967) (lf 6715398554930970476572) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 122604942458892) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 7231970428395444469768) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 1008913531129298998) (lf 945857082321141816) (lf 10537361547)) (node (lf 12685107357) (lf 927847081589604392) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 882798990016897066) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 7231970430594467725324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3350935) (lf 846758099712180244) (lf 872488965)) (node (lf 352291) (lf 7600842263873569800208) (lf 1044943972181147718) (lf 352291)) (node (lf 13624713357) (lf 9150566947541339553850) (lf 13624713357) (lf 13624713357)) (node (lf 16175194347) (lf 1044943978019749958) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940491) (lf 3260777) (lf 7453367402570055188518) (lf 9731940491)) (node (lf 4362461225) (lf 7084333434206809341976) (lf 4362461225) (lf 4362461225)) (node (lf 7852466245) (lf 860285394489851912) (lf 7852466245) (lf 7852466245)) (node (lf 16577781975) (lf 1099005865245966440) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 981891931351760920) (lf 846774592386596914) (lf 86321931657363)) (node (lf 35737953558569) (lf 9297996768450533867548) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 1004400583371014164) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 1062924286098538504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280084) (lf 1080971125838446656) (lf 9003074058645175894072) (lf 85837127663781805736280084)) (node (lf 516151) (lf 1080983764853276712) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 1004410480989077554) (lf 15638257863) (lf 15638257863)) (node (lf 3457291) (lf 1044912086343876620) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 891794095985967124) (lf 11208351879)) (node (lf 126456052375686) (lf 9297996761853464100880) (lf 127550328864848) (lf 126456052375686)) (node (lf 100949364644900102929465414) (lf 9150548936441364922432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194641) (lf 1062960575552520266) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745239183) (lf 3309941) (lf 990883183661350950) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 9297996766251510611992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103366625961301253300994070) (lf 1044909887320743944) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955257345633878072) (lf 7231790284410349322248) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282159239) (lf 107214597963816) (lf 990889780731117618) (lf 12282159239)) (node (lf 136901614297241) (lf 9150548916650155622428) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 122605479264276) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 6936642381429482881036) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 1008926176385433690) (lf 9002920938456868274236) (lf 270363)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 101161445818424) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490073) (lf 6936723450620822208532) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9731907719) (lf 3293521) (lf 8117513229723985657876) (lf 9731907719)) (node (lf 10994736874783047434250) (lf 8855401004873196158992) (lf 1062970465587003480) (lf 10994736874783047434250)) (node (lf 62128917192721) (lf 9150566958536455831630) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 129749620613200) (lf 16443662515) (lf 16443662515))) (node (node (lf 44532435656713) (lf 3359103) (lf 846770194340085802) (lf 44532435656713)) (node (lf 12685041813) (lf 9298122867041077215256) (lf 12685041813) (lf 12685041813)) (node (lf 66526426882073) (lf 1004406080392364044) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 6789203534629336137736) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094462601) (lf 138546787147816) (lf 8707709980683172020280) (lf 101715094462601)) (node (lf 138001260044443) (lf 1008901980485435432) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564941984) (lf 860285396503117862) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 9002758782482003574796) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 7600743184681767469072) (lf 8707908141265799938108) (lf 1269903)) (node (lf 13893165191) (lf 9298239972726016966702) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 1062972120223285308) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 7748398204264028389396) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3506487) (lf 828743700665794580) (lf 90119)) (node (lf 10805813401) (lf 819734300642836496) (lf 1098986069003272260) (lf 10805813401)) (node (lf 14698537163) (lf 9298239977124063477814) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 1062957277017636932) (lf 16980517101) (lf 16980517101))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7231952430489609371686) (lf 7453250302387237781643)) (node (lf 129754989936780) (lf 9297861658262689251352) (lf 129754989936780) (lf 129754989936780)) (node (lf 5973368901) (lf 9298239996915272777818) (lf 5973368901) (lf 5973368901)) (node (lf 8121147495) (lf 129749620613208) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 1080943082922860560) (lf 1098971775352111146) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8855220867485170778140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1044940126306500620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 846751502642413576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 927848738104918074) (lf 1062950674377605176) (lf 14698111123)) (node (lf 139100906021021) (lf 1080969471201902632) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 945860936517435434) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 9002857861673805905932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 9002857866071852417044) (lf 4630618117)) (node (lf 30239724199943) (lf 8855220860888101011472) (lf 1044946171204337738) (lf 30239724199943)) (node (lf 15906611397) (lf 9150666026733141884986) (lf 15906611397) (lf 15906611397)) (node (lf 16040943823) (lf 1098987168514957382) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537279629) (lf 3195245) (lf 8560172046994641551398) (lf 10537279629)) (node (lf 7583834159) (lf 8855220865286147522584) (lf 7583834159) (lf 7583834159)) (node (lf 6241689621) (lf 891817738707189768) (lf 6241689621) (lf 6241689621)) (node (lf 2039929) (lf 1099008066416705644) (lf 2039929) (lf 2039929))) (node (node (lf 85772108734610) (lf 1135014318682636312) (lf 8707746006181656166450) (lf 85772108734610)) (node (lf 66524279136297) (lf 8265006121918684200988) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977949) (lf 846758098034458644) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 1044909887320686600) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230797) (lf 981897981551394894) (lf 7748515319844572790844) (lf 121506572230797)) (node (lf 1564855) (lf 1135030259721961512) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 122607492595762) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 9002956940865608237068) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 909808493958610964) (lf 7305658333200028598407)) (node (lf 7046766631) (lf 8265006115321614434320) (lf 1062970465587003472) (lf 7046766631)) (node (lf 100949364644899552838074382) (lf 9150593972437638709312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153054011731837160) (lf 1099000918181838922) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 3424633) (lf 8707854085975643488294) (lf 11745222791)) (node (lf 16308953267) (lf 8855301930079440338968) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 1098953083654496264) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 8117233999950018412552) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13745439023113) (lf 107215269134376) (lf 8560280139982768406578) (lf 13745439023113)) (node (lf 136902151184537) (lf 9298140883638609985564) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 81370236518420) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 7748299120674179547148) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 1135030264486920288) (lf 1062952873400860732) (lf 221199)) (node (lf 1630403) (lf 7896134300734210031662) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 1099000916973879352) (lf 16175145191) (lf 16175145191)) (node (lf 3440925) (lf 7748380189865518874644) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3424597) (lf 1044916484390453268) (lf 1138699)) (node (lf 15772016811) (lf 8855419019271705673744) (lf 1099008059235991640) (lf 15772016811)) (node (lf 1513271053890756624) (lf 9298167932724164952142) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846315699) (lf 115461539430482) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 3473791) (lf 882798991359115306) (lf 88520417976457)) (node (lf 16443138197) (lf 9298239960631389061144) (lf 16443138197) (lf 16443138197)) (node (lf 66526963769369) (lf 891817738975625228) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599003) (lf 9002812823478508863496) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349897) (lf 864786790262095907) (lf 7748515317645549535288) (lf 101715631349897)) (node (lf 9224227824150619963546) (lf 837769590141796392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 1004413778718703654) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 8560054939110678544396) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 8855121781696298680336) (lf 891820484265033796) (lf 1564823)) (node (lf 8486466157489704943750) (lf 7600923349557583544374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 891820484734795844) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 8707628896098669903892) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 8560117993903508357140) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 963849490866176016) (lf 9003056050843736145988) (lf 10805780625)) (node (lf 14698504331) (lf 8855301948771138011194) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1098986069003329604) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 8560118003799113007142) (lf 9887580933094851559428)) (node (lf 91277957943849737030778894) (lf 864774695634141208) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852499027) (lf 9298276037806919712880) (lf 7852499027) (lf 7852499027)) (node (lf 7986798647) (lf 134155384815704) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 878287699444989976) (lf 9003056036550084984874) (lf 14161207443)) (node (lf 135802102669479) (lf 7084369465202851627036) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 1062972117002059788) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792886373586534460) (lf 9002857859474782650376) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 1080971125435793466) (lf 990893079266000952) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 981897974504865832) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 1004423674591936554) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9002893890470824935436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 7748515297854340235284) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 7896026197850478526480) (lf 990902974870650954) (lf 88859811120682653817520134)) (node (lf 129757137682628) (lf 8043708263219759530048) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040714415) (lf 1004418179181199434) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3342701) (lf 909818390100131878) (lf 1171471)) (node (lf 7583637521) (lf 7896026202248525037592) (lf 7583637521) (lf 7583637521)) (node (lf 12544308438262711205908) (lf 122604673957896) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 66528306077753) (lf 7231754255613330292744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 927848736091652124) (lf 909824987169898546) (lf 3691175955)) (node (lf 66524816023577) (lf 7896134290838605381660) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 882810540257738772) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 9003001974662858768392) (lf 1007727) (lf 1007727))) (node (node (lf 121506572181645) (lf 1117005970372755534) (lf 8707746011679214305340) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 6863008546213539004462) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 882810542673657912) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 1098955282677694476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666164743) (lf 3359055) (lf 9002920916466635718676) (lf 22541666164743)) (node (lf 3825541129) (lf 7896134284241535614992) (lf 1099008059235991632) (lf 3825541129)) (node (lf 1071978770998051014) (lf 9298276011418640646208) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663525096) (lf 6376063056) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1187857) (lf 3187075) (lf 801734197529428010) (lf 1187857)) (node (lf 133602945163411) (lf 8043708241229526974488) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951382) (lf 860278797688422412) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812360888) (lf 6789149491433807593480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48932092846101) (lf 123158389325864) (lf 7231970454783723536440) (lf 48932092846101)) (node (lf 33539064487963) (lf 9150666010240467468316) (lf 33539064487963) (lf 33539064487963)) (node (lf 106389051217826615441096736) (lf 1044916484390510612) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958111) (lf 8707529812508821061644) (lf 1958111) (lf 1958111))) (node (node (lf 516111) (lf 1135043453861691459) (lf 9002956967253887303740) (lf 516111)) (node (lf 1459221259480481796) (lf 8265105211006091182126) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 103360469008444) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 8707610881700160389140) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033271307) (lf 3424599) (lf 8707854076080038838292) (lf 5033271307)) (node (lf 102816082649227) (lf 9150593946049359642640) (lf 102816082649227) (lf 102816082649227)) (node (lf 7718199315) (lf 8265123247394833252438) (lf 7718199315) (lf 7718199315)) (node (lf 8121131123) (lf 1044950569250971730) (lf 8121131123) (lf 8121131123))) (node (node (lf 87970662170764) (lf 878285499884830736) (lf 891806190613872682) (lf 87970662170764)) (node (lf 2007225) (lf 837755296490520604) (lf 2007225) (lf 2007225)) (node (lf 50033349713947) (lf 105012756348940) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250203) (lf 7453313342881852227592) (lf 16846250203) (lf 16846250203))) (node (node (lf 828746454143238280) (lf 1008913530592428078) (lf 8707746009480191049784) (lf 828746454143238280)) (node (lf 68723839311931) (lf 1080963973643681832) (lf 68723839311931) (lf 68723839311931)) (node (lf 876611) (lf 122606687289382) (lf 876611) (lf 876611)) (node (lf 17249050817) (lf 9002812825677532119052) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 6420169578360718196752) (lf 945863679390908484) (lf 8191210140627507527822)) (node (lf 15637979273) (lf 9298023804341949300790) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 1004413780731969604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 7231925398996240449556) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3178813) (lf 7305757411287486660628) (lf 1204363)) (node (lf 15100813457) (lf 1134986279256391696) (lf 1098987168514834502) (lf 15100813457)) (node (lf 129207314768011) (lf 8855364999165921312826) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584210991) (lf 108858027212870) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094170578948) (lf 3342691) (lf 846767994779959334) (lf 1206980094170578948)) (node (lf 1071961176664260774) (lf 1008889885857480728) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852417045) (lf 860268901815189512) (lf 7852417045) (lf 7852417045)) (node (lf 16712130775) (lf 1098999263142862940) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 878304192119652376) (lf 8560118010396182773810) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7084387479601361141788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 860278798225293332) (lf 6241869853) (lf 6241869853)) (node (lf 139104664527037) (lf 9002920909869565952008) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237020685) (lf 981891934036115520) (lf 8707854095871248138296) (lf 51129237020685)) (node (lf 2072765) (lf 981902372551442472) (lf 2072765) (lf 2072765)) (node (lf 7047274535) (lf 1098971775352168490) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 8560199054298754662412) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 8707745989688981749780) (lf 9597689991)) (node (lf 127005875298439) (lf 7084387473004291375120) (lf 8560280153176907939914) (lf 127005875298439)) (node (lf 129757137633420) (lf 9298086860234290741312) (lf 129757137633420) (lf 129757137633420)) (node (lf 70926084186217) (lf 990902975072010314) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723143) (lf 3178869) (lf 1098969576328790054) (lf 5301723143)) (node (lf 1369155863667130384) (lf 9297978751853001097240) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 65426915254343) (lf 122604674023432) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950943288) (lf 9002641686692668473352) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282175639) (lf 1116999920441557020) (lf 990889780731052082) (lf 12282175639)) (node (lf 12953526455) (lf 9298086840443081441308) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 6124985642184786214924) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939732) (lf 1080981565829988387) (lf 9002902924058358759484) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 8855274920576303972398) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66527500738601) (lf 945857083193573432) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293461) (lf 9003056020057410568204) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061023700435124228) (lf 3539279) (lf 1044916484390387732) (lf 9740061023700435124228)) (node (lf 10920940896786378440712) (lf 9150512881256066826256) (lf 1098993765584666706) (lf 10920940896786378440712)) (node (lf 8781650092016033906830) (lf 9150548944137946316878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 122610311200848) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143082815497) (lf 3416479) (lf 828755795830571050) (lf 18143082815497)) (node (lf 1515699) (lf 8043744270026546003992) (lf 1515699) (lf 1515699)) (node (lf 8120901719) (lf 1004400582834143244) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410180968632) (lf 8560036922513145774088) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 84628054252200188107210772) (lf 136347495235619) (lf 7748479288848530505784) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 837765192095219752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474209) (lf 1098983322371915796) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067577) (lf 7748380185467472363532) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 6420151563962208682000) (lf 1098981670956761148) (lf 1319055)) (node (lf 12027736546106338197510) (lf 8855446057362144362542) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 105015977639996) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 6936741465019331723284) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3391835) (lf 9003074038853966594068) (lf 10403029131)) (node (lf 1400973) (lf 9298275985030361579536) (lf 1400973) (lf 1400973)) (node (lf 133605092909203) (lf 8855446079352376918102) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 1099000918718709842) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1543675923) (lf 878304191582781456) (lf 1044928579018293290) (lf 1543675923)) (node (lf 16443220117) (lf 1008892084880736284) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357895706) (lf 945832893937762316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 8117396129536604045320) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 878304194132918326) (lf 8560181064089500958776) (lf 3959660571)) (node (lf 1423205656265465884) (lf 1008908577555300392) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990887) (lf 1062972118746890278) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 828739303156154380) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346525) (lf 7600761199080276983824) (lf 1098986069003206724) (lf 4362346525)) (node (lf 127556637982856) (lf 9150512902146787754038) (lf 127556637982856) (lf 127556637982856)) (node (lf 1639371844329750628) (lf 945863680263340100) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162419) (lf 8117369114535909539860) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 7231952420594004721684) (lf 155653)) (node (lf 4362346513) (lf 9150287701274697891856) (lf 990899676335767620) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 8855446061760190873654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 1004423676336767044) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476885643) (lf 3375457) (lf 801731999043043366) (lf 11476885643)) (node (lf 1548429) (lf 7084252369413516525592) (lf 1548429) (lf 1548429)) (node (lf 1089990970752647314) (lf 9298276023513268551766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555110105330) (lf 127550328922200) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5570256915) (lf 963877532305375248) (lf 990885382684606506) (lf 5570256915)) (node (lf 31339772796951) (lf 6862972507520915324956) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855771) (lf 990868890211549196) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 7453331357280361742344) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 1080971125167358006) (lf 101160975990840) (lf 12550643867)) (node (lf 16980091067) (lf 963875879145439272) (lf 16980091067) (lf 16980091067)) (node (lf 133056612319426) (lf 882810541734133802) (lf 133056612319426) (lf 133056612319426)) (node (lf 3187075) (lf 846753701128798220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 8117414150532183326740) (lf 1409359877)) (node (lf 417827) (lf 7895990169053459496976) (lf 1062958370959065158) (lf 417827)) (node (lf 15906611403) (lf 9298140900131284402234) (lf 15906611403) (lf 15906611403)) (node (lf 16175194343) (lf 1062958376529264710) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246859) (lf 3309929) (lf 882796791798988838) (lf 10537246859)) (node (lf 3154452497) (lf 7600842268271616311320) (lf 3154452497) (lf 3154452497)) (node (lf 5973254165) (lf 860288693024784392) (lf 5973254165) (lf 5973254165)) (node (lf 16577781943) (lf 1099005860212703327) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 1008913529116033048) (lf 9002857882564526833714) (lf 10268876947)) (node (lf 35737953558553) (lf 7600923335263932383260) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 828743699524943892) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 1098953083654373384) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280076) (lf 1116999922857476160) (lf 7305793462074738245692) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1117012562409111592) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 105015306485810) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 1062926485121794060) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 8560181044298291658772) (lf 13355835527)) (node (lf 1035927981531652230) (lf 7600923328666862616592) (lf 129749620555856) (lf 1035927981531652230)) (node (lf 100948774286038799349235726) (lf 8855419045659984740416) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584161873) (lf 1062960569982378058) (lf 7584161873) (lf 7584161873))) (node (node (lf 13892722831) (lf 3252619) (lf 1044926379995103270) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 7600923333064909127704) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103367511432038939215151126) (lf 1062954524547579912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 7453151213295266594824) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642887) (lf 107214866432040) (lf 1044932977064869938) (lf 14429642887)) (node (lf 12953526425) (lf 9298122869240100470812) (lf 12953526425) (lf 12953526425)) (node (lf 1827035) (lf 945837291984273428) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 7231790286609372577804) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 1117012567442522202) (lf 103359999246396) (lf 270359)) (node (lf 614467) (lf 8855301942174068244526) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 122607895248952) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522841) (lf 7231871355800711905300) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10268778631) (lf 3342673) (lf 8707809040083765051412) (lf 10268778631)) (node (lf 10994736881380117200906) (lf 9150548910053085855760) (lf 1098999263142838360) (lf 10994736881380117200906)) (node (lf 1513271053890756686) (lf 9298140911126400680014) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880275) (lf 129757338239056) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957257) (lf 3383707) (lf 9002857878166480322602) (lf 5435957257)) (node (lf 16443220147) (lf 8855446045267516456984) (lf 16443220147) (lf 16443220147)) (node (lf 8120967257) (lf 882810539720867852) (lf 8120967257) (lf 8120967257)) (node (lf 8255135803) (lf 7453286321284087955464) (lf 8255135803) (lf 8255135803))) (node (node (lf 88520954912905) (lf 138551552344104) (lf 9002857885863061717048) (lf 88520954912905)) (node (lf 7010609527555859234970) (lf 1080959575597105192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668512) (lf 860288695038050342) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034785) (lf 7231889365801174908940) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 7895891089861657165840) (lf 9003056046445689634876) (lf 1564827)) (node (lf 15503909063) (lf 7084387493895012302902) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 1098983325056270396) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 765693306419363860) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 7748461254658811691028) (lf 155655)) (node (lf 10805813393) (lf 837748699420753936) (lf 8560280149878373056580) (lf 10805813393)) (node (lf 15772278987) (lf 9298276005921082507318) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 1062957271447494724) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 3490145) (lf 7305739406784581795878) (lf 1155085)) (node (lf 1433647) (lf 783709901133512728) (lf 1433647) (lf 1433647)) (node (lf 7852466259) (lf 9150666047623862812768) (lf 7852466259) (lf 7852466259)) (node (lf 8121147479) (lf 129757338239064) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 8560280135584721895466) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9150368772665060474908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 1044912086343999500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 8117414143935113560072) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 963877535123947578) (lf 1098979471933440056) (lf 12550627467)) (node (lf 1581245) (lf 1116998268757737512) (lf 1581245) (lf 1581245)) (node (lf 7852630117) (lf 1004418177033715754) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 882782498147827724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 7305793440084505690132) (lf 4630683653)) (node (lf 56628540203047) (lf 9150368766067990708240) (lf 1062960569982255178) (lf 56628540203047)) (node (lf 14832672909) (lf 9298239979323086733370) (lf 14832672909) (lf 14832672909)) (node (lf 16040943791) (lf 1099000917913403462) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279629) (lf 3244397) (lf 8707745999584586399782) (lf 10537279629)) (node (lf 7583686673) (lf 9150368770466037219352) (lf 7583686673) (lf 7583686673)) (node (lf 7852498965) (lf 909832137216704520) (lf 7852498965) (lf 7852498965)) (node (lf 66528440393833) (lf 5460866824533992112136) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 107212853018652) (lf 9002893911361545863218) (lf 1237015)) (node (lf 66524279136281) (lf 8855301932278463594524) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 860290892853379092) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 1062924286098604040) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 1008919579315667022) (lf 882808886963765308) (lf 88521223348365)) (node (lf 1564847) (lf 1117024657037197352) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1044940128856637490) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 990868890010189836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3260747) (lf 909808494495481876) (lf 1122313)) (node (lf 31338833174537) (lf 8855301925681393827856) (lf 1098999263142838352) (lf 31338833174537)) (node (lf 131405532717255) (lf 9298167925027583557696) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507124990184) (lf 115455096930384) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892706439) (lf 3449251) (lf 8707908129171172032550) (lf 13892706439)) (node (lf 12550824083) (lf 9150449835259330035736) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 860268902083624972) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 8559955857719852957704) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18143619751945) (lf 113262784528424) (lf 8707908135768241799218) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 8855446047466539712540) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332555800657) (lf 122605479329812) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023663) (lf 666609716570521612) (lf 2023663) (lf 2023663))) (node (node (lf 516123) (lf 1117024657037197347) (lf 1098981670956695612) (lf 516123)) (node (lf 1663171) (lf 8265069182209072152622) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 882810542942093372) (lf 16712016103) (lf 16712016103)) (node (lf 3490077) (lf 747678907909849108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3539285) (lf 1062930883168370708) (lf 1006739467)) (node (lf 12550758539) (lf 9150566924451595370512) (lf 8707908158857985982556) (lf 12550758539)) (node (lf 1728595) (lf 9150666037728258162766) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 115455096979538) (lf 16309182643) (lf 16309182643))) (node (node (lf 720655664502898824) (lf 3506559) (lf 8560172049193664806954) (lf 720655664502898824)) (node (lf 1548473) (lf 9298275989428408090648) (lf 1548473) (lf 1548473)) (node (lf 12691900407449987498008) (lf 1004411577950584844) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980598971) (lf 6936804508817045258248) (lf 16980598971) (lf 16980598971))) (node (node (lf 6789122479188201341064) (lf 864786790463569966) (lf 882806687940509752) (lf 6789122479188201341064)) (node (lf 9224227823600260169882) (lf 864791188308672552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 122606687223846) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 9002776796880513089548) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 9150269686876188377104) (lf 909834882237677636) (lf 1826967)) (node (lf 15637995717) (lf 8265006136212335362102) (lf 15637995717) (lf 15637995717)) (node (lf 16846250187) (lf 1004411581708681284) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 9002776801278559600660) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 8707691946493453205524) (lf 1138823)) (node (lf 12953329817) (lf 1008885487810969616) (lf 9003074065242245660740) (lf 12953329817)) (node (lf 15772246155) (lf 9150449853951027707962) (lf 15772246155) (lf 15772246155)) (node (lf 7584211051) (lf 1099000917779185732) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887580933094851559428) (lf 3195235) (lf 8707691956389057855526) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 927825091356852248) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241804309) (lf 122605479125012) (lf 6241804309) (lf 6241804309)) (node (lf 7986667575) (lf 1044956066809110620) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 107212584583192) (lf 9003074050948594499626) (lf 12013756563)) (node (lf 135801968418983) (lf 8855256896282189807644) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1098983321835044876) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 882780299124572168) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 1135014320964337722) (lf 1044936275599753272) (lf 1286173)) (node (lf 16980123837) (lf 1008919572671741992) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 1044940128319766570) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 891789697939456012) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 882786896731209748) (lf 2617319431)) (node (lf 100617059360903) (lf 8264961079325340647440) (lf 1044946171204403274) (lf 100617059360903)) (node (lf 120959836651660) (lf 8265069192104676802624) (lf 120959836651660) (lf 120959836651660)) (node (lf 8855513644349823500462) (lf 111063492919370) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3285391) (lf 91265371340838) (lf 3154255887)) (node (lf 7583834129) (lf 8264961083723387158552) (lf 7583834129) (lf 7583834129)) (node (lf 12544308438262711091220) (lf 945830694914506760) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 66528305946681) (lf 630578720528236552) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838921751) (lf 963877533110681628) (lf 8560199075189475590194) (lf 5838921751)) (node (lf 66524279021593) (lf 8043708243428550230044) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 882786897200971796) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 8707908112678497615880) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730837) (lf 1135020368882270286) (lf 9002893916859104002108) (lf 121508719730837)) (node (lf 869299194305118368) (lf 8855256906177794457646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642343) (lf 882806688410271800) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 8560280119092047478796) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541666230281) (lf 3408207) (lf 945837291111841812) (lf 22541666230281)) (node (lf 7046897705) (lf 8043708236831480463376) (lf 990907372917162066) (lf 7046897705)) (node (lf 999912930287337614) (lf 8043744299713359953998) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 14965997648) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 3219847) (lf 9002812842170206535722) (lf 9346855575561)) (node (lf 133603213598867) (lf 8265069170114444247064) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 1004393985764278284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 6936723444023752441864) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48932092846089) (lf 131948911853603) (lf 7305757431078695960632) (lf 48932092846089)) (node (lf 67624059232307) (lf 9298239962830412316700) (lf 67624059232307) (lf 67624059232307)) (node (lf 106390194929471084095537184) (lf 1044957719029415956) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 9002677717688710758412) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 1135043458626453624) (lf 990895278289256508) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 8855401021365870575662) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 122608163618876) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 9002758786880050085908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033517067) (lf 3490135) (lf 9003001981259928535060) (lf 5033517067)) (node (lf 129205167055019) (lf 9298167898639304491024) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026183699) (lf 8855419057754612645974) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867109) (lf 1044957723190165586) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87970662170760) (lf 878287698908119056) (lf 909820589123387434) (lf 87970662170760)) (node (lf 16443187349) (lf 864776894657396764) (lf 16443187349) (lf 16443187349)) (node (lf 104576584825608357357961290) (lf 76972189941772) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250171) (lf 828737103596027912) (lf 16846250171) (lf 16846250171))) (node (node (lf 828750302635278472) (lf 1080971124630487086) (lf 9002893914660080746552) (lf 828750302635278472)) (node (lf 68723570860061) (lf 1116992771199516712) (lf 68723570860061) (lf 68723570860061)) (node (lf 876579) (lf 1004423674323501094) (lf 876579) (lf 876579)) (node (lf 17249018097) (lf 6936804511016068513804) (lf 17249018097) (lf 17249018097))) (node (node (lf 1318945) (lf 6715317483540607893520) (lf 107758045757508) (lf 1318945)) (node (lf 15570878660) (lf 7896134305132256542774) (lf 15570878660) (lf 15570878660)) (node (lf 1941613) (lf 107758515519556) (lf 1941613) (lf 1941613)) (node (lf 3211569) (lf 7453286327881157722132) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597579) (lf 3244349) (lf 7453331363877431509012) (lf 1597579)) (node (lf 15101075617) (lf 6715398548333900709904) (lf 945864779305205830) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 8043744288718243676218) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 122608834773062) (lf 7449960495) (lf 7449960495))) (node (node (lf 1206980094371930116) (lf 3178857) (lf 846767995316830246) (lf 1206980094371930116)) (node (lf 1071961176664260750) (lf 1080947480969150488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241853509) (lf 666607518017028104) (lf 6241853509) (lf 6241853509)) (node (lf 16712130743) (lf 1099000919389798492) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 878307490654584856) (lf 9002839868166017318962) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8264979100320919928860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1004393986301149204) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 945830694042075144) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 1008913531800387648) (lf 9003002001051137835064) (lf 51131384569877)) (node (lf 16980091037) (lf 1008923970718318632) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 1099000916034355242) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 9002920912068589207564) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 9002893894868871446548) (lf 10134560903)) (node (lf 100067236438150) (lf 8264979093723850162192) (lf 115454627168336) (lf 100067236438150)) (node (lf 1695823) (lf 8043744292016778559552) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 1004423676739420234) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301985295) (lf 3195253) (lf 945847187119161382) (lf 5301985295)) (node (lf 1369155863667081232) (lf 7084387477402337886232) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 65426781003847) (lf 990866691188293640) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 6567707497755597504520) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429659287) (lf 95660598951971) (lf 1098976173398556722) (lf 14429659287)) (node (lf 12416639129) (lf 8043744272225569259548) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 909808494965243924) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 6272559594774731063308) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939724) (lf 1080981571400237142) (lf 909830484191166524) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 9297996778346138517550) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 1004418177973239864) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 9003074034455920082956) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098481635332) (lf 3178833) (lf 1062930883168305172) (lf 9740061028098481635332)) (node (lf 1400875) (lf 9298086833846011674640) (lf 9003002015344788996178) (lf 1400875)) (node (lf 62128917192783) (lf 9298122896727891165262) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 127556167467088) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957193) (lf 3441021) (lf 8560118005998136262698) (lf 1140957193)) (node (lf 12416606357) (lf 8265105198911463276568) (lf 12416606357) (lf 12416606357)) (node (lf 5973401625) (lf 860288693293219852) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 6789167505832317108232) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 136347495456808) (lf 846777890921480248) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 864786790262095912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752589668572) (lf 1098959680724262932) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067569) (lf 747674509863337996) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 6715299469142098378768) (lf 8560280145480326545468) (lf 1564833)) (node (lf 12027736550504384708614) (lf 9150593962542034059310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255266891) (lf 122608163684412) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 7231889370199221420052) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11476770955) (lf 3440987) (lf 6789167522324991524902) (lf 11476770955)) (node (lf 1941675) (lf 702645107438092312) (lf 1941675) (lf 1941675)) (node (lf 133605361344659) (lf 9150593984532266614870) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028083) (lf 120959097602136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 864770297587589136) (lf 1062942977796210730) (lf 3422724115)) (node (lf 2007189) (lf 1080949679992406044) (lf 2007189) (lf 2007189)) (node (lf 121510733439179) (lf 1004418175020449804) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 8560117987306438590472) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 878307492667850806) (lf 9002902921859335503928) (lf 6107144219)) (node (lf 12953559227) (lf 1080966172666970152) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 1098983323579875366) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 8117396131735627300876) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830173) (lf 7895909104260166680592) (lf 945863679793578052) (lf 6509830173)) (node (lf 15570878600) (lf 8043744286519220420662) (lf 15570878600) (lf 15570878600)) (node (lf 1639378441600868458) (lf 1004418178778546244) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195187) (lf 8560090972305744085012) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 7305739396888977145876) (lf 286725)) (node (lf 6509830161) (lf 9297861653864642740240) (lf 1044942872669519940) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 9150593966940080570422) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484331) (lf 1044942878508122180) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 3408225) (lf 9002812839971183280166) (lf 13624369291)) (node (lf 1941693) (lf 8855139800492854706200) (lf 1941693) (lf 1941693)) (node (lf 8929206034056095482002) (lf 9150593986731289870426) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 127558314950744) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 1044928579018358826) (lf 5570453523)) (node (lf 65424767508531) (lf 7084333436405832597532) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675210) (lf 1004423672578670604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 846751502105542664) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 1135014320695902262) (lf 990893079265935416) (lf 14698127515)) (node (lf 12685107357) (lf 981890277923356712) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 1004410480452206634) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 846753701665669132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 8560136008302017871892) (lf 4630585349)) (node (lf 1368103) (lf 8043564121643404345360) (lf 1098987168514900038) (lf 1368103)) (node (lf 14832722061) (lf 8855446063959214129210) (lf 14832722061) (lf 14832722061)) (node (lf 16175194319) (lf 1062958370959122502) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 3342697) (lf 7748515307749944885286) (lf 10537246859)) (node (lf 7583686697) (lf 7895990173451506008088) (lf 7583686697) (lf 7583686697)) (node (lf 7852466197) (lf 860290892048072712) (lf 7852466197) (lf 7852466197)) (node (lf 16577650871) (lf 1099005867393450088) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 1080971123154092056) (lf 882803389405626418) (lf 10537312403)) (node (lf 66524816023607) (lf 7896071240443822080028) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305051) (lf 860288693830090772) (lf 15101305051) (lf 15101305051)) (node (lf 9335178535360133824700) (lf 945830694444744712) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86322065875085) (lf 1135014321366990912) (lf 7453367414664683094076) (lf 86322065875085)) (node (lf 1581247) (lf 1080987063388209192) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 1004418177570586674) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 1098955282677628940) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 8707754996888236507156) (lf 11208417415)) (node (lf 3825541159) (lf 7896071233846752313360) (lf 134148203937872) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 9298140903429819285568) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991999184976) (lf 1062972121162809418) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222795) (lf 3375481) (lf 1062940778773020710) (lf 11745222795)) (node (lf 12550856883) (lf 7896071238244798824472) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215052822) (lf 1062924286098661384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456441) (lf 666607517010395144) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905047) (lf 105557411561507) (lf 1062947375842787378) (lf 14429905047)) (node (lf 16711688377) (lf 8265123215508996046876) (lf 16711688377) (lf 16711688377)) (node (lf 1827031) (lf 1004418175557320724) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 7453151215494289850380) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 1080987068958376032) (lf 990895278289190972) (lf 778273)) (node (lf 680003) (lf 9150449847353957941294) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 1044940129259290680) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375389) (lf 7453232284685629177876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10268844169) (lf 3375445) (lf 9002956945263654748180) (lf 10268844169)) (node (lf 12550791339) (lf 9298122862643030704144) (lf 1062977062656868440) (lf 12550791339)) (node (lf 1513262256791076880) (lf 8855446074954330406990) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880243) (lf 134148203995216) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 3408255) (lf 7453367404769078444074) (lf 82209907356971112272592904)) (node (lf 1466517) (lf 9150593950447406153752) (lf 1466517) (lf 1466517)) (node (lf 6510288921) (lf 882782499154460684) (lf 6510288921) (lf 6510288921)) (node (lf 16980599027) (lf 801715506368626696) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349909) (lf 878301994572759086) (lf 7453367412465659838520) (lf 101715631349909)) (node (lf 9224227824150620029098) (lf 1116988373152940072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 860290894061338662) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 765688907835981836) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 8043465042451602014224) (lf 9003074060844199149628) (lf 1826971)) (node (lf 14430036103) (lf 8855274924974350483510) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 1099000917242314812) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 8117333085738890510356) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 828743701202665492) (lf 155659)) (node (lf 12953329821) (lf 864770297587630096) (lf 9003002007648207601732) (lf 12953329821)) (node (lf 13893197963) (lf 7600923351756606799930) (lf 13893197963) (lf 13893197963)) (node (lf 1974509) (lf 1062972120760156228) (lf 1974509) (lf 1974509))) (node (node (lf 15944059559947) (lf 3514795) (lf 828753596270444582) (lf 15944059559947)) (node (lf 3154468903) (lf 819738698689347608) (lf 3154468903) (lf 3154468903)) (node (lf 5973368853) (lf 9298240000213807661152) (lf 5973368853) (lf 5973368853)) (node (lf 8121147447) (lf 134153237332056) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 9003001993354556440618) (lf 14161191059)) (node (lf 101717107957927) (lf 9297942725255005323292) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1062954524816015372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 8560136001704948105224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 945857082723811384) (lf 14698111115)) (node (lf 12953559197) (lf 1135012667535654952) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 105014769680426) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 882782498684698636) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7453367392674450538516) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 9297942718657935556624) (lf 1098989367538090058) (lf 88859811120685952419553314)) (node (lf 15906414733) (lf 9298276008120105762874) (lf 15906414733) (lf 15906414733)) (node (lf 16040911055) (lf 111057050402890) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187981) (lf 3260781) (lf 9002893904764476096550) (lf 1187981)) (node (lf 4362412049) (lf 6863008534118911098904) (lf 4362412049) (lf 4362412049)) (node (lf 7852302357) (lf 105012487913480) (lf 7852302357) (lf 7852302357)) (node (lf 70926621122665) (lf 6789032397843495747592) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691192343) (lf 878301993364799516) (lf 9002902918560800620594) (lf 3691192343)) (node (lf 35737953443865) (lf 9150449837458353291292) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 846758100181942292) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 1098953083654438920) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682645) (lf 1080977167783411747) (lf 8117450201319434911804) (lf 121506840682645)) (node (lf 1581121) (lf 1135039055815114792) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1098983324385181746) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 1044912086343942156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 8560199058696801173524) (lf 13745036271623)) (node (lf 57728185999399) (lf 9150449830861283524624) (lf 1062977062656868432) (lf 57728185999399)) (node (lf 113813078204559) (lf 9150666030031676768320) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541484) (lf 122609640030288) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892968591) (lf 3506553) (lf 9003056034351061729318) (lf 13892968591)) (node (lf 16308986035) (lf 9298023787849274884120) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553951430) (lf 666609717040283660) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956185273) (lf 8707529810309797806088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759285257) (lf 117660831105064) (lf 9003056040948131495986) (lf 31337759285257)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 70925010280529) (lf 1004423673115541524) (lf 70925010280529) (lf 70925010280529)) (node (lf 2023647) (lf 8117234002149041668108) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 1117024662070427760) (lf 945859281747066940) (lf 778267)) (node (lf 1728707) (lf 8855364992568851546158) (lf 1728707) (lf 1728707)) (node (lf 16712081641) (lf 1004410481660166204) (lf 16712081641) (lf 16712081641)) (node (lf 3522845) (lf 8117315071340380995604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1812045835) (lf 3359063) (lf 1098959680724205588) (lf 1812045835)) (node (lf 15772115115) (lf 9298140877041540218896) (lf 9003056064037875679324) (lf 15772115115)) (node (lf 6107619411) (lf 9298239990318203011150) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056519836713138) (lf 122609640079442) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 3539327) (lf 8707746001783609655338) (lf 720655664502898824)) (node (lf 16443220153) (lf 783712100156768284) (lf 16443220153) (lf 16443220153)) (node (lf 1794139) (lf 909832137485139980) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 7231952413996934955016) (lf 16846315739) (lf 16846315739))) (node (node (lf 720660063086346376) (lf 878307492130979886) (lf 8117450199120411656248) (lf 720660063086346376)) (node (lf 1548349) (lf 927841584031383592) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1004418176765280294) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 801717705391882252) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564815) (lf 9297843639466133225488) (lf 909834882774548548) (lf 1564815)) (node (lf 13356277897) (lf 8855301946572114755638) (lf 13356277897) (lf 13356277897)) (node (lf 16846250155) (lf 909834889686761540) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 6789203541226405904404) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 9002839851673342902292) (lf 1204359)) (node (lf 15100813465) (lf 1080943082922639376) (lf 108857557385286) (lf 15100813465)) (node (lf 129207314800843) (lf 9298023806540972556346) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 122608834707526) (lf 7584211047) (lf 7584211047))) (node (node (lf 1206973497100812292) (lf 3228003) (lf 9002839861568947552294) (lf 1206973497100812292)) (node (lf 131403384971431) (lf 963853888912687128) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852417093) (lf 105013293342740) (lf 7852417093) (lf 7852417093)) (node (lf 16712130803) (lf 1062970465587028060) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 878297595049787416) (lf 7231952437086679138354) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 9150404801462079504412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1098955282677751820) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 882780299661443080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537319477261) (lf 927848738507571264) (lf 1062950674377670712) (lf 33537319477261)) (node (lf 139101174472861) (lf 1080977167783411752) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986815079) (lf 1062954526829281322) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 9002902897670079692812) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 8117450179329202356244) (lf 4764803079)) (node (lf 127005875364007) (lf 8855256889685120040976) (lf 1062960569982320714) (lf 127005875364007)) (node (lf 129755929673868) (lf 8855365002464456196160) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974385) (lf 111057050468426) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3457393) (lf 1044926379995037734) (lf 5301739535)) (node (lf 1369129474180055056) (lf 8855256894083166552088) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1761367) (lf 1004418174752014344) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 8117197971152999383048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893331) (lf 1008913529384468508) (lf 9002920932959310135346) (lf 10268893331)) (node (lf 94300641436780481776779288) (lf 8265069172313467502620) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1135030266232520860) (lf 1004410478975811604) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 9003056017858387312648) (lf 974943) (lf 974943))) (node (node (lf 6936696433977169445004) (lf 981902379597906006) (lf 891816085681651772) (lf 6936696433977169445004)) (node (lf 1153027620231151800) (lf 7084387489496965791790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500754985) (lf 1004410481391730744) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227925) (lf 9003001976861882023948) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 81369766690836) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 8265069165716397735952) (lf 1044950569250914386) (lf 7046766601)) (node (lf 1071978770998050958) (lf 8265105228598277226574) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 120959097602128) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973581) (lf 3375485) (lf 7231952432688632627242) (lf 1140973581)) (node (lf 1089973376620322962) (lf 8855364980474223640600) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 860280996711710732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 747672310303211528) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84626873552489231146975240) (lf 131948912074792) (lf 7453331383668640809016) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 9298275991627431346204) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095471648) (lf 1062930883168428052) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 6789149493632830849036) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 5756068777307456864272) (lf 1044938474623008828) (lf 1319067)) (node (lf 12027736550504854511682) (lf 9150548926545760272430) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255283307) (lf 945860937725395004) (lf 8255283307) (lf 8255283307)) (node (lf 3473695) (lf 6567806583544469602324) (lf 3473695) (lf 3473695)))) (node (node (node (lf 80396297311661228071944203) (lf 3277145) (lf 8707908119275567382548) (lf 80396297311661228071944203)) (node (lf 1053944579064422538) (lf 9150666003643397701648) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361377491) (lf 9150566962934502342742) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389599349) (lf 1062972121699680338) (lf 8389599349) (lf 8389599349))) (node (node (lf 87970662154376) (lf 79169333821456) (lf 9002920928561263624234) (lf 87970662154376)) (node (lf 1548437) (lf 927827290380107804) (lf 1548437) (lf 1548437)) (node (lf 104575551798932480008470554) (lf 122604942393356) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846119099) (lf 7748461248061741924360) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635262088) (lf 1116999921649516590) (lf 891813886658396216) (lf 828750302635262088)) (node (lf 68723839311901) (lf 1135007169977434152) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 1044957720237375526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 7231952416195958210572) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830105) (lf 6862891436130552741904) (lf 1044942872669454404) (lf 2214830105)) (node (lf 13289160840) (lf 8043708257722201391158) (lf 13289160840) (lf 13289160840)) (node (lf 68727060930661) (lf 122608700489796) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244337) (lf 801722102901522452) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 846758099175309332) (lf 1597587)) (node (lf 8265006124671490523280) (lf 6862972500923845558288) (lf 8117513257211776352326) (lf 8265006124671490523280)) (node (lf 14832722117) (lf 8265105217603160948794) (lf 14832722117) (lf 14832722117)) (node (lf 7449927727) (lf 990900776048754758) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321394720907) (lf 3211625) (lf 8560136018197622521894) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 1116976278524985368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852499033) (lf 1004384089891045384) (lf 7852499033) (lf 7852499033)) (node (lf 16577880279) (lf 1062977068226936936) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946361877) (lf 927848735823216664) (lf 7231970451485188653106) (lf 1946361877)) (node (lf 9076653868811560468630) (lf 8855274910680699322396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 860280997248581652) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 74772696924168) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 1080969471201902627) (lf 8707908139066776682552) (lf 51131384569869)) (node (lf 532543) (lf 1080981565829988392) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 1004403883919212594) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 76971720179724) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 7453376399873705295892) (lf 11208302727)) (node (lf 126456052433063) (lf 8855274904083629555728) (lf 1098993765584617552) (lf 126456052433063)) (node (lf 44535523139655) (lf 8265105220901695832128) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194665) (lf 1044946177043005514) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731956875) (lf 3228021) (lf 8707809049979369701414) (lf 9731956875)) (node (lf 1466419) (lf 7896044216647034552344) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1004423672310235144) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643491687329514818043960) (lf 6789068426640514777096) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159251) (lf 95662008287272) (lf 945853784188928050) (lf 12282159251)) (node (lf 16711622839) (lf 8265105201110486532124) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 6567707499954620760076) (lf 2105583) (lf 2105583))) (node (node (lf 8117414155484147122316) (lf 1117010368419266646) (lf 909830484728037436) (lf 8117414155484147122316)) (node (lf 1597507) (lf 7600923345159537033262) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 101160975851576) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375385) (lf 6567788569145960087572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061028098951421958) (lf 3211601) (lf 1098959680724140052) (lf 9740061028098951421958)) (node (lf 10994520702000933650442) (lf 8043744265628499492880) (lf 9003074072938827055186) (lf 10994520702000933650442)) (node (lf 53331750412305) (lf 8265123242996786741326) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 127550328922192) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 3506557) (lf 9002839863767970807850) (lf 44531361882121)) (node (lf 16443187379) (lf 8855401009271242670104) (lf 16443187379) (lf 16443187379)) (node (lf 66526963769431) (lf 1004403881369075724) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615723) (lf 765686709349597192) (lf 8389615723) (lf 8389615723))) (node (node (lf 84628054252200188107194376) (lf 136352529055784) (lf 8117414170323392626744) (lf 84628054252200188107194376)) (node (lf 94905178124557991190806554) (lf 927837185984806952) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709958095008) (lf 1099000914557960212) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067553) (lf 8560036924712169029644) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 6862873421732043227152) (lf 8707854098070271393852) (lf 1826977)) (node (lf 14430101703) (lf 9298167915131978907694) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 1004423675799896124) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 7453250299084138692628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624254603) (lf 3490139) (lf 7231889380094826070054) (lf 13624254603)) (node (lf 12684976269) (lf 6420169582758764707864) (lf 12684976269) (lf 12684976269)) (node (lf 1089990970954113218) (lf 9298167937122211463254) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114419) (lf 120952655151192) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 864770297789153296) (lf 1098971775352045610) (lf 5570207763)) (node (lf 1098981675520901268) (lf 1116978477548240924) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 121510733439131) (lf 105012756414476) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084829) (lf 8707691939896383438856) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6107389979) (lf 927848737836482614) (lf 909828285704781880) (lf 6107389979)) (node (lf 12953559227) (lf 1116994970222805032) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 8560117989505461846028) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214797329) (lf 8043483056850111528976) (lf 8117513256112264724548) (lf 2214797329)) (node (lf 15570862216) (lf 8265105215404137693238) (lf 15570862216) (lf 15570862216)) (node (lf 1639378441399517284) (lf 107758515585092) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227955) (lf 8707664924895688933396) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p39301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e443d88e511b6221443881c526914f4e0bd853f279a11bc43c887b11ca236c3e38871034607160e284c4a7a31d942728521276e4f3e0fe889103461f3e41787cea79b05fc372846f09f14f2e3768366a793139426d8c3e8ab314ec2ac53c789ca136c5ce53c59f9a42740cc8f5ca78713a427284db15b94f06903906b09564982312c6250c4616129dfc3ab02760c5a9dec53b0eca4d2435c93bb9112232e46688caa76f14ec0fe85210aa92ac655893b715260c9c54753b786660cb45b64ab1866a0cac1988ab09d9b3b3448a833312953b3619a833112393ae67878eb903323b3275bd3b71d6e06740cf8eac9d6f3b2c0cc8eb6a77316942e853b79d823ac40cd8f0ca76b16142e8931326094ece81e920b091e480a5f8d075241e126492e44838cda120a55ccbf115714ec60c180a5036d4ebe3b7860d0e414eb62a386a307ca13529d5d02b23a612648da53a9842e05c2241c11909054e9e4af89a5065e24a227bc17d08de13da9d2c3cd0be216129d1c57d0032090a2b0c543042e1dc42b0436987520da29d0c1d703c205b29cfc03f00d14e76242847f028213529cdc2170ac14e662ed80710aee098c44d87f190461fc25f8cbf1065e0c945ba4bf1971a0ca45f84ab995722a7c1918acca72f043c2425395803201a29c9d38927194e46095938f802e01a2139c2d7004209cc0c6836aa71b00fc121538b8a8a151c23f53898b5a16a43ab538784ce0d9a161c22505854e16105816ca7070ab45e3537f879e043c241537da6fa4dfa9c0c6ed06d14dfe8e8848f23a94df62508495033a473a982c76f26094dee3b983b8a6f30f3c2415377914a1e76441879ca6eb084c0ba53738b4a08fa9b8c3a7042a0e441dc436b87520daa9b7c3a90dda0daa9b6c18503794dae10680ab01e50a7e1d6829ea6d30e9c10783b4a6cf162c2e1425f844601c412f536581ba4d8e5048a0f0556285a9b0c29b26bf18c43168584a6bb03744ec535b844601c413245658ef615921dec77f07794d6695487a4a6af03840728eaea6ab1d1439d86d8a6a71d743875351827a134a94fc3c50bbe4a7c9a6534f83ae07840b7534d844601d41324839910620e29a5c1d703c205d23ddc8830f751ef641187bca51716bc945534989ca15529a3c3a70efe08741dc53458efe158a9a1c7730e494d063bf821d07754cfe06180f2872f0e5c99ec77307754cee3b083b2a67314ec3b484630aad4cde10c83baa66b0f042c783d2a66701c497b48118b1a2042998d3130eda1d5a997c3cb0a92151c1f541778efe05da996c6c70d9e1d5a3fdc07504c503de46987fa81e303dc0ed80f0a6570a9c1588a2082ef150c10e856482e705cc0ec8176a6530464243430b87460c2a993c02707a60164992c79710654c8e01380231f194c8601383d2808b0f2c02280cf07d5434e111822521a54c7e187928aa63b008494782d306351fce47287f2a63707740f780eea633221c3e4c8db0f914c5e10a9315827a05d295fc4eb257d4c4e37486e70b094c462f48634a61f0e9c3bc834107794c361d383bc88af15240678456a61720ac446c88f11194c261ca8720a60f1b940bf835aa60b188c3ab41c18a8a0ea437b8756837f06fc0eb81c0a5e715dc97985fea607167401c83dca60302142be857904ee4bfe0c480208f2f23543cb52fd8c52193a36dc04907f51b5e36d873d0dad4bee0ad92f990de23943df52f78046037c04b52f58aee4bce45488d311254bc620f917ea5df18f4976c5d90bf54bae2ed85faa5d31c142fe52e7841605c2972c63f0bf94b8e1e985ff25c320d4456c8c511594b7e14790daa5b318fc2e047e7a5b21f9a96ec6a7028e0c6a96dc0dd012d211e42392d991a620c23c4c789115a4b5296bc0dd1df14b5631f85faa5a705940b081f2a5a31a9c0a384d2a59f07f40ea85550fa2239444247b9916a1ee2966c84711a61e92965c6c50d921d5a964c19b01394b1e098868d02ba1b04962c7c3111e233a961c6270c9d4b06314829ea57f0e8c097868f061a201e360880711ca231a95ec5430ac9194e2d283118622180602382428bfb18042b485fc8c9b193439f8652a57717642ff52b9a57240ac1799002a5730be41769016a56f0be41709000a56b1bd41b352b3821604240f948bb8ff6234c45d44578c66115a958c3ad0c660a7a957c3ad05391ca62a4863308b51c9e393873b0e514a86004800325414ab62a484569087220c421484f909e1f9a41ec8d3108d1e163c2883ca557001c000859b04614aa646987e6a54f20fc42452a5800e000c2ed826290231c142ff47938f262042951c5db0bb2439a44fc009000220062cc83da8f0f1e1c44f478b8f16200241fc787107d4a862ec8406a53f101c94ec78f0fdd4a6e2ff9299908e213e46988a88fbf23543ef4299875a0a623c7c78f109d4a5e3ef88d50fd14a563b186bc8fbb234c3ee52938ffe1fae46287ea8f63222c45c87b0a52305040a28020a51f050c09f8020a51b04e409b802087770e9c1dd528b8092090a944c5450816115a943c81311ca235a570c4e709ca13645705285a50a122424e916aa50b45b4248918ea5071914321919ea50307640f081bc83531d0c3a081a9035e07ca93fc1db03c606f293ec7430e7606141b4527b855a25ba93cc6430c8a478a93bc2ab056a28b293ac48b093a418a939c2090765) (ReplayFast.packedGroup 6 0x1bdc287546381420082a30c60f0c99187e371817b0742148c3af81fd0a76221444388130f9223041ae835b03460694388870f25c601c42ed865901fa17ec45492a901ee1f6c13182c30d26187c44a545f82760c6aa0fc619283d0b56378818905aa0db2a2ec0c328b7099c957545990f21f1a3e9c7c90fa5515e20e8436a8ab1c44a29c7cf11c151460bf84faa89f030c9b5544d83b607a40b7544b82760c72109c0670425512601f8240a88f0fc407a5445a80a155aa21c5a5048151062988562a87f1864223543d83c603baa1dc40b0a19509e0fe9426a873102c22b53d384224f4aa1bc1910dee1432a1ac11f034550ce1ef845928631d3426a542f82b21f14440542d86ba0974957542b818a03caa14c0c3255d509e99c9425a6320692a11c0c3281d50869858556a83f02dc223541d815e10eaa0dc21b0ac550663e1882aa82f05f4370941588de13e2a09c52708fd50460618267281f18a4957540d8c664abaa05c5a52719502637084f8a80f07a40ba54058e22500e4608886877b0e9c1de53f5842e4af29e9c5330ac51fc63f887d8a79b1e8444253bd841e4c329d9c03b007a07ca9d3c78d0fad4e7610a930ca733075444c53878c4e11629b0c01500d14d261ef84d4a68b1d7c99dc5230aa94cae14f92c10c621742993c60f25f94c86314829aa63b20644485305811a03c2971c70f0b1a1c42967c51b27a54b261119398a58f0f3c9ce52bf87564c7295bc53b259d4a7e1e092e2838b1a340e2527389ca4ef2766c3ad26c12ae61e093269563138c96348efa7be4eca27bc53d09ed23b63b2934891d700a496448e9865a4afa473c3a927e9239629e93cc8dd31ba498248db80ea4a7a46ccecd274d23561d6938691a72ac455c48cd85664caa462c543268922e61cf933a911f0f0499047fb8bbe1fea441c77d0c9d20061e1880090ff0bdc95b42c1844a0b02130c22304c10996111826484c7088c13145578a76155a1ebc3c307ad0f761e183dc861b0e8c1864233844208ca117c221045d08c61108230880f0f142034293874a0a4a162c225058920be1cf927287670e7c1d943d387820f4a1ecc3c307b10f6e1e183da89f714f427d44478a82111a27ac53d09e91f4641787d0905b20bc4164819905e2062406c82f10191f1641787c483ab223c0ea47cd911e1f3242cc88f10b1208e447887e8f87223c3e140139046004a410c82310411fe641187f88f5f208c3d7479f90461e7a402c82310091e36441878c90c7220c43147ad91061eb23c8c8b90f2122de45c88b690af22e442b486b919a21aa439c8cd10e501de46d80769183236c46c487b91b621ea434c8db10d1205646d8814912b239444a47a191ca1e8243cc8e510f121be472886e90a72394429481391ca204a45ac8b5118121de45a8876903f22d440f480f916a203a430c8c510c1212e462884a903b231440e47f7918a1fda3d4c8c50f51217e46a885e8feb23543fa47db91a61f6a3c1c8d30f051ce6475873891c723bc39c489b91ce1ce244cc8ed0e71225e4748738912b238c39c4577912e15da449c8950aed1f6e44985768fb3226c2bb47d7913215da0eac7d903a91f563eb81d48fa31f6c0ea47a38faa07523d0c7d103a901de3d080768f231e8c03b40138f22004a3c6c78d00251e0e3c1801286bf0e841af435987420d621adc3a106b50d761d0835c89f314f427c44c18a7e1302262c53f0989130e29f84c2898f14fc26344458a821112225c5410895110e2a08442889315042244405878a1012204c3c50811100e1e284028aab14ec2aa45518a7615422a9c53b0aa549d62529274a7cb08249f253cb87524f2a2b2c5430ac94dee1d3937a877b08741de539b8a864e6a9a8c54726a14e061d49380a72f0f3c9cb5371868a4dc298fc5af263d4ce61039338a69b177c9a6533f84324cfa994c66d26514c1e1d09306a6070f0c98152c1875a4b0295ac3a925690a6e1d6829a85430eb4150445b8a92116a283c5450a0d10761e6841c88ab152422a44538a92114a22cc54908b10c661d58318863b0eac18e431f87560c7a23fc3cf08fd0db61d4836c86cf0ea41b3436587520d92243c3cf090d12061e7848089af151c26b44d58a8e1352269c54709a50c5e1d5831686370eac18d43eb87960faa242c3cf0909133e2a384ce89a3151c26843b7874e0eda1dcc3a707710ed61d383b4a803189c944450f8a8a143a285c5450a1514262a285088a1b1514286455f8a86157a2aec5430ab9158e2a18562a7db0f2c9f653e786864f9a9c5c3cf27150e5e1078396a5a3151c96852dd87564b729ffc6290ca14ff60218240a7f7056c9fcc8890f8323343e0429d847a090c2d4829ca7ef0a6406580c300d11f4e3e981d48fcb23343f24875911e21d2404c8cd10114fd613383648427084c07a53f3830a06da9f8c20f07754fbe2d685a50da51b6e01f86daa7db01242d783eaa7d7032c0638020a7d315f400c8240a7cf0eac34e813b06354f9629d876b0aa94f8e3b584e70a42047c9db931927b14f863128648a7bf4f7c24684a7094640ca9efd3df0936125c81a53dfa0c212bc8fe4483879e120a853d0a7215212bc7e650a7894e128c7e24fcba7be3f2c25790a6a7bf126c24b8fc4a7bb0eb406192c0a7b704f49d653d983f60dc49ebc17b03454f5624d91fe838b1d9429f93cd08de)) (q (ReplayFast.packedGroup 6 0x1664122803f1955566e1d483ad2b3317c40448276ab2f176c3ed55958bbe101aa47d48f1015564e2bd82d6ab23138c2758a60ab1f29944f684e114e556362a080bd03a9562e3aa87430ca207bc22c8d0b19d633bc21f864514b13a8e1d583ad0b5e01241224e83ab163a8c74786b31d053a8e35b86b51d45562e6e08dc70d623722ac4c5cf0da1561e0708096ab0b16641eb55838c7a17eaac0c0750bbe10226bec07325ed35e6039809a9ae318443924d67916a19ea6b2c1b7085a06ea6b1c6610d0935861d483ab1a37046433682d699a7000c0028265182f4a4c1624b1b8e960ea43a183ad074e2c6c13d8289050a35846bc8d6719a6359417982db1afa1c846b1870506a22e045de82a3182d334e58d82851ace09ec6b0828907521d543a183ad074e0ec466982e91ac60d445db8b79054e193c6094cd39ace0ec46bc874b0eaa1d0c1d683a71afa1c843828bc9171e0a9c3278c509637560468d8b1b19a6359c17c8d7d094e35c2669cd651a36334c0f781dd03ca0eb41d3836f03320ec40db8af5160e0a9407989f89637560468d8cd30e960ea40ee81e5075a0e9c17682f305b6359c0db8d7d1ac60664ac28af516362c1c1a882a71ac22cb413e93af2b0635e2ac2cd6707520eb4ac2827d1ac20d4457982a3160956166be8d670e961d0c1d68d790e421c1458782a31601560e3828b30ab030bdc6b382e71ac60bc46b282fd07521d0c1d58751074e0ec4ac0958304fa35841a88be506561b5460a55839ace35946be874b0e860eac3a883a71af21c843828bf306561b54629558185ee359c1738d6305fa35f43a583a90e860e9c5bc83511ac209f46bc957f8e421c145c7557d8b0e4b52abdd499013555e6038809aaaef0d449adc5db26b555d641c83d2aae700dc1ee557187560eb4ab7c03f047954f6271953caadb0e843718894aad7076c0f1950c8cd711ec26b46678cd6199aab4c6e30e2153ae01093eb29d5506e3bd941aaacf1cf426a556584361592ab1c1db255955862aa93bb0d85557e2fa8436aabb3ebc0cc906aaab704f40b755598e7a1d343255557810601e421b5555815a08340de5553842a0ed2aa8c3d50b660fe2aa7c1910dee142aa83c75f2a0d55363bb86d4818302fc0608020aa8f1ddcaa3554b842e51063b89440918b05ec371835a843b087446255498d4a0c7aaa3c2110ac5551610d92bc87270e4c1dd55438d2a550609a830caa7f148c0d2553d82621a34262545595da5154560553b868e1de4986545586ea5152406c80d112154e6947802105920c6aa9bc2cd06d154d6057933ea84b07f40be8517284a1552a90c32d2a4154ce196812f0d1e0c32a98d531233e1ad493855318d621adc8d1552f833a067c7a6552d828e135aa38c20328e154ae3709444aa53080c0ae55278d1a1af2a90c12f2a4154960c081b6aa47045c08981f285c7517c09d82e302e154863b2820309d651c2a8fc391267921b60c28383036d219e370851926a51f16259886710da21e43e284f903920562a8ec3a9030a07caa59c0cd0c4e52caa8dc1872a33104428655178de21bd42c24a5b94b6323453b845f18d9296e52d846308c231a252dca7308ba296aa8ac633019e1162a6ad4d507a551463729450aa27032c11a829ea79b14ec2708131279a1562a7fc63329fd54463708710a9ef53dc0d1550f90ae222a9b6c0b1070e4db2a86c0b1036d542e0a384d4aa1304f426a55078aaa500c38755058616203447154458ebe5112a81d3eb053d54061e783cd0a1153fe067829ea9fb104c0c7850ca9f7102c39d873f0a1a53e60f192ac98471b8c3708c22a9ef1f3440b545582f61b8ca2a81a4a9eb1f043d154f38fa6068aa78c58b07a553be02a815ea9db514c3875459a8b20692a75c269255d53a609e9348a9cf0e8440987a106b604b4a72c2bf0635538e0be84f8a9c3078c28654df8f0e224aa3ec37f28f95036067940ca9bb00ac1e994db812e53663d7883aa9af20ec1e9478d8f1a1fbaa6ac5c329a71e1c41954cfa4fe06f4a6780eea9a3139c9f254cf80c6527aa66c3df08b1532e37a826f06d5525e1d49496a7674ecc01054c987be114aa63d1db204612bc8d654c5a76601a2a61d4030aa953060f180f4a8771baca1d54bf8c1a193aa5ec3e308a9057e0fe84e7023e057c9db54bba5160ff2a5cc13b02e152de0c3852b037952d61f0841ca9670f8c22c54b1823e0682a57c87b110d52b63e6882aa9571dec99354a98ede183497e547da8fe099c1dd81d703b651f2a53c74728b552960ed83baa94721bc4428558a943048c0db435d82f60d72a4fc181030600821aec37506b94cf610c933c90ab21ec42a415fa7f2057aa4ec73d0e8a1c92a4dc5ff29331ebc45954978de20da4333c6670ead525610794938efa0eeaa48c73f053d523e4468558a91b1e3c3eb548b8056026aa44c6f506d5521e37585290e494dbe133945b03c64dbaa42c17b06e20692a41c1f92902187e1ba861ea903148c3af8556a8ff099c39d873f06d6078ca2d547da8b61d1c1b5435d8dc60d72a3dc77b27a551e63be8650a8ef230441354758246008242cc859113150b629982111189072e05981cb285951ce0c3943aa8e315649fc815ca80b1da4a029338a8df1e1c455546d8ee214c4a0d546b83d205b2a0cc3b328320572a34d28f0639519e05e8448a8cb) (q (ReplayFast.packedGroup 6 0x2d2a753c7870b7d3a1e46588969aab3a9c17e8d549ceb12e421f95cc9aab3a1c75393291cea123c6aa55cd8a86151c2a484e718ad572e01c859d07b556c60698068ab3b151c2a284812716005c2bd932e9d4f3a9cad8959d1aa957264258d26ab8f080cae2c7650aaa570e9dd86c0ab8304c410184e10ebe4fec2aa55bf866a2ac25ecc2ab17b156f617b8724ab77163c94f55b98a8a1524adbc0890be21072adac71d0a6d561e41d87af2b0d56ce1778170817702e405d8782ab634d9473a8ea7091a3a1aacec4a71d0d563e2a3854525b155d60159574ab1704a429b552d8a8e1524ac5958f18b254b422f8a62ab271d4c3a0864aab231ea43cc552d83e2077ca96558f83e2151c0ef854908ba118ca968a52ab1707c42a1854703be152462b8c7b08c22984a96c06701dd54163a987410ca1534e1478230a87b50f4a37c2fd1a06128c68c4487821e121a451c8b5114550f668184a519a14e06aba88a4a6cb151c2a2931aa65319849c5531b821e120296cc3cf26514a8667693ed19a91c4e3af8712a5371bdc0c8836a9d3f0ddc1ba8abc9cc32bd49a08afa9cbb08541a5930c9caf14ec28f867711da4eec35e4e43870a4e0271fc7750db13896a6985c09c47095c96c4de583ae50f26ebd5912b1d372601c82308c3b08c4119861d0d1e54126dcc2c525264d6a6d2d2f52b05366637585069b2f1ac42df4d8b81be02726c4c073012d04161e3810500de1e0a696c1870a1d349e03985d9080d09662cc82589a3f1a9ca964d1587d601041ff4d0f80e6176494d84069a1709b40c683648fc308c415c87f70fc1335e66b8d84845f0c0c147822e99f30a3c3fd4cefab1a2262675c0f506a2176c1478260984b003c1624b23905a2342402cc251852145c59147d9858a20143ec481b81ee206a66ec28f1609335e14780f499a715fc3424be987520eac1d38be517d20ddc5884ccd8bb617fa656c24719593316147826299830b9c6b082db19823314693849b1b71331666082e105ce35846628ccd1a5a09ec6578d1e998b126c67c8dd704f632bc6c54cc185b60b841748d151bca372413d8d99195f0ec407a8247075a0e9c1478b5c995b0a3c1d882b699570ec419c4ca380e613c42044259806e0962650c599193318f42e048db8b32236a58dc05b26ee170246dc6450b81096621f83da81eb56c458d88db01ea096468595710046330212ccb1b2ae2236c07a8caf16363a8c64c80250046333467582f10b32337412c9365114222b4abe85db0bb2335a64dc35119a5326658d88db01ea32640148c9b1d4632ac65795b728de2284456957d0bb6328a07accaf11b656c458d8cc501ea009c016858f1982567464d827b194256dc31f8ca78bb6395a07accc5195e56c458d8ea301ea329c21183f881eb07bc0ee80f519dd329e6628caf0bea56c458d8ea30eaa07bc3a181dd195a36246538caa995b17d4ad8875503de1d0c0ee8cad194f192468780f5194d362665788db113e343e6d2827b1b11227e21f92a1254e227a662d571163532be46d8b1b2ae2365c6628caf19e733cc013802319c933ce654802b193132be58d95712b623a8c3aa874308424c6c3288cf3198232bc64c4cf3ab622c6c751802319e5331668780231989365e00195b116363a8c7118423085e39847218e9f1c4a10fc44f88411096101c2ef827b1b2d388e58d95712b6533bead88e0719de108c71f4cef8eaa2c6c75181ef0802116c3a195b10bea192c7118cc11cba190c21f80e514b1335e66b959b19dd51be2cc93658b0e4b629b1c5990b81371e6e388b09caf17046f0d46f0bf5371e3d6959e99e733cc072958a9b5b1e643d4959e995f07bc3aa8459195632bc656864501c210fc52c4d958ca203cc32280e114b1236eada88da9aa34a9c20348db87520eb458d83ab047e15e411e801504ee55c4ad887550e86236c6ca8ca1194602bc144864b1b12329e0728dac99470ea41d68b1b075608fc2bc823d002a09dcad88d952ae2371c65081ef03ba183c0768de091b735446d28b1b075a0eac1d4823f0af208f400a82772b2655c4ad88ea303de07740768dc70c1e0a1c6f08cab1952328c653842111b537861d683a704ae36b49b280e519e5371e0f781dd01da07ac3aa874307561d441d3864b05160be417b82ed02da1b4c4698cdd194a03746d64da59636564cab895b11d461d543a180af05120a143258da5195632a46518ca70846236e1a88caf195a10fc46d4da59b8e36b40728da49b8f0ea46e38e0b1b9a095c31f8dd186a22df26e3c74b07521d0c21687251b5a03947308dd11cae18fc1a88709185936b61d683a704ae4d8a6a8cb1b2b2655c4ad883a90eaa1d0c7038cc11b5a3544685842f015e0a143288e5d1d3e3784072864306a228fa6a8d5b116363a8c71183c32b2636b4ab88cc104460eb41d5823d005e01c406e959f0f4a1e9c3c1879701fa016c6e38d50ab6b2c6cab895b4ab6f09541788ca49b8f56c412982f11b8d56d658d83d12b6756c475183f8ab632c6c1d583ad26e556be3309378ab5b19842c255ab80e201cc6c2959b1bdd1fc62ef87f126994d9e12c8027107620cc3cf878700ba0cb49b347a390121e8aad4c1312a4e569e962815aab4b1c6434255a3806e0172ad0c66126fd564e1d483ab075a08f411f80172b25567e0388096ab3b3a8c1d583ad0b26) (ReplayFast.packedGroup 6 0x3632243cd5508ea161c01580070fc2121c1e98835115a20ec3d7883125520f0409985110e8214e43a78545044601c42ed82fd0b6a4d6c04b929f2af217ec3ed86d107420d3c611817b06ea07e431c863b0b2e068c3e788e282674d942b8813310b2195c32d82fd137521662c3802b07a620d445695831c9d1e269b287891cde195c17e8e9282674d940998dfc8f134d942c395b90f1220166c395d71bfa088c2ed83c71b4a37da3c4d3651cde0bf424b8e92890f1f84adc84871b22361c24e8d92890f1f846aa95b9100a195424388590f11201640287e11aaa161c3a487410e9e0bf438f86d113a6227cae895cc913f227c74e8c8789463a024e9c5db0446161caeb8e051c2a1c0c4e992f293770b9c6d8489f80560f042ed82230aee4bcc3d485252af1216642c84a9092e39c242cc5db0446161c6fe95d710b23812402c7e1100921661e387030cae4bca402cd55100a1ac470084a91d0120166aa95b90f130bf43c445b58bb6088c2c383c107a620c441a87db115a16d42fd47898b0e38546ce802b07a6176c3c488348fc30bf49b295b9011a35543a487410a86077c0f38545083e1c7c17b82e706d606f442c87e10446176c44f8dd91ce2369c38283511009227e2c383c70cae227c38292f30926573244fc4931bbd21666ce8e7b1bce36c432d810719291f866c684931b2513c614787e088eb001c6ac93651cee11d420f8e9905fa124c75544759ab2383c9b28e7705fa11c624b8eaa8267196c32b8da305d63852004cc8b0a2e323a003c4f1026626ec01580072a0a4d942158dfd1aaa02340f881df1bee03cc3228c86800f35543a987410c96008c0159365011a21640038e331bfa32dc1f78e19113e393a003c08d03e2077c003847501e6332472a40078b0e00ac0048003000e37ccaeb85d925aa22a441e87db08e2102223acdb903be07c404680f30b0e008c00085430a8e17646648cb30c7e0fbc96a8e170b3212e423a8c7a999318f4643c0e10a8e15146434859a6ca391c73b8e0f19923a341f78e651c52216425c952c937704cc9b289bb1b2a39d473b848d1d19561e3228e649bc70bdc6f14e7589e204cc2158d551b2a16249b28e751be637f4aeb83c50cae0bdc6e7827d1b0e088c3f883512ba939d69b28497094639ba6dec43f2b95365627881331376365473a8dbca6cf0bdc6f34e759cea10ac17e8e149ceb01cc6aa858b05fa39a4ac383d29c631ebc04b4d9585fa3aaa4ddc13309e235543a987410bea192c6ca93651b7a38c431f89ba9c630bf473d49bb8bb201cc1e285870a86151496a88a9116220f43d684090136065429b86fb0b0e151c237847113764bcc2cd859905fa35fa6dec2fd1c9536563a987410bea192c6aa84f102664d946ca8e331b7318fc04681f10a8e077c2a28e3101e603846434d958ce235542c385d91b2a1ebc45992d49b2b01cc3a085f50e92150c2a2809b032a14dc17b87209a77161c7348d7f25de327e21f88a9107a349a64ac3511b71321e535846f14c521669b28e770a8e15241f78e291d1a39d421f84b915a106d60da85430a8a56d230ece7b0d6636f22eec3031ad104ce69f81331a8610fc6a1808d1aaa1d4c0f8874103be15246ca4475915222ac3c2878707ba137c2df41339a7e13c46aa8d3b0266177469b84750856356223ac5490a8e4fb468e83ef193e00d412880232b3a351c1108073078a57842c385d908ea227464c8d4288eb1e0c23a87da8bbb13c469f81330a92151c69d93ed1a3a088403983c51aaa57842c5802b07a620e42ee8d590bb21f5c32a938b08e2351a2eec02b0b160f4c419878710761ebc2a4854727da3474af085430a8a092c2e185c10bba14dc0ca80951a86118c2308c5709b635322eec58b00560f4c41987872bc215242a393ed1a3a092c2e187191abe1ac46a641339a76077c0f3808d2b9e06dcaed8d371aaa1d043a78133193e0104643932f1abe15ec38e868505de1b62099c02b0b1615242a38d3b27da34741108073078a578464a853904a200d442c83d31abe20c441993290fba20f43c187871a8e08cc2048133020e170c2e093670bba1d8c30e55cf9a76573c69b95db87de327c0468d550ea607c43a081df0a8a10ac6a180ef1ab2192406f863d14d5573e6aa80730b1600ac1e98831107a10242ec95cf1ab1321e039802b1aaa162c6a683d3106220f420288330f0e57843a085430e9e151433886b10da216fc643845d1a85573e6a685430a8a14dc38c84a31abd21662c4803504a2008c03983d3106220ec41987dd107a1e7c3c3823304621024202805b0b86170434780bd0c36177406f86af10b21122278c4f12b9e576c6a755e18a8e15242cd85991a3a577e9f68d3aabb7357c24f8d4cab9f13c4ae793652bb6122424f8e7aabbb32dc1f78e18abb73a4c2498e6e9b97372c35986b11b89372e74986b71b9557663df886f098d367e17382f11b3d575e2a385490b3616646b493ed1bd957561738da2aba7151c2a48d7327da3872ae8c59b0b3212a46bfc5470a9235fc9f68e2c890f151c2a28486ab9f13c474e93651ce2123474055cd8a8e15242cd85991aea4fb471044f19aaa0bf427854d78136328e3d794d689e34ca404681df03ce353c69f81b91a8e13c4ae68d590b0e1764651883d11524b52ae6d5cd033e0a1c69855cd8a8615145a3851f0c22)))) (q (q (ReplayFast.packedGroup 6 0x5202732c52d2875397610b93149caf14bca3947fb84461fea417c76b105d35de3b993708fc31f846bb4e47a1f60a3c85b4e2983ae078c0794e1980e2176c1314e178b064a4401083e709a9383e28994d09bcf0834a674de3881e032422a4dd98d4e542a6eac59f0b421d5a6e5c52328090e4e10783929b73139472b430b8d1e0c2a6d3c2672535369603e8079255d367e2ab950f089136760c3850a9b2b08442af4d938e9a1d1c33786249b2307840ec81b89b1b17a420e444b817a18842254d879b0e03940708eb49b0f3c7c06e8f9e9b030cfc11f4d7f8b3608c26bdc549018a07ca490c9210b0935d60fd82050402275a6b7c20904022b9a6b6c53b0a7e31f26b5c4e70a4241a2570cae115ce2b8426e8c7c9a9f18ac2c24d3b8a4e102ca7d856303ae076c28687472559345605b84610c32112267cc76d0da1338e3bc8e5c99bf086c0794cdb869205c266cc48f094e129470a93291bf93356599845d1681332626c88e5295e154a65bc1fd034532ce0fe81a4992b07eca4240bb816e02ec645c7a5012d311e32c82c298471d9410194a32a792f662d9889f0265274e31e843f097231624d7c76528491f866b987e107aa16cc1fa89d319aa26bc2168d74935f274c66a89af1ad61f842a185490b6610bc6bd95931ada153431e843f18cd274e2d989d2935f16cc3f083d5135e33544e9c89f000d26be21183f4913f227c4d789d31c2a129c70049d3895e129474949af935e227c9948dfd094a39ba4d7c89f023a1f8424c849b1ad23854aa8846d0ea607b40f3874f007e0bcc174831b02364e8ca75823c913f1d4c3a085b3113e10ac324841f023a1f840f685430a8e077c3a78549135e4ca44e9848f1c9e0bcc0b886d9278638cc21f8c6d0c7a39da4e9c1ed0e82077c3a782f305f20ba40b886d91b8a0c6c1dc88d2935f1d4c3a085b3113e10ac324841f085a1f841e187db0e9e152436889d30b12129c71c8d031caa3a3421f863d0bb2349c6368673135e52324e9ce4b1a3234ec755489f913e4ca44e98e9d094e3a024e9c4ad09423a4a4e6c5b307f9227e44f89bb89421254737489f9ce2123c74047e18b6604ccae984a7091e1f8242cc11d02651f6e2cc859b0fb6574a3f0cd7f26521f823edc5990b3621646bf93290fb61f8424595d690b316cc402c4a702651f6e2cc859b0b664ca43f0848f0912001cae6842d0fb51f862a385491ade4fb470c47db8a8e152495047cf8fba1e5230ec22319f111c669f95b91a4104ce6aa81330f9e11c4af0861d265210b46a38d370b1610c46ac84271a7e17641e382f905d234c469182250cb6041c3ec835104f6348230ec4711abe11c430e8d550b1257843e781330ea61d0421384311a7e35643248d43078a176431e87e111261f6c75347e18a8e152411089af1a3a10fcaef47db8aee22b433b85f88c3b151c2a286570cb2351c96c8d2288e31f3c099843102661f3c17893650fb60bf430e84711ced18766aa87cf02661f8417887db0ea61d04324842d084e4d943a786d3100a187442c87410e9e1b4c3e78d550a8615246e580af14b5216672786571cd120162a385490b2634541fa461d878218747348e4b0c7a176442c8805112521666e589cc8c3b18fc1e09365092e187471989cd0b7e1764a6f48058f0e372c2df47db8ea61d04324842d084e35543f093650e9e383caeb8db71bfa37cc6fb863d078e176417e86d31c2a1acc32b89cd0fb622742df47e18b0e162c2168e0e8f9f04cc0038cd105e2337c3e78d131aaa1d4c3a0874f04aa192c31f82fd0da634643598bac8f9f50f42158ce88b6b088c2c3959682671d243a081330b6a56f43e7422f8b3608ba3e7c5b502661f3c17e87e11d563a7438493668fc31f8438187071bc51f8674c870505ee377a3e7c5b50266001c6aa87530e921d040ef81e70c961f843e78d071d320a1413d863f0776377c6c9836b18a230b41d883511b3d1f863a981f10e82077c2a28c8b0c7e344c142827b07764abc5ec8c468f9f1f3c31f95868f9f150c2898c8e801300245aa45b59a9e04cc6ac800719a235543a9874903e21d040ef828504f602bc6988725255e192c1dd87090c7e31445f182a914f104ce003813305123342243c1070cb61f62099c27d026616d43e782f703ce1d241b58d550e821d3c17e82e705e21b4c391842f19b2338c68c8cdb090e337a3e7c42f1a0d16d617b81e70e920dac6aa87410e9e361c7028dcf05fa0b9c1788e150da61c8c6d18db7090f1c1c1a886b3185d04ce144943c800f35542a28549000e56e409984250bca108420e806b0b6a1f842438d931b0e0bdca7887cf1b011f860468d550ea607c43a0854303be079c2a2802b1c0a37dc079865105ee03843228a6b14e206f428b8a02890f15142a485e5083a01ac21084251aaa121c72d8df705ee53c46ea87cf90761ebc3c44487884210946aa87cf090e53c23e7c08d03be079c70282f71b9e06f40cf80e1011a35540f881df0c1e03cc3228a028f13067c04d45b59a42350c69b858b0b2f00ac1e9848790761ebc23ac0e12b3d04ce0998d4d0266001c23a8d5f090e127c6a744879abe107c2518d3688eb001c09984752652351c20f848b1a6d11d609984752652351a23ac1330912353a099cd5508ea161c00395b90fc24d9409988051aaa001c23a87e10f124d94adc84870916) (q (ReplayFast.packedGroup 6 0x138c63d4c81ad9e3204b6196d92d8b137c56f4c81ad9e5b1464096daad9f5b3cb6196d909be2b1c1558aa6ad8713ac27196c2ad9f5b14b6d84e12d9d5bc62d383eaaddf472c31f91c8addb031422a56eb8eca1d9c62455d78ece575ab74c037006a42c2aded5bd0c8a190c93356e78d1a1a3c60056e5a18e0a3c88456e3a20a0a3c86156e18bd609dab6fc14f20ad55460ec9550adb75b6c57456dd98a22cb41ba8c12adb72b341558aacadb32b9456482ab15514ebe1cd8681275d5996b399664adaf16141699462adab543c9f256d38b3642c2b68c28901e15b3e5eb82ab18855b0eb618bd2ad9b02bc07856cb85160da413b56c98b1e4c92b63c0bd1b3d5b166468c4b05562f72b61cc7b055630fab60c7550ea65afe03d807903e55af623e850aad4f4a34b538020ad13269c4cb8999126226243ad86770a821a34b4456bb858e390cb5cc1e10635051e0a39671063d5ade00d812aa983075ca6056ab865a5aaab45c11f0a4a1d7c273968aad330764b4c56b386665acab5ad2872ad15ace27496a0ad63145c0be92b6ac6b148cb1a9392ad5f11745df56ad910e07243e481a0ab4f569c36056ab8eb607dc274811f0cee5a7aa8dc383059e546ab54c6810cdd5a9e092816cacd30cf4b3456a588ee19ba591c1fb06ee22e45919678abff07dcaff83b2ad47149c28556a1823e08041bb8525117257fe414882b0f821f34aff569f825e1a3cb25569d83b2134a1bcc81b06f15a6e18d831902860902b4cc1e901e55a5e0eb83baad2b04b426b56538a4a594ab49c60b0c99121e1128486ad234fe42aa568f840636e2b46c2c706d11afe9dd86bead1707dc2aa8889110e1f043e495ffabfe056ab44d56d0dc60dd4b43c8d70e1d5a1629f92d50dc25a0e43d889aad030b84390567f8b3e1742b3ed29f06ea05eca7b4d4f8c5e353ab3dc2cf06d159e63ad86770d794196832848b207559de836863f20d559d61798720ace70f3c1e584ceace30f3c3368584acdf0f4421b566d85960c6ab35c327013959a6165945eac93080c27596492c7622229fdc4e70406047c9fd93b6accf1b940bf84f8accb4a4426a46c3857e19ba35fc6c30e5a1afab28d6511791598e10b8564acc30dcc371965f8cee1c3ab2ec0d103e5596e0fe89f8acb314b4286562389aa588c2675657840604bcb2356558dc205f4b29c70f28a7514c0d156518cee2f1ab27c1312831530ea619568ac9b04c43af94709193232435e564bab4e1af2b24c4eb0ab31d942ac5647a7f6154ab22c2c725b9590e0a3831ea92b0e3ca4a4713a9861c4ab20c345273958fe09a84c4ac7b1cfc3a686d0ac7704bc3e088cb02ba095c04e563980aa54829e7d3cf0aad58de10181ff142958d698c8554ac6713845d05631808211523e1c12f0ec65484a9486450f86233c04e562f8ebe147c2aa562d8a4e1572b15c1d70a1558a623784c4ac4f4be40ae56258a460ddc985562382821212185c12f06155886286850703164de2a10c76b284220baa47c765291d131e34684c691932304464548f8406523ab0fc7690ab1523ea9984eb291d58769bb9362ac371a3c19686c0ac333cac31f8f2c8c6b0f7c31a54f5a9ea056ab0bd2c502b958567238643219a0a3c888561388ba5482b08c7090e0a4672b07cfb3095e3d32b06c19103121212b05c4eb0eca58260ae92c50d791ec60a3831c81cf1ec40734dc98b3a3722403c8072a85581e0ec84d4ac0b076495e560383f60ddc45c5601841a03caaffc1c9034557f69f68045053157ee6468ae91903138464055f9811210daafbc32b17dd57d65c5832716e557ce288843aabe3285c50895ef88ba2852941d283231618fc8c455ed866a2b2aaf5d5eb1dfa092c76955eb84ae092484955e9953a2e2c1928b72a8330804a0c55e7953a139c5d355e58a5a1c7aae9d5d315d2139c64655e3959a139c62555e180920902aefc4eb13d5560e0639582abb730dc22f8c48abaf0ecc59186c0abab04c40978c00aba713a42728ae4aba31a3c6dc55cf988a146462855cd8f2a016aadcc63f23f156d6adc95b4935f13ac4d755bda48618fc92255b98c8a190c83b55b5a0ba18fc82d55a98d1e04bc9cc559d807e00f418f55978eca080c2758558ab1b4a2c1fb5297856e1fd43f44231a52e08c2ac3c28f2591560e03e8298aaeb4fec2ac52fba5f6131aaa8c1e901d94c2e9f2930b105d4dde9bb805aaa7f0864986552bab86156204ec68f0d81026604e800301314c96013805b264a223aa8dc18506d1542e8e495058e0a4942a78ce870d81537e0618298a9ab0a5c31a54d1841a06daa67c56d2af952de2cd85c1113a22943ee883925560f4aa51c65901fa0b12a46c02b1c4b38941e954858b361702a40c5d92b7551ceaba88b0a87b03f46234487878e121aa1dc58b29a91fc61e287f0a79b138cad4538b84064f32963d38b258d4afe2c192be9c2f1a7c70b4cc98a263322117c24b045d32662c38c98a84b00ac1e94db98eb636e26c5c0231b15505e2c395829c47161c71154058a2a54aa9c9c1fd2a7d0b8e19e82e2838b137c0e25371aae24e4a570d3c315c1308e26f8c229943161c65053678b1e4aea977c58725dd4b661d2958ca5ab146ca0b44f78a3613da476c53b11d923a63b288e8a5431df4986466b8d3e19aa94fc375118943ee297951a9d4f0844a5b4e7583fa) (ReplayFast.packedGroup 6 0x18623e850e80bf0184000805eaf971ddc2ae57c989aa59940539280af8f5f045b28a1705522e2abe2c5e508395f0e2d58756af835f0415a82ab14115f065ae82ad141d5efe3bb85628247048c1d693eb03e6060ca3a57bd80424fac01f829eaf772e3450c82b517595ee61cc8129037d5ede330847eaf6b14cc6ca57b3873a5ec63088726af5f076c0f180ab2dee0302bd6c347076d5eae3a3873b0c955ea62e59312af4f02c40df57a587361c9abd1c7470e76193a5eccbd91aa9587610b87d78eee4af22f1c5790bc64cb42e8478f806e18fc2c382572c3911ce1e3840710a21e3c00984730fad5e865778afd05562bd2bcfc2550496422abc0c37315e55dee15882a32ef65e02a9bc0892b3254dc0105799865e0c8c55a4c3b964a303c1ba8c3aaf2b2bd45c7837516f15e0658f8c1186e62d5258ecb1d18215d4614b9784ae971da43af8c50ad5f0a9cb574b298a42144c5944975aea225d2b9fc24704aa427a85bc24704aa42dab9acb6705562e32b93c58b28495c362c79424838b144c0e256eb84da5e02a6ac5eb29a95a060d996c4989b1d94626566d83fe5c32b34c7632dd55786350966c86170cb418554678c42519aa8dc7772a894ed63509668a6f71bc4a8d47b18d4e1ec2988c5af2bc119ae0a0866aa1f71bcc87d40bb80da02ea3ecc2250fb135c6bca937b2d9a1d1c39f874d00ce5cd4308931107920e6cb9387252f0a10b46b888d32d320c726b8c74d2d9a4c441f787470e7e18441cd87210d021c9429696231ae210b41e497272f0a0fccaa297952e6a019cb4082fd275e4dec7148e43250632048079091232a4574bcc973ea6231cfc30897952e6a1d543a387530e9a0e6c39086812622167c9da973b879a5cc2988c6110e8e1cfc1cd872107ea0f2c2d397272e965cec9889730af3b1d942aa579b90be22aabccc24b2e9d5e5e123825521895e563089674af27107cb764147828e4b42bc8d1d704964272b97d72f26bd5e3e0b181f2af1b2ea45ce84e315355e2e3d487feaf130f7c6ec578791de4f7c252848b20cd5e1601f9758af072d6c577837116b95e060c696acaeff1ebc45985fcaefb0cc45735765aeca301e1918331180d5dee1b88bbaaef346541259090aeef16a411f577584ce5ab2bb9c4d915bd2fb65f6832915915d46ba882a305622f6abb8c5eb05155dbe5b5837115e125d64ba8b88aedb2a7454982ab15195dae5b68b5905562dcab19d633153e137c54b563389d658ca9e5c2c727955da626e8b9caecf5d3c5c554d58b525352affc11f2bfd5a063a3873f05d25a02b3ac7470e7e0bb4b3a5333a6664d6470c576598960cac5f6576397122dc41938ba8ab2b01d4aca5761891e128492e5063894e127c2469062a6f708641c8937aaebf0cfcac6575da00a405c24b900caeb7257c4a1832712955d662d48240aeaf132c2875755aeaa12bc24c9190aeab45d424d916aaea7003402c575198920a9c5e1574f96fa0dc457e4975974e0aac5b14941928225d44d182a712dd25d615882a312e925064ac89410556252aba6c7470e7e1c84ba5c6810c495d26afa8bacae8f161c2c79206ae6b1cfc3a69734ae8b4a340ba525fae8a122c251925eae8b49ac24b9258ae0719b4b81549b8bb601c4a4d8096ae771d1c39f87210d02353a9e6c11f2799578eaf184e92e755d0ea918480abaf1a34aeb5741a0c6125c81b573f9596047c596573d82fa145c65b56a98e8e1d34b54573b89ca2b22b9cc10d025535ae08f8d6aae6f054480157358d061b52b99c68d098130a61e583c907ed2c76614837306ee2c72614cc2906e22d42b98c0af086d514e371817b28a55cbe1cd8267059e4f2ab96c6e102fa147427c5453a8a61c42b95c0af19bd5ca6087866eae4f0e6c3a3873f0e425c96340935ea63b39d498e835c985f30bc1b98377164130be5ab8371185d18d62d38634ae475c44528572183c207a4045928cae3f1d543a985eb04ee5b6404081f2ae3b19dc272851f2a0d5c6e7bc80dd1de95c6601c8232ae2f539c44256178262585ca934d71873a1d1c39f85351ae150d62929434a6771d6c275933aae235c444fc837514755ad6b5a835cae2b4eb42c25713851e3f92626c76718995c461b9837713ed5c3e322864324e15c3610081f713f15c2e31f8a02ae134624358918cae0f4614b82d2470d66490ab56c38106d5591e3a3873f05120a143905343872a18449a145538406154cb56964681cf039c2ab53af8e8e4ebc312552b8eca1a3426f952aae070464242570182524e12b7fc53708651bf644a86fd0d715ae616396b906d1581eb0392bcadfb1d7c6cf56fb872a4d0a1f4c3e900954c263a3873f26112f565ea96fb14494e0e9c196fc97ab2f5415682a918814e0e9c182b52dfd2f565e082b517a95bf6b7e8a70adf7291c1558a62a70731241548bdaa4ef5bec93b8c4f05522f8293bd27727055beeb7d8a76adff0ab45e14a338d1a28cab7eca290556292ab7dd277149d2f5e2708bd6adf313ac2718bd29baf05246eb4f699eba0a3c7b456df9e3e5b7c8c248e98c8a23a2b7bc399024e06da149c0bd05255bd60509698989b1d6c62656f3a026191480554c38a46530ab6dc381058e342aa15c21b28555b6604296e0ad9f1d9c1d94c11965630441ba8c4cad8b043c09556c3ac4a2baaafdd5fb2d865b1457256c389d6))) (q (ReplayFast.packedGroup 6 0x39141fa853f0a76150462b89ad09aa5f342768c690cee3aa66358e97882214b430384329c8b150429d853f18ae0fbc1f98e85093e129c2468e951aa639cc296852f2d8a31ac09e97cd172719dc63444179a9e114c22c841703d25fe42c2444f83c6113c287407f8a8214f429f853b172601fc6398c5f2f3621de26884cf03d21d3422c407f8a7a14fc03f887718ee1ddc52f48778a7e14f4745807f18f219dc475407f9d162e4c00188eb10ee2fdc1ef807e97ef1f5c34d969c973752b41d9484989d221225c9c53d0a7e39145c98b9b1d1631e25cdc53f172614f44758e4514be1ddc33b8c7694bf05dc29f853d187a551452f82af17352e4e7228177000623ac2a0853d039e071c43b83df099230cc74b807f18ca1f5c3bb961d2a9a08442ae8ad306422cd4288811f17260cfc1bb815717ed3a5e7228e8b8ee214c42ae4c61856a318243bc1770a8214f474581d903b6085c10884d52f9a1d3422c8c3318c62b4c59a811f09d221da745c7d7257a1cf439f877109aa5f5c03f4e7987c218bc22c4e0989463822722c53b0a7a150462f979b0a7e31cc1e78de3252238aebfc93490e9a1a7c2298df1881a16126a2cdf11bf612bc6a24df1892e37c2713c45308aa1d34709c1e909ad383622984550e8e078c2874df1893634d26f5c52d18fd357622984550e8e5382688c5070a121d1ca7c4d0583225192673c52d0a0d331e69d8c5c80ff150429e807e8de71bbc379858490ef0ccc424484d895e12b470148498e6e071c0e8872f2b4d211e062845889db168434f858480ff318c33b8c64800723ac001863d0b12150429d807f0d62119442f8863115622942df856d0bf501fe475800300fe37fc31e85410a763aa42328e3710be107c4558e7f0e0617f203fc63d0b1238ac75484a310ba217c3c288332b0a12bc99a888f092e00ac6808e37079a01fc70d8d4b197239b408780410041000e4758cc7000638342518e8a8853150429e8e128007331c4758003085210946828d5d1bfd10a62c4853f0a7610d442386b10946339c6f88d9b109a212443b883f09da5614253848d029237ac69a8dfb2d8a14bc299979a800710c421480031a0b128c24f8e02800737fc0018e36908f37fc68088471c6d331e6638d05085e10846808e371b36212441f885f1a2232e41f78e789a23150429d962a9a0b3a2c663c8eb0a8214ec682849f1d2e10b420f8d111c8a366c424883f10be56142338e2701be0fbc6634d05885e10ac21088eb0a8214ec24f8d051c76366c424883f10be56142338e1f01be0fbc65e4c9d9972129c64e45e58bca1612c07c861108158ae06f8466800716242a0853b301e150429e853b00061014b158848908f00ac6cd884707a55f6ebf583d2af37150429e853f0a7631cc1ef8c5eac03027cb0053978ada17e2754c5410a765e6c2328ea590be212274dc7752fb539e6ac28e1a9c93005c0954e2b8a8214ecc0b4e1390821e144258831080a000c1e94d9b8a8214f49cb4d5d895239fa68bc07f0041332e03e802091d7366c7098e791aba150429e8e2b19963a9442e8865107a1ebc7548d1701be23ac9cb8e4891d7107c4758e9a9d5310bc754979b08463922bcdc5410a7a17642014ea5af36604c752579b9c56332c2a0853b2f36210443080e508cd5e6e7158ccb1b36384c2a0853f2f3538ae6cd8e13302a606442e87851b36384cac283ef1c5556162a0853f2b0960666cd8e13302660561f98ea4b01f0f4c419962b90be58aa9cbc073080939e6c078ea91b36384c73c8e49272e21742a0853b08ce10bc0708d16b01f366c70998151d4a39e472485410a7a14fc2ec8403109220fc1f9980eaf370fb4bcd58178c7a1192c0acd9b1c2639e4724939710ba604e2a0853b2c57191423253978a8214f441e8403080a17640398ea9085e345a73ccd9b1c26107c73c4e91821e008273cce9b1b36384c1e485410a7e14ec9cb84130822102cb158c5725223a442448e7908ee5c561e49714ac571574bfd8d950abe1cecb62962aa72f3a6c9cb8e912ff63654b6284891cf14e5e74d85410a7a14fc29d8c7318be103c74884891cf2043c70b9396b0231dec2ae580f87da332cbcdce2b006e0f626cdd80f1a2e150429d827b0512366c75485db0c86163c2fd979b08c9603e070802b0a8214ec233886510be1ebc41993351d5209f4acf8d9ab01b196c16157b38a6a5ecac05c773076d60261a8828f04bd601e27f848509021a7ca8444098bb21022c02c02300b55e4e1f69792b0071ddc9cd58018ed2155aa10c20928415ffe1d5869d0ead5ff63028584ab7f07fc02a95beaff7085c2af57f98d461352a7bc17b29ee0d72bfbc1ff00aa2ac2bfac015018e090c96057f38cd219943ab57f18d3e1d5c33484d6afdf169412152878dc60d74943870eafdb11acbf5c86110695fa632f865d0ead5f9e37085190e155f962e78648a5f3049c9f54dc58eea4bf26e0c36902361bdc378847e8f9737146e081f28347047c26e815b25f213120abc12f03461f2c3e487c11012209c0ab83b304921cb418657e38d321a5c2c257e18ef20d1c9de57df8d4e5424988833d0f615f7634684e30d815f6e34d86d0afb30f7c9a497d783d2116271fc5cf1c7d4b366c492cd1a4d131e09884e3098d5f562e69312afa70f7ca8a57d18bfa526404c57cf8cfa33e2be6c69b09a9) (q (ReplayFast.packedGroup 6 0x704355800311d601fc29f853b0a7a31cc342865f0cc2102ca1c850f17a6078ca00841718f523ae29e853b0a7e01fc63980030a5a14f429d853f18e61bac20596210cc2344243bc1910dee0da21a5c34b17250706426853f00fe14ec43b8b3f03822b746b680030d060d2463f852511d6297c1bb8c3f172708541dc4a5f80fe21346b6853b0a7e21dc59f80030d0631fc29289b90cfe353c29e8c730ce21cd40e781c70e5e1c3c46f87cd0816069495680c501c22982475c53f0a76000c3418c7f0ce21cd4397836f05ca1c3c9f388e117fe20b4475838d187d23ae0e3872f0a7e14ec1d98323173921de426853b00fe14fc6b689b90a7a31cc43b8002838301fc4268d6d000614fc29d81c1167e26e429e8c7310ef19fc6a789b90816395c22983e10de5070629f853b137214f463986710e6a073c0e3872f0d0619fc63f8d4f0bca0dbc1ba8c1f03824a6a426c07f1a76297a0e0c26f2fc60702424c3770bc9114634d934880ff114403f81e90a7a14ec42489c307be38aa424c07f0d87076c95e445188a2102ca64445180fe07a43a6845109a9179629294ed286901fe001807f299a179433083df10ed17963a683df2c4510a61e68df087b30f342f2407fa5121d1c03f81e108165d5c22a407f8e9a4d22001c07f000658b41ec800300fe1cf439d96730852157c0eb81d90a1a142c9d684771bfd10a603f85270005106e39f873d2fb10f66001807f0a8214fc1ec841b0eee34ec62d441b800658b403f43d9800601fc47585410a7e0f6433b841b0aba4af429481db2512317220dc8eb0cee000c03f85410a7e1dc466343d9800601fc39f962c800701fc47583d908362e4c3618003255a0f7c29f853b0c4e31ec5c9845717a6105e1538b9c8007000c1ec80c90d8610a41e783e31d21000e03f83d908520f3c06284170d8623ac001841b10920fc40728c9c8d8710a41e783d911d601fc20d8b930a720fdc6ae845308aa13fc3aa81db0192353c23e93b2885323ac03f841b17260f6470688eb00fe106c5c983d91a2214446a2811d0a7e14ec1e583df07c21bcc2278d2d167e37ac29f853b038e34149568c1f0e9a353c361967c8837000c475841b08520fcc701441b91d601fc1ec840b0836000c4268cb507da114c22a80c9019a0f641e4807f1a9e11f40104cb59d0a129c6a9484d88160f24087884d1aba0f8c01086f329f92136087853f0a7614b429796c50cf24de463f86650cee35b41a486d70daa0fb439f84528cf30f7ca74874d08a5105e29f853b14c20f7c23b8416885323ac03f83d90816000c29f853b1a2210b4214884d091a39cc33c8cb4909b0f64001853f0a763a1465c867987da5e4c06f887714c110a667d848d1a01106e1ec807f07c218bc205845287b301fc47585410a7e14ec62b8429109a106c66183d90cf24eb46fd81e1085a14321ecc84d19860fb42a0853b000601fc29f8c57135a10a420d88eb0a7a1bcc73684770b0a174c65e8e1b19720f6471b4cbd8a8214ec4d6853f18ae01fc4758003109a106c21486f31cda11dc2c28cc3093e333c64e8d0d1979333e2a0853b000601fc29f8c57135a213420d88eb094e127c3798e6d08ee16142e98cc307da14f46678e3b1c3e0f6601b83d91082212c2014ccf8a8214ec4d6853f18ae01fc4758003109a106c21486f31cda11dc2c28cc307da10b46868ccf1a7234f46cd8037254e0f62686c53f0a76150462b847921f614b4b628c6b027a3822661c541000610a4426841b11d63a146618e41093e3a54216842b1a1a3a8406f8023259939b628781e109a20fb4701ce85091a39ca69ac18b0041106e21485410a7626b429f8c5700fe000c4758d351d0a0ff424683e707ca106c7394d35909a108c21485410a7626b429f8c5700fe34d423b8dfb1bff10442c24dfb8a7e14ec2a08c57275a4f6c2e6955115aa31a45ca8a5709d2015465c4d3580fe21341f685410a7626b429f8c57099e1044276441b88f211dc2c2841b0041213603f88eb109a2e4e5c984a3093e123470184fd1bf52e4e6ff8497095239b427e8e7e909b150429d88eb08520ffc1fb853f18ae21342648d35172631ac33b8c690b9e319c5ca8ea915aa4dd41a382b118694dd62a0853b0daa1de461a832f1b6a128c6e14ea9869205ca69ac5410a7626b421483f707fe168c29f8c5700fe213423b8585099611e447586f31a6a063c2868e091d5139163b683490da938262a0853b0cee31a42e78c67172a38241a493750566295a704c52f025534d62a0853b135a10a41fb853f18ae01fc426847907ce00825c9c53f0a76150462b807f109a26b421483f707fe168c23b8e970b0921362a0853b11d601fc21483ff07ee168c29f8c57135a1bcc283850f03c2134c34d8c690cee52b4635442991d6000c03f8e450a8214ec4d6853f18ae14e442483f10cf210a426884cf03c207640f5814109da143c20d93b290933824742442991d601fc2a0853b000639141fa86790a7e315c6ec8bf908ee26b4a3281e1027a4a4456a8429109a143420d85850b9a31a419688488cf3150429d89ad0dd61bcc63585cd172510a629f853b0a82315ca32813d11d6000c03f8e4507ea376423c84fd295a31ac33b867918d21734300852f0a8214ec56a88eb0a7e2cdc095811f214e34d469e8d3908524c0aa56c52d00fd5196475800300fe) (ReplayFast.packedGroup 6 0x1cac13d8285255e377c392836b077606ecb6e977b2e9d1cae72d87131aaa19143a987410ca207c42a1854703be341c07980e114e21cd453147138e261cac70247139cb61d4c0f887410a86151c0ef8713084610846838e991d0203cc32780e10c86298c26c8a708e2738f43898e9907da388472d843f0ea61d042a185470a92193c321873718b11c4e21783ed1c42396c21f81f10a86151c0ef85491a0e03cc1f98cbf1d02037c389478f81ba1e3a39bcc670e6b1364740472f87e63552395cc871d3a4ca4738848b1d011c6ea6d888e8e27295c26c8a528e1b1d7c38942318462098a374c52303fa541a365c5131c1e52bc472452b830e084429581ba889f146447244058a36538a17ac72d0e5611bc26284f903a321ec43841cf875a18c43ab41c785f656ca0e0d7af26d501fe17292dc800707040bb807f000619c439a85410a7a073c0e3872f0a7e074462a8c3305ea14442278c65080a1f5c6318533166a0ddc424965315b62b4c32fc11d064214e609e93a8889f14c40e04405842e2b4c108884916690bd62a0807f0a7a07040bb8c330abe157410d877b18c229520e8c1c10a720bd40bb807f00061cd42a081cf038e1cbc29f81d1080a30c42278b328a7314ac6ca444f98ba19c4292884906ee2b44b0e8c5b276a2b6c1938bf4880b000c32e86610cbe070426981e12d4507460e081d105eb1dc4294855c83a3000c0e086850eee58b20e0c07f0a8214f429f853b18be315c4d6840507ce181c2a0853b00fe000c0e0853f18ae10141f282f507da074456a813d0a72134c4d684ed0a7a317c379844e8a7314fc29d854100fe315c001840507ca0bd41f689ad0a7a317c33085850a723a5c34245398a7e14ec2a0807f18ae000c0e0840507ca0bd41f683f103a22b5429e8c5f135a1bcc29c86cd262e4c545ca8c3503ba4b2c31682a3179907462a0853b166e26b429e8c5f0ce21cd40e781c70e5e074436686cb0cc2161438d868318d51b2e29f853b0a82315c9688bf90e1a36d46e1848b1b75113e208850e85eb113c001867f0a8214ec03f853f18ae113c34d840507ca070459b89ad0a7a317c00186710e6a14e40e781c70e5e16143658ad5023e0bd464b8d530e3631ac99886e90bc2319c31e8d568e3717941b78375183209bc94d42f595aa2cdc338868305ea31ac36c85e50ef20ddc61a46cb8a8214ec03f853f18ae113c34d853d18be26b420283e50de60f9c0e08b37000619c439a81cf038e1cbc38d811d0e6e181c341834905d60bec63593170d951cde08e8b37135a19c40b486070db21a0c17582fb0ef21b2c635471b8a7e14ec2a0807f18ae113c34d8ea900ce295c5ca83491c7e0acc633444f880a14fc29d854100fe315c1f389ad0a7a317c303844e83a3150429d8c690a7e315c3388737038e0744397811f0e3613a4190870d1a962fe417592dc889f150429d807f18d214f462f89ad0a7e315c20283e50de6070459b800314be142c2968c6b0d0a19749689351089e2fe252fc5410a7601fc29e8c5f135a14fc62b840507ca1bcc00186610b0a546400186610d0a14ec2a0807f0a7a14b462f4607831e34d2202c53b00fe150429f8c5700061014330865d099d101629d807f0a8207044d6853f18ae14f462f8003080a04f4a8497cd0e7a1a149ed87450b0a14b4303839b0e4910162a0853b0a7e315c6ec8bf9166e19c439b81c703a21cbc56a84050e1a31a438dc11f09d2592a202c53b0a8214fc62b8dd917f22b543868b370a7a317c34d97cd0282047c0958d391a521b346a995852cca210403584131096101469e470d86522e520e0c07f0a8214f429d8c5f0a5e0702351c13d0707082c0b741c1800601fc2a0853d0a76317c29f8c57070626b438681c121f6161435183e509aa5f2417d8d908e1b43ec0e080a725225c521c1c0b1000601fc2a0853d0a76317c21d870d18321c6c1c181be8e371bdc0c382fb05d60da2386c53f0a76150403f8c57000614f462f81c1135a43ec2c286a3030e1cd40e781c70e5e1c3417d81bd2aaa083c52b8c350e361844635471b86e60384670470d8bea19c40dc81bf1b22082c107836f0e362b5461a8c6b0e1a235c4708813105a0d6c1d982bf06420c9418d8bf88eff0be41748368889f5aac56a407f80fe106c22746cbaca60da458e444f9726297c3bf807f0e7e1cec00186710e6a073c0e3872f0a7e14eca7d840b1cae1c5c956844f167e1a1463f81db03d256843bc86cb02e230fc4248adc972734ec52f4b3d84320ed252fc07f0a7a14fc29d8a5f083631ca52fc07f0ee2297c355877f0d0a000a52fc07f14be14f429f853b18e61ddc63b4a5f883601fa426c21b0abd1dfe03f8bd30efe1dc43bd87771726000c331873d0ce21cd429e81c70e5e14fc52f8c79187a31dc42697fb0a222cf456d8321064e517c5fe4b3d8a7a14fc1b7837706e62cf493e8c1c95b71c3ca3b96ce909b14fc29e8c7518ee30f463c80030ce21cdc0e3872f15b621345ff85b30d76234441688b906ee0dcc59e937b18392ffe27486451d09297e03f80030cc21cfc39e8a5e97a72e4c001866100fe1cfc39e853d0a7e14ec6398a5f87be297a5c9c0030cc201fc39f873b0816113e229844f2559297e709845891d7102c1ef8d5c909b14f429f8c3d06662b6a03fc84d00fd105e19d93468383197c3308d9c80ff))))) (q (q (q (ReplayFast.packedGroup 6 0xa43c48b19161e08ac3d24a8981ea0ea41d68ae68fdb0b04116842d1a921cdc6ed81dd03ca33fc0db81990fda1cdc6ed80f507520eb4544827d1b1e2b9e1a88cdc95133a3c6ed80f50e961d0c1d583ad1d121c843828b01163208a458747ed9a921cdc6ed8cff033207740f281b701ea07ac1d481ef07560e9c17987cb02e20c0c5408b13065e5dba3c4c0730f111cde0f581ef0e8607740f283ab0ea20e9c17c82f705da2b9a160c2c11d120a1c6578da9151235243f6808d05823a2413e8d8f075207740f283ad1bb606dc0cc83510e6e2c12657ca8903d607bc3a181dd03ca0eac3a883a705d20b6c573c7cb02e21b544694a8985823a2413e8d8f05ee376c0f581ef03ba07941788caf0f951fb61608e89051233fa160ca891d1e0b043c5c2e91b510b065448e8f15ce363c65987ed0f160be46ed835101ea07ac0f781dd03ca0bf41798d490f9603f418182c099672b9c6c78a891d1e33ac17c8dda97d30c0c3e54aed851e3862573cae7005609ec67f4ae795123a3c17e8ae71bb60eb41d495991c6a352413d858f19fe01cc0cc94d695cf2a2417c8e8e9513125c7358d611b5212bc6a484a91cfa19c42fa80f503d61d2c0f7874303ba079417b87211bb62a2467f827b0366363c17883510f960c0c5f44a89895e352424b8e6b05ee376c3828d611b52163c5448e352b36363c666884f2aed2a262578d4905ee376c015870529011f365448ae9197e2b9c1cd87cc95cf2a2457487cd267a2b0656682b1153d2a26a5487cd99662b343e689ed055e2a7a3e6c7cd289e2a223e6c7cd03b22bb46598acd06ee331c5738cc101864abc12e829f1ade1d7c494945d04d62b041ae8813104a0ecc19088d3046e32f6af085848f9b2bb46598acd06ee331c5738cc101864abc12e87cd04ce2b023e6c35d02f6205c3e680f3011a4e4a659ccb32a6a27b2659caed198e2b9c3af947d15823394442888710261f244608cbd1512148c1ba817b06ba55a4659825d0bea02341c6828a99cb51f46638ae71982339465e8a8899cb081c576875f0a4639d499c80e115d2220c2fa9454997b525465e8ae8998f330c4f68cc1198e2ba4670c77b19af183c3274cc7856a331a667c0c319be1deca0d84310c9d331e0bb8acc9987030cb954cc18c522ba465f862915d22a7c158953515991a4640985230dc605ec1ae83752ada55a497193930d221a4c9644cbf93da32f61598a9e86b305ec1ac44cd899a0faa65cc3811b4d32d64cb894d066226ca654c3a3025e1f4233ac6750bee1c2a434c1e106d112d62aa84b510d2221a651c347190d32761c683b6992f1de4bd6424d849a09443604c878efa0eda63fc45f1ce931e6378967a98ef0e54c054c7586760ed2633c6830dad319634e86d898c75d54bae4c61ae06347a62ec107301930f621a97c5087530cea6c80989863163c2c5859124e1132e020949f099607ca60fc48b09463eaa60ec58b0b2249a25ffc02b17fb328c04c4bf9afb611aa5fad16d231e12648074bd3866257b25e6cae917670cbc6274b938af21742599d1b9238a10fc8df4b118afa1742568d2d12515297e6ec93110f6129561d6877b0c521d5a529c69d06352126a4f81b6845708ac3c1473781ea0ea41d58af304522c42116c737109233046d08ce5045a335c6c283a9075a0a146e6835116b51cde4248cc11b4233941168cd71b0a1cdc70580f50e960ea43a183ad048e36cc1428dcd05e60d4470887210e0a2ef2424c22d0e6e03d4046828b1092091c1768db2909308b46c287371c16335c70c87e90fbe03d46e48de9045a361439b8e0b19ae386495488a90bb655f470383f1045a361439b8e0b19ae38643f787ad2b5602346548cf325b508b639b8e0b0e961d0c1d6827b045a212413c8dcd14a60bf470887210e0a2da2529c36f075207740f283ad074e06dcbc14849845a09ec67287371c1603d43a5874303ba07941d682471b6609e41788dcd1a6606dc17981991c221c843828b0e845b1cdc07a87550e860eac1d3822d05460a9c114864f17dd08b639b8e0b04f63394ad5874b0e860e9c11682ad055209e46e6884911621eb442c8d3305fa55fc70848598052066404d48498e6e382c13d83ad075256646f785d904f237340ee81e5074e20442fe8e110df60bf40db9794845b21241168da090930ea41d58d1b05d20b9c6fc8e11093634ca116c84904f237341d683a92b3237bc39b8e0b0bb20f1407a82210e961d0c1d5885905fa384439086590e0a4bcc1168b7690b337341d683a92b3237bc39b8e0b04f63394ad585d9078a03d411081dd03ca0eac1d38d33036e00a407e81991b121e943d78783116608ac2fd82ab1625212613c8dcd04f6339439b8e0b03ba07941d3858d1c220bf41798d33036e36cc0cc83b115e91cde39b836f03ba07941d683a704fa0a246c28cd719ca21246d082e71a6606dc0cc8b0707620b6c6d9484999ca0dbc07a83a903ba07941d583ad06a22ecc1818db305e234cc0db819916091cde1438dcc8e6b1cd483692090932496239ad065094a123c900472b840208144f447138d063912006c59b0606093c2e1889d0fba03dc119800d058506e638988590266355472d875303e21d040ef81e70ca21914395828901e60a1c68381b91bbe03840cc8a028e57396c3898d550c8a1d4c3a0865110b21d240f881df03ce) (q (ReplayFast.packedGroup 6 0x170444e87dd045e09f48854d5d8b16355c1e9802b1f6635842e088a1115a4bac6ae4d618ada15bc64d8d5d84f6442a6abc833106a1e1c45694cf0b813526699906f05ee476a699c2fd05f2408a694c7f51a521acc35b8d3305d20b848ed4d33981600b408e86b304aa1adc2c5825f1a66452417f80fd1a924cd4143926a9a9320c441980f70f0e17042b7859b05864324180928a9a6700b412a858b05f2448c688909d0b36170444e88a50fba20e4117933521c609f48ec4d29823a1fd412a8c0b04be0fc4355804107960dbc1d88d291a6600846ab82ff051234442668d4900d21934aa995f49aaf1acc35b82e9023234d624c925a9a67010412f8c0b0fea1adc12a83b1023a0fc469982e91a22133469a8199278a3dbc5f3c30317cd34d6020825f18161fd412a8d2907e234cc1748d11099a0f2c01080f907620ba401686b70b161aac5f3832d024212643db87b5103a1e1c1bd85c10df6166c3428661217934ce01686b30d6e162cb828fb301c206645fe4d29981600b43fa86b304aa1adc2c5825f00820f2c035801b07a620c441d883325521ebc3c388590b8215b42cd8d291a2e01f46998d3505d2442c86487fb1aa70a349884d359a224214840835104c934a67d98d291eb934ce91c90b31a530ba468847f598160fc469487f505d20b9c6a592688feb0fc469486b507de1fd2694cc0b07e234a48a286b5229e0bf42528ffc9a53302c1f88d291a6634d435a8d4b895e41aa69acd351a8b49a417c91d69a6b34cc252902705f241e2699cd330d6a0bf417b91e49a670bdc8eb4d2987e2097c1b783b11a5234d469982471a22431435a90ce9a670fc4741811d1aaa1aac02083cb1a9201a46a29553024a05840b286b5141e0084b5f8d3324a135261f88067167a2e2c6a4864d05125a626a4c8d31a220c5a6a2c3f12486355402083cb00d2554c092816102ca283c01096bf1a7b03847d74d3981c211aa69ac2fd1a51194639e874d0ca12f9e1b78be69a530ec41b78c0b04be0fc402082ff1a22133469a84a51a523f4269ac3b106de34a48624c0b84be0fbc1f880411816481c8b886b524260ba417c9129236234441d890ab099a34a6123830317cd302e1f78c0b22da1ac48ba82e91a2234a2612c351184a0992694c3ef181645b4358917504be5e7c1f783f100820f2c17e82f9200a34a48a98d3504f609f47bb864d03322bf269ad1532116445c86b828f06a234d41b28d0b25fd34d65be932116b534a61f79153222e0fc402083cb293e34a413d836521ae0d44144864d16f934a602083cb293e5344424820b00d1302e12f83ef00821adc12a86b324160ba417c9127235a0ec468890a9060613345f3cb6d30160edc1da93690e761df40eb8b1506d22f9c1ba8c0a899b0f2c18b831903d24a3c3a685ab0cba13342c2841988324ab2688c3cb0b5e4a2c9888d0704d209ac9478cbc856f15b4a0b425f87de0fc415b825f1a2247dc35b91689a23097c15b83f11a221ac435b918d05fa1294b794d1184be0adc1f891890d6a494417e84a520b5097e3218645056e0fbc1f8825f2a62484417e84a520ed097e32282b707de0fc412f9171094a128c80982fd234134360708569805601c404b87a50f5e4aa441d82630ad20f4a12fc645056e0fbc1f886b50fea0fc41f782b71a1a1ad4322827d0512341c143825f21da42ac7c891b122520a3c07083b1252e602212fc2891a52097c6884d29a3ca0bf4252902684bf1294694828f04be34ce0708fbb05fa3d42694d11305fa3fa2688d0cf05fa12947e84d0d8d6a191415982a7048e09f414482870fea341c855825f213d341e988928b281a4b749f6425f894a341c17e914f1f76097c8894d079fd23ff47a8825f86a200acacf935904bd1fd617482e720f2129490942b787de0fc402083cb2b7a341c3fa8645056e091c13e90c526224a2ca0693ed15124b7408c866d195b4d7ca7547f5ab7a490c8fa97050b720bf417c9057238a1fd47cf8199005a0f4c41d87af2af209f487c47f5886212ac92042b787e2341cade8645056e0a247d742b787e20fbc90380e1005609f488382872b3e475c3d383b10fea0adc656828d26224312683d1850c8a465256bc45f15ad0b8e19d821505c6554a680c4e30262589c2634cffaa3658740344cfb81860a7a679c13d19d71a6c2694ce5a7da0fda66ec1fd0a2e155a663c5d1232933063ba85cf27fd15661038558997f04ec300400d8cb20032659c6a72c8532be06e8f12981b09ac7664ae785e60ba496e4ad182aa568a544cad127d91fb617b828a8f1f008c3c747a384864dcc02192ae8f17478425791ae8f134ed419e93e70d0a0bfa3a5c4db0d811cde16393e68e4704bc3d1830a875317fc427934c834b05ec1ba81a486971de41a542c18582286c15a8b8e85830ac41598a50837b02c40de422b85823a3c1158da91ac239ac24d82e71a910b063c5822b858208b407a81eb0e9607bc3a181dd03ca0eac3a883a70e6e376c11582fd05e23a3c3e586d506061c8c2158e890e421c141d4472381ea07740f281eb03de08ac17887cb06061d443a182fd0daa3a3c39b8ddb0e960eac1d38e7d0e461c1c1d4cc0d17e60cc45bb422b8e6e376c07a82210e960ea43a181dd03ca0eac1d68d4901fa1fb473e81bb033a2a246c7959904fa09ec71a8e890e4a33fc1e280730e12) (ReplayFast.packedGroup 6 0x166c2e0889d114a4aa43ee88390a9e1f8435884a510ae3f8417e90fe90af0fbc39c95f880fb37ac03c863f0612162c6ef85c7113a229495487dd107201f485a854f0fc343e439c94251f3d01f66f580790c7e377c184858b0b8e22743ee92a90796010401083ef094a215c3f0807d10b6153c17e8fe090b70bf47e447e18c7e162c2e388a510721f84a128f588fc318fc2c585c7114a20e444e87dd086e02241e9802b0fc24aaa42bc3091bd601e431f8ddf0b16171c251889d0fba4aa485d859b0a9e43fc39c8fa7005650ea3f0c28f1ecd01e61e58041004237ac184858b1bbe0fc403c90b9248a166c42b8ccb0b86227445292a910721f8442d4ccb8d6e1ac494182f324a5215e6f580792172166c184858b1bbe1704452883910ae216e2c594251f49215e6f58ddf00f242e42cd83090b16170444e92a90796010401087e19a2e01f4916861d21f901e61e58041004237ac184858b1bbe0fc432288570fc2431c66285c7114a20e4a128f6100f601e442d4cc58d6e1ac46e1485b81ea1294245849d1fa642fc6ff90ca90af37ac32283cb00820084184858b1bbe166c2e088a51072509442b807d296e0f4c14796e5005a3fac25182fd2229215e7d884a509463d4c17e8fbc86130fbc02083cb0612216c877873910ad216e1f78309215a0a3c6f591f90c8a0fc43268ddf00820f2c0108de916c9215eafc80208e7301041e58cca86131ce46f58ddf0c7e161c701859b0b82228445683ef00820f2c184802123ea022497791ee8e73377c6f5863f1c06161c2cd85c1113a4aa43ee854f07de0c24875454f851e176c6bf800b04c50c266f58ddf0c7e161c701859b0b822284456889d25520fbc02083d50796008403583091a2e01f4951854f25de33146f7454fa3da187487443098c7e161c2cd85c1114222b444e92a906123e3457690e901124bb48f6430980d657e431f85870b36170445088ad25de229c3fc88a510c61eb444e87dd282e000c2eb85d50bb63d946c180e10bfa11a404b846b05720af404c844b0002153c1bb885b10ae08cc4168739061220ba701c58707de01041e590a5215200846f885c7114222b497790a3011241fc6fdc5db282d37c635b86b121160bcc8574def80820f2c68b802100fa439a6f5cddf07de0fc46f58def1bf602a46f84dffa5a65a026fdc041079600826f8cdf12b7a37e421b80892c2a37ec32180e1242215a48884dfba3ee129425195b505fa49426fccfb90c863e8a6f8c64d086e02246f8806719be579c5b290c5051e441a6f8cb651c8e37c40708a169be33d7c1478f6a9bdf0fbc02083cb2aae00826f5c3cb27d60a6402083cb04d200826f4d3eb04d20a6269ecd3d2485377e1f783f11a95376e45685fc9b87425417990d09b3703840cc8098856f0adc2df4d4b9b36370c6a584a3214e431417882552121370e6cd8dc32156429c178979e9b87091c1259171240e0bc425390389b37366c6e18247049645c417992129b8742ac85782f32f3d366e6a58d9b094a4314864825505e642426cdcdc304aa366c84b82f11fa9366e17e82f31f81352e123824b1b36352c6ed82f3232a12948094d4b8946352a6edd079094a49a26cdc2f105fa366a6e1cfd105fa433a6ddcbe10546313a6dac3451b6936a61e5829b281a0a645fc874d2de236449f54cbd851e15a2606cb3d00d1302e0bb951b2a8a0d3439e831e88eb00ac23a4bf98afe303212fc8cd1b8636ea117c3f10082097c605822f17f2019c65e8db328c236a26e6c1db053d36a66da8dc31b7637341578da90e7e13949fa8a709b530f2ca758125026e4ea40b88a7103b6137c14f8da914c537366da83cb1b9a53ac0928137275205c462481db09be0a7c6d48c409b9b1cfc27293f51891370e15282a3149936ee51582af178936ce12f8c0b045e2fe465e8067008235b46d997c71b6b0e34aa94db39b661cfc27293f5174d36ce1e594eb024a04dc9d48171174e076c26f829f173e36a694582c925b932f61f89195197a51846d44cbd8796092c84885af1a2232fc9459311197a4ed4164826b27d64d7c9574da987e246542c5918500ce01041e58a1701c23dec0548021051204948cb900f1aae369e01683d29b1f0e3c9b44bfdabbe29c25fcc04100d202bc6c78d6d17f208bc605825f01a60fc43558da704f2574c8ca8f7b22ba465c2c5802b17fa4cd40cc8d57201e092c1738d112121369e069828b05c20e3468894df1b4225d42758acb2eda0a8c5554d8f81a635b45fc822f1816097c35580af0c12363c13e95d31b433dec86d85691b3b4b7c8484d9187960f940a08d909b37465425191a09b23134c23d85849b1f01040349699197b0f2c2d78cbd251535b61f8946097f3152c1178c0b04be0fbc1f880411ada46148ca858b1b1e3dec01580e117f1363e6c791931b2a12ac94296c5201d363e8ca858b230a152cad8846b10be20cc1e9802d201e0bf4b408d85a332125c8c74d6d981608bc6b64d6f8496423a6b6c6ab0916129424e84a31ada3a2c342866105fa40326b6d0172322467429996c49ac319841ec4d5d871a321a694ca0f064e282a5f3d243290a42d23fac177174d08be3fa86b70d6634a46a483b104aa097c020822f05fa0ba468884cd1ff22f9c7e6422f8fea1adc3598d291a920954605858b04be41bc17391491aba49ac68890c90b36))) (q (ReplayFast.packedGroup 6 0x1adca9886b50c86494239ac7352f75048e105812302e11cd639a82b30562293a39aca77055e313a265c00d07e2193402083cb045e01ec03484cb24ee5eec6ef85af2516344465f95e1059232b2265c07b07e219340208069001a0f2c36b867f05fa0ba46888ddf00f25f1c09b935f053e05060ed817080f701046da8068801b010403d80690282003219bd4c7066e4064251902a866f129425391b4801b0cdc13d80411b52003219bc04100f601a400683ef058609ac1348141086e53fc1e580410042058c0b483ef083a10ec28184fd05b6046a188c29f25621d349a896f082830cf4945407b801a05042d78311099601ec161c2ed051501ee0a09751001a16bc18884cb07de01041e5826b04d253ac03d93ed066e2a2203dc00d00820504ba883cb29d603e498f85af0622132c714826b018603cc10d928b067601ec180932f00ce034c1d682f307e219341f7843d07be1cd4087833f0b0a1954bf987810df60b0c15895e32b790b0eafd82c308d21ce682b9247095e47d2161c85d10be03dc45582c30bfa451a39ac2f10235132e02085af265e030c1d683cb01d65afc0f98021022e2a2413d940c80f701040a085af265e4c7c9458067001a0fc419f87392b7a01ec9f6847908ae50ac10d84270abd01ee1798141263e4a2c00680410b5e4cbc39c83f12b7a0bc4ada873505da216c19f83110186019c1d683cb25a2132c450952303e603cc03d8020914303ac10d8df903322bec57f84eb14f91ce619f82ed01860eb4179832107e219341ea804d17162eb405182011a022e7c96884cb15fa5acc5d796750e4e50a4288873903ae086c7218ba72e9e13ac9854739aa461ce407944cb87960834265485ba4f25bba39ac6450c7e129c9294141801a030c0208079053e4ac43a6862d02273644b78400d85e60fc4326804107aa0f2c02693111bbe01e400d82db05da1cd4033800d2eda05043c98857069a4a3caa4831f02260faa42bc321067e546cbb58975025e080c27086952bb205723c9cb9f16c20aac5c241418c9a5db419081411966302c1a689750d3633e4273864d2b7a07045c58baf2c4a5e82006c32107e219341d3817704320d1c19d951f07761cf43a0800d2b7a2e9c5d78bad01462dcc10195d0801b019c0068479ac665e32006c3ef0796050426984792a465ebc074800c8e6b01a41a297c68b8336d4be345b596ce0ab450c43c789ca13645d0433788f2515a089c7450e9a031495680af081a38a4b65400d8a6e10ea000c07907e219346ef83ef00020034087811305e20bf436b83090d6e2eb2184d16b091a45d2089c10d021e42a490491fd224e166c1e3865b0b82227445085b5115a43ac13c91ad25d20bf4905400d8c9a0cdc08990a923ea40d42cd85c1114a22843d688ad061246b4176916d05f2482c47786b30232003489343099b3617f49778f8f0e1247bc21392048227044c8188fc50b36170444e88a525521f74431854f06123f7413d8f44889740f424f90368227129c0898df1215e171c17988a721161e4c39a82f92131044e250848f094e166c2e0889d114a229c45092a90fba1eb44318793115a153c22588570226216c18491a905f247ea184c0e10611044e089920305f246aa089c11902260c5c65591750dae44b435b8303181132ae17c827b21c1216e7c982f91f05215eabe85d90e6a45a48b79167084e366c7bb47358d6e054c655444b894e0bcc17691b505e643c48fd827b1b363e4a19bd0ad24121cd481d859b0232129c2e0912b242a229c3c982f923660cdc1799172866f1adc181815307620cda184c46b09ce028c50b40018612112c0008233846641b4251907a84671294257926a800301e41f7830908961cd408c8ddf05e608bc2e3889d114a1f7441c83d3000200b47e98fff202a166c1818232889701e408782fd24bd0c266ef830900f20fbc22585c1113a229445092a90fba20e445683d3005a215c2a7885b021e331417e8c1f983e3ea424b8fb2998b043c662827b05fa440c245910a998b128c24b827b2201216e1e9802d10b619c42518ccb2c1d216e42d8cc50916345a42dc85b093a345e7a68ccb84f63f92662cfe304f63d2a42dc01b0bf6174c2ec885b1eaa3d3c79e8f470cc213f4a5a93a490b709ec7f384271fbd215e662885710b63f247e6849d1f9e4bbc2138fc690b7043c17e90c909164302225cddf0ada112c6f085c688970fbc03c859b198a112c1e9802d10b63f3417e90c8998b128c24b90a7021e42f242bcf5d1e76122c0878f5a8897377c6ab430980560f4c41987870b82171c2cd8d57198a431a051c067153901f61178bac80f30c2403c8deb0c7e0f2c020802107e219346ef83ef07aa555c03e8069014610dc21d80f319be1004044840f0a2208645d38299172e2e2c5b296d5089501f61f783cb008200846f580790c7e0fc43268ddf00fa555c184806710ae285c14c80e116ca02a47b4430980f237ac31f83cb008200841f8864d1bbe0fbc1848bad2aae1f840338ce310ae0a64be347e180d2546caf343099bd61ac435b8079061218fc1e580410042162c1f8864d1bbe1f8442d94b7051e12942748857153a3fb40b490de90b7377c3f086b10d6e425c17884a51fa91f861798db280fb37ac03e87e1216a1adc358908f05e642ea3f0c07d1bd601e431f83cb00820084184858b1bbe) (q (ReplayFast.packedGroup 6 0x44c0a4806881570a0c03d80c71bbe00041f8804d07aa5f1c033976d01561784265863510ae1e4a055c0c71bbe0a0cbe380410796056410680ab26d638a405f96f700410566141807b018e377cbe3951b12ea17043af80672eda080c00085f507e201341ea83cb2f42148c20c8b8b16ba186c0ac8857170a0f7c5c1845d2d8d0566be3951b12ea5e842e0852304061b5c9aa867109ce047cb17870d11125e543e096eb02b2302c097976a8833031c6ef97c700ce5db403d8041009a0f2c37f8321064a5dac34e831d0f6216ac6ff928f08320faa37fd7c72a3625d43af815e8b832da45d782ab171d0a0e03d822f8ef20e34bd6409f942a0ab45b1407d87960f94ad68cea80f7031c6ef8041009a0f541e5807b050617040338e292d3235b454e8bad0fea01f41d3821901e635ec060809f1a222e7c1f58d01064216aa04fc0c71bbe35b403d85c100fa0e9c14196991c5208646bd8b97267e2d943108177174e019c54e87f5175a013437f822e80fb38140638ddf0b82019c03d8d6d153a1fd45d68041009a0f541e58b8b066634045cf854700fa0d341d58cf90182027c6f4407d9ada01ec0638ddf00f92f9e275812f065a54a22e0c28300f6031c6ef80010bea01041e580691ada2eb42e08ba702ee5fec10b8b8b2f8e144495e87670e7e1dc414f950305362ebc0f1825d04ce0a045be83732d6a528457e45c1818e377c03d8d6d05060fbc1f885c1142e2eb42728d3d1f3e47d42c5802b27022f9a2e0c0c71bbe01ec6b68a17008201a422f8b9729fe17026c1d62513e11f0eb5f965c85070a24000407b818e00046c1807b0f86537c141933e8f87360c03d821900ce05dc1d780c71bbe010402683d50796382459e933d06421f0c5d48bab1536382ca3180ab1bce3982705ca9b17520c8402683d5079603cc0608de72f5e39826f3c1f71a022e7468896ab16e11f0e6c1807b0432382499e8067074e031c6ef83d507961f0c5d88b67153e186c10180af1c525a640798d7b01662e6422e96fd0a22148c6f38afe8f87360c03d82191c124cf403383a7018e377c3e18aa1015e2a341ea83cb1c525a640798d7b152a1174a338853110a39d4bd78a7c8f87360c03d82191c122cf419080c71bbe013427587c3015e38a4b4c80f3016608641d38d7b04064cf459e83d50796030419d8b5916ee2dbcb7b861b08ba5bf42918af09c130e346c14e07951a0ab44ec407b80f6360a701c1d903d252441dd4d83818e380c000804104fa36a2089c0011b06044a701c637018e377c000804d07aa0f2cbe3973500ce5db4703822f0642380c680879307ca32cc16583149c0f18dc0638ddf2f8e019cb9a834d045d38163088000822753fc02083cb29be030c134829f00421d340894e03840607dc4ba97b52f4116ae1e585ab063a5bd4a344dff86320c74b6b9698985b0f940a3c6a7028d194633e82b30562278218ac6090b09031e063928b00820f2c616833d0ca20c54a9c4c2d985a4e7a6fcca79055e31426f4cbaf17165acc57e4651818e4a2c61683f100820f2c19e82e327ce08bca9c86510e69031e02085af25164c4461680010796031c03493b51bd10b8e19e82e3042a1cf49864df1855e31226f4d35f0b0a179c9574db3873206fa6b0c2af15f91f863f08a9c985b01042d7932f1d4600041f783f10796034c03393112516030c04f80af267e38a4079821b1b660084a7582690e9a1cfc314863301162a246b086d1185a18446f495d30c521d1c14682872eea30448718f870ad246b26f7cba7153a35ac57e4de9951216bc6b08a8926220a346ca8de91bde37c492084a7249937c6322910d1f6a15a49064def951236546f7864509424f026f7c4ab23ea129c8fd4deb894e3e7a6f4cde91e9240c42b48fe09bd319147a88fe90ad240e26f0c73b0cdd36ce00093111b66370e13e94289b674c440008d830e9a18cc6c893ec813f527c10681f301e6027c9474d9d8eda1b626cac4fd0a6d360e2f085e7285135fe3af85232d6930b6010960102553046b6e8c11163e0ddc6164c1186e230426abc1b31b29345e5cb845f174d1bfe29d8a9d16e604bc1d1832109d61d94347815d2c12547c3df87c1175e225444486ff2f393446659811925a133e654e8321175a34041648cb3173d1fd610082030fea2e2a665c55f0aba33160ed873f255d32b6975884f0ff52ece3bb93d29143139c63d47e193d60abc565467d93b22a4c15a8a9c899b56641c0953689971d3439f86d88833032420c40a38cfa161203cc0790c8a56e203cd1f70c864842006c12502e100061f8864d0796003426588a1000205dc59e953f0e7a1de4a9a93111bbe01e40518bad174e2d9400d84eb28d22dcc19682791b39000645084cb00ce00341f8864d0002028c6ef822f15d2344417486d68003228400683f10c9a01041e5822f00022eb46ef93112516344416482cb195900061f8864d001a132c45084cd00ce0fbc02086d705d234446ef87e1232e4654ba38000899b019c1f88041045e2ecc36b82e91a2213346ef95e897672ecc5d648a1801a132c4508ac1871a2cf2450c3f1001a331445086d7250656f426580671582054cada82f705ce216c1d88b8d1a22377a662c3f1001a4a0cade84cb00ce0bf4ada82f905d2054c42d8b3d1a220ec46ef8a92995709ec6ce4c0b8d3a51a2450d5bd2506) (ReplayFast.packedGroup 6 0xf3c66089a50426247499d8885102623841ae899b1a0a2622470c1fd2676221c46085230ebe0f241e689af011a383a40bc629199d154e30885528dbb1a1cb4a4553871e0f24b9d44f3a89e0e3e6888c930aa6205c18086dd08b600642be838f02ee5254499893708be090c49692c109e6076c47a891289e705241e483cb2c724e54680893a871f1b74470838f12720acc496438f8dba14441c797e1025e07fc0a483a30602116c00c857d07960f341e7934126d24fc472283210e7a1cec39f82431a5a380c14f84d70166390429d8e370aae221442987a109e62564b1c89ce89e70acc4a6894f12a2257ca1f84f31845238636e8e351032249c1598914902f154c6888c930dba205c22d83cb079e238468f833b0cfa240c49c8959137a5f841c793bd00aa04c44e793470eb2138c19a89c71c6e51c2481c2b31b1e24b2470c92f041e0e3c4a182b32926261240bcd110aa6205c497891910330e3c1a29368902f344419d855319261b7440b8913125a08549508e2a902f31d468843138626090a2a9cd1119261b7428885531032205ca3e845b07960f3c0bb88e1136a26544c389cb016e0e840bd8d1f0cfa117c4e089d10ed24e2a470c45b11c225fc33e894d056626c2470c8e102ee0e3448189830cfa38ea481c3750dc607e422f80ab1cea4c742fa888704ba1f24145808d03492386a3e897b0cfa264a40bc81928fa1b740fc851108b600642be83cd079e0c041d1812f071a05dc4818817131626442a080b708be39d444287a102f205f44c7850f0e761d1c1dd82431b99205e09783a303f2144422d817b06ea205c4d6875f11c24adc06b963491c313ac27089b31c1a26a240bc37502f604bc1d1830103f200642be8541016e32a43d081d511c21f1c40b81a506ba023412e828b0bea090cab493210eba1d7c4e34903871a07e44da89951396150405b817b08be32a444893392b2e274465189d490331b7422d8819016e36d448f481988b6240ca3e86dd03f2144440c8db51256246448d86e306ea05ec1c681770cfa0cec1db8925124e1cf4b8b93389033116c481947d103205ec6da891a92070f2c1e7853f0a82247c6f389a89033116c40c88911b6a247c495817718fe249240cc3a3060251f40fc8583003216042be83cb079e20643e8812d026a090c4818db5123624841ae84d704ba241e3a6829a920724ac6f489c091f70f2c1e784d091f3085447ac345254123ce1e483cd086d154e6888e3d1a221dcc1ca83bb03b231dc1908d7728fa324c29886dd03f2144422d85830b0215f41e583cf11f6023429688f90a7638dc47985531246249c48d8cc90dca1da430c9339074223d22a9c11f09ce154a47cc1f9135a26444928541016e0e840bd88f90fa71f4ca5848fb87920f34308843691f30f2c1e7812f0262260c68f89b891eb248444284d70d0e2252479c3cb079e262c4d689ab123e332408f84e71352595c68f897e8dbb1b740bb89088dbb1b7471e890c8dbb23cc47a81fd08b6240c28886190ed211742ab888d120e243c3bc845b120615041e583cf28fa23ec1d086dd11321a1c1c68341077623e40ec869509ae2412483c7690a2223cc47a81fd08b6240c22e8557111a18642a083cb079e51f447d83a10dba2264347868d11f2347c48246dd879a0f3c36e86e30dca24444838773072a5a5c2874e4783ae0ee2479c45b1206150428883cd079e31d447c83a32fc2243c3b2868f292a243430c845d11e6221444a86dd1a5a241c3708535122123ce3b295970aa223cc26f8de9120931d61078c749c8b39144e48769139d39163b18765138d39064a989c9138e24944dc85bd2fed31d61c78c749927324c1e483cd051210ca71ec77d264d264e4a282b3132538ee4a982b3138d38de22f8463136138d66da89129c570acc49c4e218e760eea6bfc3751afd387e1e683cf1b31386e30f8e749c27149428f893680bb1e0c3ca805c9c23099c1454e0faabe5442706c69b2ce537fe1e583cf0d1e1a346efc97d1a3e2662688cddf07920f346ff8ddf0c1e3442705c52f133619dcbf34e098eea5f92688c51108b6265c4808ddf2956267422f8207016e0f241e583cd25fa10dc3268dc50eb21cf404685b3134a039c4a58d1104a65424a9589989c0b0f241e68dff8c1e10ca6efcddf129537a61e583cf1bcf04f42684ddf93460acc4804da986ea55a26b6d7b51261339e1e683cf0dd6339a22dc63308b534f64c486e11a0a266a22dc3cb079a033c22d4d119202247402a894a9a03173c1fc4cf982d21b5a675c62708a5336e0c395008e53033c39441bb841604a40dd4c9387920f3421a434186820eda615c3410d3a0c6c0ec930e8b9315ec2e493e098171a7418c93ef2d35215e37092d50eb619dc43c9686901b060409381ba8feb19a423f47938cee13a4b4f470d8b9e3a6a1a1c34329711bfe101933b101a0c2a33ec38d0676321a31ad28b29fd17061b9971c8b570cfcb2244198c864c72188c2b517110a0e6158c8d19264c745a9420dafd611a20acd7f30909027e04f8ba68227417c24c923e818f0dccab440ab8a4607f4a22407b810e1072000c0010c1e000430880c7015601046d480c700f6377c05581130506056433e804107e20f2c134928d00420c44092820c86230eb40208311053e045c3a984cb02d607ca106c1db19b5056602080c70156)))) (q (q (ReplayFast.packedGroup 6 0x23ca0d9c3c907960f341e78815051209ec0d99231243a47f492c923d102e44020d9c24507920f340d991ef092e48e20d9c815048a09ec14483c9079606cc9059227248e49ac88588178b1e10fc32192eb253256520d9c815050a007c1e483cf0926125c9ef9205235a0bc40d9812b0fa245b2388d2090e0a46b232dc5910b1a4822122c81504f61c441e683cf0ce20bf41748245246a495c6a2910720d6451407f8351269a196c60b424585d20bcc17e828504f60a241e4857d079e205c5888c87003a21a4a54876f0c9e1d345fa969b048a0a8c191896690d30bcc40b8b11190e007410982e907960f344348965129a2ccc1b98377128a24b40c2836490d30bcc40b8b11190e007410982e911c21cf439d836711c60a8c43448e3a642503c9d181e9063521a61e583cd10d12386643801d04260f2c1e692fd0c9e1d1c1b382a310d325c44bc896906e62cca40bc2fd0d230bcc1e483cf17ea205c3e984990d22473a3e9c3c90fa5205e17986911a6520563888faf102a0bcc17c8f7b1f0e1a447bd83cd1f320f2c7ca8b11190e3e7c109843f196920561e48f8f079e307a388c5b30e211f461b787d08fa71a448d647d18762554c00e471187920f2c1fa470d887e47d2385c75f2c691a461b783b1003a184e3bc83b68aaf0b1c18c83170e8a21a22a9c58f111d113e8bf83b1237d10d61e483cd079e47bc24b92308717163c2fd92e1111d0bd63a2873b0da909161908d5d2eb5070e2ce971882f30f241e793df241604d669a906e816b1d14390401d848a267429d8135016a269c05d896f074a0f241e6844f132e02f40bc81c3003a24c40fe861105ea10dc4cc808d1bd210d43e9891c803b339c00e83c90a6a02b461e42f583860e2c44282f4838702d44d3801d026a113c673899b048a26741e485110a2e070c61e42f5848a26742a9891d09c204c40bc80b5134e339c4cd82f50aa90e2e09a844f02f202ec4b78997017a09144ce853b074a154c3d08131123905e605a89a719ce266c09a817902fa05fc49889890a6a0e2caaa4553826a13ce0338c28889f0f2c1e696ec886b0f2c1e78d1f1bd2184a122c135016a51b44d34135920202ec4b782a5129502d605a8931016204d42fa88f2838702b44984135826a267405a89310e1a336c4cd8515086a13cc3af853b0aa602ec4b783a5048a226444a888d1046235c2ab85510e16070c24684f8848b04d44ce80b512621c3466d899b0a2a10d412289a30ebe154c3438dff0d2226942a88885110e21e4460870b0ce2113a386c4f3048a268c09a899d0ebe14ec05a89310aa602ec4b783a50a2214bc4cd87111c161c2c4d286710fa2221443c8895089f113c3868998889f1dd405d8695089e25f44c4833f058e302a3e8c5110aa604d44ce875f0e221c2c21a83c9079e1544251848d23e51c46288843509e604d44ce875f0a76154c05d896f074a237c46b888d112a1544343869189b259cc4cc4435848a268c09a899d016a24c41e483cd0426265c22f8901015a183c21b438f8b9e0fd2122c6370176250209acd6d016b154c05d896f074a0f241e68245134a37fc3ad84f3071e267440b837511c2225446b80b503f224040579731086a17d42888710816b205c12289a50eb6154c27980bb12de0e946ff838f133a238444d8815253e0afc471817b016a0f341e787d1025a1a444cc813512fa23c44cd85270a0e1d149f4831e91e302ec4b783a5048a26946ff875b0aa613cc1c7899d11c2238c40b817b016a1f444788691069e065437d851d2d1123c61c7899d0d22266440b8375048a269469d899b10af147442b48e18a7a15044cd8d3b132d205e40b81f7123a23846f4899891c309144d2875b09e602ec4b783a51bfe0f3c1e689891a0a5a144cd48178aa60f3c1e689891a0a266c0be8245134a1d6c6ff80bb12de0e94279853d11c602d43e886912d0a2662348c12d11f5184e4be812f1239154e1e683cf0dc634f21c7c4f3048a26943ad8dff017625bc1d283cd079e14ec0fe8523071e1554442888d113255b469e44f3817625bc1e583cd0c2618842298996871f137c27589991bd2247205ac0bb12de0f2c1e680b5017a2404b768996848b0e3c4ce852303fa1d7c05d8019079215f41e683cf09e634144c4817b06ea1b8c706899909b21554a838885110e204c3e4929f286a32dc15f891d023a126c25793e7069245ac122897d06063f2a279c38f133a266c1df8e0d13310efe29181fd0ebe136496a94af0aa90e3e1c789a3077e546c48043bf817649ea1c7c0bb12de0e941e483cb079a0f3c109961d132e24742a080bd03ee381428885270c1e266c21b817d011a047c0d087c710f21e8496a812f1bbd084e1e583cd19d502ee2a9838f09e654d44d388e113121b8c498817b102e084c4d1875d08b6265c30c854111e20a341df8cc3015e26740fe852308ba60049e7931d01562214443825d0bea204cab687c911820a2c94f8687034a1a4417680fd005225f405d94e691c30e3c27985532a6a205c4d38213134624c422d8997079e0f34682899b04ce0e0466180af133a0a2c0fe845d0bea501240bc38f09e6154ca9a89a71262030c1b783751312517413382990e8e0d9c16393a28427154c1c784f32a6a269c498821306ea50444c4421389e60e3c2a995351262205c4ce81fd284609744d380c3079a) (q (ReplayFast.packedGroup 6 0xdc2ce824909e11a6634c85b0826b4f7c477978702691f4628d85250a423222388cf85238e066c80f470d83fa07ec0fc8a4a8d23097cbe346518ca21f8232dd45b03c6239a32bc7752b110f3e34a83ce8b831de464e45838ebe15522c0c04d2d9915f61be95528ad702c4708456188de13140e4940889771a3c25d45518eca1542279c68f064e1af2270cd710c9d031e063940327c912ee196968e88b71b8c10485c0803f150400f444f8d1a5a0c47244358ece0cccaff43cf88de58fa1e6c46f24790f2e3b794be8793080caba438fa7f25e72181c3312c4909163bd864e83870dd49eb40bb86ca0d9c0eb873b0771007e3108cee803b02c46d940198032007c00e8de91c1a1ff200fc3cb079e007426881d9017659cc39e856311f5007605d801f071e600c12281c3003a272c7098303138e116c1e6875d03ae10d4a8089c286070c0c1c7401d848a02ec00f838f3006070c49b801d07920f3c70f89c308de146c8ff84a30d0649721e6c0bb003e0e3cc01824508b6070c49b801d079a0f3c70988f30eba0d2421a89c32a02141c0f082f5038e15ac24591d0886b091405d801f071e600c47881c3126e00741e583cf08de5a1425d921e871f007c05d97fb048a1c3400e424589b200760e18935003e02ec2c183cd079e09144dc821d042e158c00e97bf0eb21cec3b881fb137e141c4e08685136e0ddc29286772ec25952122c1c3126a02ec1e483cf0a4209141c791ff09460bf492e438f838624d4290824501760f24245848d05fa483a122c0bb07920f3c21a41c3803e02ec1e483cf19b6070caa38245136e26e4289838f086b49d481b848f23fd0e3e094801e848b04a405d954719b60f241e784d924ea270c2379033094247fa0e1c01f038604a426c80bb0b060f241e784db2f0e27242b0868483872054bda89b8803f02ec2c185810afa1f440e189211372007caa388e0803f1f440e189350b0215f42c189210176007c1e483cf0256047c93a9037091240ca0e1c0bb03865f2c34841c389c210d432b40bb8cb602ec0e18245138e195c0a486ab09e6238c48442458e22136412241c3889e02bc0e140bb8cb61c4412280bb06060e3c270c92509c627221c7c4df09c224a205dc3c907960e3c2798711048a236447a80bb0fa6240426f82a512ed240632d87110e1a091247ac2af0fa5236632d8711048a242426f890e8fa7196c388824512a6137c4af4435acc610d232bc3c90796195a32dc65b2c3a1f4a32dc711048a070c046851111b2196c29381770a62271400e89d502fa07ec96a837728b1236638884db04891c4670683cb2ce61d3439e81c3079210c41fa864f16210916388801d048a26e446c8711071a0072122c7110489236640a834b0fa11c4646c88f50fa21c4247ac8f51382240429889b8920323643e848f591b223d43e889b891eb24d41bb87610b0215f42c188d912420804288801f07920f3c095811f27be595429389b691c313a44df48d9929e30a403382af12090c2618484a309164642436c20b036e084e0f081708387070c10984d9102a37a43fec4e70ff9205627289be8427070c70682130fa3152c2c185810afa1a44273892084271f441a5801d0386084c17e88e10b9e1364706894f056226f2109c7d10696007470681c30a220f241e788152f0e1a0c174878913822604109837706e624d44c6820b10d9205626c81c28fa30f241e68287086d070e47a88d90fa21f4c0e18815137d070e2c185810afa0f2c1e784e90386248247ac8f5137223ee7068de9139213a449248f58d22136c4e488f505f20bf4754834b00ce00744a982af121123d626d89c90d220f241e7978711c20bdc2e7834b138e254c158801c91e70dbc1bb834b003923c61cf83a5017625ca22dc6190c3626b422d897291c70ad415680bb003a245c671897690d31da422e861910d123861e483cb19f20fea46cc7d109b61f4c46c443587920f2c21a48d989ba24a221ad565086921a644c888d19b920566f483cb079e13441e483f72d324e523fec4e512511f4ea8d844e8fa3598c1e4857d079658742e883f48427084c4d48c2900ce24144a7845f06465082388c53313711c3626d89c88d23136426e89248cb714cc49d465796220fd22b5c3c907960f3c8d584b92349084e1e583cd04265bb44824213856a084c4de444f87920f2c21ad39507ed0c0e1e483cb071d09160bb801c838759cc268873d2c0906ce0f3875682f31a7418c4107860631743fe87df038500661e480191852041c17982f922da09148d64107879e0f2400c91fd079a47bc614920b0cae05e48d681b304fa43ac083912705b645b4122c7d10fa64e5459e88d8836700641e483cd23de0f2c8f581b32412196c388870d1a1d00661e68245003246fc17c817985ee05e200cc245185200641e6836f086a48e4179917f089e1f443484435886a091612283cf0ad605e408e82f71a92125c8e7456b836615ac1229425102a0bc40bc4815836600ac41d87af00e6025c1228c29079e36140698868848b091417c8611102921a63e89394902b0bf42c188148d23303400e456b8b2215ac12283cf04fa0a1c348925b2216476c083914905ce05e2083c107102f0d44162929326991a4640b8245050e160c17e86911622183434248178b160f3c60e925705fa126483548158d221a12122c1b3011a) (ReplayFast.packedGroup 6 0x6f40dc93291bfa03b41f88ded097206d46e786cd1b6e1d243a78e3f2a5a37da420c1bd0372150c2a286832b151d263a081df037a06e40da86cd07721d242a381e710822b1c175868306d22b8c1b98abe9083150c2a384e7187e0cbc5ce47db88e633647004473837a06e499480ed07de10b4215841f07e635545ec95930fb608844e980070052210455c8e1d1d1a38e472a80390bb2161c039843f08e52106076804d2bba38cc7278e771b7a10fcae48840957303b40de81b907e64ca41f7842d0856107c6aa959313a6123c00349d38a8e15246818d1319e233dc67e89d319d9236e06f8ab88f9706f421381b882db0fdc2d185d081df33640778e151abe122c9b28e7a81df3364251848d1a6e4d946fe40ed81de03b40f681df187a1f2c0b685470a862b847498d4d11b6126c73747cb987a1f2c07681ed0e82077c3a782e705ee0c6c1dc817511a530f63a080ed0e9e03bc36a48db837a06e42a185452b1e0bfc1cc839b0a6d1f2e07780ed03e207b43a085430a8e077c0f3874f0daa05d4392cae10f9503be46d932905fa353473780ef09323802077c0ed05fa1c946a68cbb05f237740ef81ed02da06f40dc81f103ce10b46b28d0301de39540cc8c3c91b706f40dc80ed03da150c2a381df03ce15140ba8ae105fa0be4341950d0a6d195e1988c2e82df02c429b40ed81da0bc40de81b90e921d0417982ed02de1c8421688da82df06f421581b881db0bb40ef82f101da0b6c3a083bb02dd180e301864e82df07b42a381df0e9e15240b7834d19ca0c7a076c2f303e2077c1a3865701da324c3a981f104fa328e9578c9d8c1e1a42649c2f305da0d1c17886570e821d2439088db837a06e42a281df03ce06dc2a185368caf02bc3a786571851164612b88da88e316443829367199a11c2644c9e913ca137c4f64c7f8a86151c1e3d3c7078e2ea2634c6db048530f606f89d68bbb36dc0f6874f0636368ca0585dd18b90fae2d183ea8e4b07c40f681df03ce1c92614c75303e21a44611c27b255d307e2bc9448983b12e49814c178f0e388a4ddc28f1959145650389ff0a2a2802392c7cb1976053c6a641bd982e06f428887490e82307439289bb092a122417d8d4c9377305c99481bd13761d243a08511183a1c9417d8d469377305c99489ba983b18440de4c178e821d2428881bd0c221c7a0dec1bd0a8615143e88c170a2614645a84c178a8a150c3e88b4b0a3e2d1a02ec03300b903e62a3854501f203fc2408e7a9507019401041bd873214440ef81e70379237e27293b6818b0314a2384588c571d3439f862f0c56302c36a42ef9d3e2a0c1b98a8480ff0bbc03f48dd91be208c46e88730ac1240e1b9930a902b0cec40a96b906361cec4814c0d802a0214034816b2f1d302e33f858497f31dbc306898b0c9d2c4627284e71559295652a84e509ce2a7a52aca9b09d22ea24eac2a9055e2d8a4e8d3111bb1273e27484e718d1272e094817293931bacaf249c78ece2716271964e9387333494c9580938325a40b749bf8b9a16124dec1910dee0e04b4649b983221bdcaa7848306d126de10593a1036d26d606680209367081cb8e49b184de16121b6c36d03e60a549fe49af88c257ba46dc03701ca4ddc46d46c98b4a168c02580208b8f1bcc1b181928527188414945c58dc2145444a88850b05169e2d286c925965fa42b3c5ef0b0913d62e385670b8913362d397c283a35ccc0e884f48033006426641238032048a051c01901450c5600c83148b9300642e449ad8032540a4d5c0192e4926a600c8bf8934f006474846f380321bca276c01909d9181e00c86069093006442449a580325ef24d1c019293d267600c97d493370064bf1499980324be24cbc01928d1265600c97a893270064bfe499180325d124c7c0192e99263600c9720931700649d7498980325a9a4c3c0191a9d261600c8d9293070064a7540c1803203024c0c0192a7125fe00c947492fb00649af497b8032545a4bcc01928c5189600c862484e70064139497780323b324b9c019266125c600c931292df0064947496980324a324b3c0192521008600c80208b0b00642c249659c52022a4afc58f15711f6607e86590fb1243648684368a17142c61e41b383ca06ca063c761018d247e0fe891e8e1707f4385491b8eca246a4acc38926dd254e46697c086831de41a049518dd659624a7c77d25f91cae104872a929b150c52a494b831601824a2c6972f9d250e3b5974a870b0e149e54003800635024a0c0031be924ee0018cb09273000c72f49378006396249ac00319e924ce0018e629263000c717492f80063932496c0031ccd24ae0018e52925300649f54927874656a2492c3292c75248e1ba9452924307f49e740e7840e039a48fc75f2985247628e965492370cb4b2449198ec259823f8c2230fe1245e35092be922b129cbb0491383ee4cea488c7672cd5243ea0695fc921b10ec297841c92131dc4a4349058006374a481c1d907712406098875f066a1a34b0595290e0e5a4247dc73f294923d609e97cc91e71b8c10483a30a7605ec73a8523110a508440987a1060a0d6a478c51b11c923be0f482a091c702c475348e186ca075c710836691b318b415048158e8a1cf41be8e4706d11ff600c972e813b1d9404e41c1803207023f0ca191426137c50a47d380321dd42e793e089e3))) (q (ReplayFast.packedGroup 6 0x35ca6d8c0430485339600a8ce485b30c7416c831e9b57302cb1e4da3ab7a37ba6c9cd9313b1367619e945e9b270c945054d85864a2dda6b9c471048535b649288889ad312ac257910e9acb12ac2484c3f892212bc5f844c189821542077c0ef09ce137461f4d5f840e26cc3988db89ab3080c4f04d5581ba017a6a7c6f32d49179e2bf85e69a9b14bcadb4d4989fa56da6a3d5b70a5a10ea6a2c49926f1350e7bd86b11efd35066ca84369a7f2d5c28f8b4e9a7b12bc25692049a6f129425384a1241d34d635286a10b0934ce5028a4114e64c7453d4c899bae3222286c6f30c0e143213ac2750b0934c608d892891d323a4a474cd184ae3342696c97119d133c66788cef82aa33ba691c08101a1344e6898d2323ca1ad48eb4d238d661adc8ed4d21841606da68ec3b5076e076ca484d1981ca5b22689d16522c21ac48ae4d119bca5342385c17b0e1534165018a3f14e2247c53c4d0399f23e12680cce90e8a36721a0c33b0682321c9dc4cfd8ede26543904cf981c20374783499983c6076c4cc81b6862716b41894cf78ede263c3254cf59a36358c17f4cf19d82054c7854cef829e408a676ceed2e6e45724e6c9cd23c533a63418ce78eda1c82672c017134933762c7820d111d06c65c684df170906ae0d881ab0379336ec07846883e3266c0f84cd997b613ac5554cd18b163892667c16b02c606f265dc58b291932de10c80f2963700d42cd8b1a92f725ec1b544f9934606f2261c10d00411306444888510e621e426084c30e62072427c4cb5807658c238fc76d12e21c7a658c96925cd07be0ee81ef01e5141e379850699471cf43a6864e99271c24383925298ff28a41518a4a98bb0dec40f87aa98b31d443a186d48107021c041854884531a3c11446038c46180a61ec19f161d30ae1548b609853485c8e290b507860be414282f7050e09e417082210b3a491c7cf9057248a43e489c8071005216342ed80fd0cb24e9a571c2ef15c530362f6841c8a0b14140d943a98bb60ea25f4c6f30a190d8e1b1827697cf0a941578bc097b3181c209808a8a13104c2844b9d81e638a408d80c097370b6c17696ca957f1264010418d831a2ae60c48020900f008c96d413f827e046a114c2290656201a4e9c1db28d526ee1d5813b037925ce94d9702913f0494494484389da599240ac2c706fa20522f3d3a50bce10da0b7c52502dd2106afa83312bed201602380430379200e22e89e88fb74efc3d884828f971a6c36a44918f96124483384a920651246248849320791f2eba090748f87033c9c3475789d61d94b0d92c517cd1ba604281bc8acf1b8c1ba86e88a8b183ca0e436d874e30ac2ee85450acd001e003836c8ea7001ca6245a7800e169a266c00709991d3e0038c0c8e93001c3e14159800e0562091c0070245073e00381ce8e83001cba1472f800e5fc2333c0072d7d199600397f28c93001cbf445e3800e178a2eec0072ffd152600392d28a8f001c6ea4545800e199a2a1c0072a391266003952288e7001ca4b4471800e4e22203c00726e107ce003932c83e3001c4b941ed800e4b2a0f3c0072565077e0038756837b001c0f9416f8eb6597a099c1fb06e22e6c9ec40f985460a9452340ef959213645634097812e139cbb44097952e136454d4005801e001404b40ed8af61994a24831e800f06f4099816f01f200ac99a8835115a001c0768d2305c20ba469884711abd03b600380ef05ce36aa003c0ef080e03e4099802b02de4cd441880f7037a001c07681f103da077c0f38c5d0602502c23982f117d235ca239c1bd1a99101e0de8d4d26ca39ba077c0f907a203bc245849882df03e4239936502de3a342458e76877315b4203416f82661d4c239827d03e24abc178874103be05bc1dc808d01e63272239c16f037a04cc046875303e21d040ef8d5904fa03cc1dd8ca282df06f417b82871ab104ce0de80f9026651bc6684133826611cc3e581bd1a7e05bc07c828904f615146ac8d210a86163c32189ba826706f4099454581da06e43a981f11845150e0de84731a3912660de932905fa351a239c7cb01f20f443a9874103be0bc4144864f261a5cc461441bd81f2129425784991d264ca4737416f82de39520dcc03f288506d61988c3e82df03e41e880ef09164ca472740f9837a06e40da842b036a03b41f781bd037210b420f847301f238747468d031c7210fc693883d115217642a180ec81f303e424680f908e606d40de81b9083e03b41f7816f0ea61d042a385491c5a3aac72584b9087e0fcc6aa86490c7a316207cc473036a06f40dc841f085a03b41f7816f0a8a38b47558d191c9639ec1e1843f00e64d94ac78d271abe36c41f980f910a200a41128d55002600e444f4545836a03b41f988048a87505c397447382de39a472a854308e6393a2a1c16f091a39a2239d3651a86129c72a42eb88c62e520dace0101de05be07681ed0a86151c0ef8549265211cc6fe81b519d21f2c6f9816f05e60bac1f88ded0a8a12e40b88df7087e315c42084e518b515162398e0085d711cc1798db71aaa2f641278e010e821d3c36c8c7e82df11cc70085430a8e2b8423981b519d206f40dc85430a8a1a0c0b741b5811a4ca42398dfd01da07b42a185470e9e38043ed8d37000e0fc46f681b515c20bac0b485dd0636200ca058843183a35a20dac4731c02) (q (ReplayFast.packedGroup 6 0x328c1e58069002a00f401d959d2cca234c0d493911aae069c0d687248353193403082f7079601a49cf803b258200f41f9828b08764e440d781a90a8639da030c64d07e60fc42e597a3129a140cb3180651b6a34dc13d82851baa0b6c0b5816305e6018474f8021101a3a7c01097a306ce598c6518433066e04d422582331cd62c7458281171cb6127624e8dec9cb7163c1e5863704563aac3a485db25d6102c45492c716524aa407b8655184a450a030c0b100c1375669b82851946193428183f12a1201941f985cf015225a4010817103ae3a8417485f39cb61a12030c5370152109c303802100c217ca69bcca30c9a140cb3183f30b965e8c69b828b05c20e6417c843b1ad335043378dd50b0934de326894d0a060194b3183f32f4609e46b4816b10923a8a225cea51a6e112a6b4d6632f4635a4751c43b0a6e10dc30380189ad3082c9d88cb08a0719344a681b907e60fc42e78ca32f460f2c31b8069002a005cb32850305b60bcc176959d069a220c0bb94930c4618944c281d72d96195413d8ae1090213bc6b4842717ea3a8c19b858f1d56176c97588a9255203dc41e8c252b0244ca755cfe5095e442a6b4c3371d4a08cc2c78d690bb64bac45488b1255203dc41c8c2507a600b47fc4d699ad23f92752d205241612b481a4ea3a18e48dc91292450bbe44225fad0eb23de42a48f585df23e9140e1e5864d19460fc403480152cca00f44a681b907e6173c18e8503050a321c4698ea10d0a19845fa8e939d264014247916a9d43390417f45038c9a0f2c034801529660fcc281877b3022193c3118e008a0719344a681b9079601a401e8ca3063a0fc400a966529660fcc2e585cf2f462b8475082e905f21a142bf85032d953a86750828b071a234c807916d095e4662750c13504f20bfc68d826f2ce1253632683f30b96328cbd183cb129a18a4672898300d2006c09b8ea1281626a499092c10b0a09ec13c81e303b60b44a928e0302353a8619e89809d3f5b043338e9d8e86193a74dc77d27391d3e040874e9bdb128c6f64e99a8163a5e9608e95913e3812749c48b094a4032748d599086d3a3e8e691a9095e407a744d169201612bc8c645038a0610da73fc6631cb50f2ea30860f2d9a0fcc05783cb28361dec961824519be02fcb9885271b1925be4b7831a9c2b385474443cb815e0f2a2a2caa32df22f1a270c021018225921e5d4612d9a183cb4c83f31d1e1384bd18ca3063e0c6c2d28e3728920f2c73f944f05e616143378d410a89359624a8d6524053a3e05782db0c1e1384b4c80f11946193418e81b9007e508c13489809d1b09548e44e159c2a0cbc19a8c4a9d132e245d4833315353656786825723b92b6e3ad8ada98b30e6c67440a383e2028c62c44e19b2a18342704e63a122092477c4115822a06f26cac0af1b29329619782ef1cc503d607a824919493a16776824921113a0e16783669d031c148c64d959b2a5b3273fc26b284536566ca860f28c20fcc145940b27ba018cbd18e29003210da6c4cd8929324bb273ec247213539ee12380f49cef5c7c3274d958c1e51842e583f319465e8c2a2843707320be41708dd50b0a365433746d38eea1b4a739cb2f06562c4a738d16104ae3bb25dec00107e92c165de8b049cdb422412591609adf35bc8c44e6b9cda39aa737cb7916d60c9c5bf4bf397e62b3a731c32f1cc62b0a6c2cd8515412ef6151837706e22ef2582c2a3160a0dcc5874e6daf2a0ddc1b88b809cd72c04bc08af49cd30b341b24e67ab3231e49d24c3f92ce134a2f9c6250be51d2e346874a97e32fc461f93d50921056624c81589cc70dc45454e618b9e518272fc5cf0c9917263ba85c8923f0dd448f4e5b8cc2046a72cc6292eed395eb4c80f3063e02fc16480209cab1c14792450bad6e5b142854e5382523aa2727c12700411cb6098820327f6047c39692fa9b8f371c9754e4d895e126c8d54ddd8e8a3772725c125004132ce331862488e303d423849d193a232ca723c58904a139160f0808b12dd131e2638b849c83120c09a4bf3971e0ca45f94e3d97922c1c5e1968b154538ee54d8b89064a2dc271cc2c71b39300e290851f1601192632486849723300c1918c428e5f1cbcbfc8584938f2a545c18b99138e2e4271bc6292f0938d6164813e9c672bfc578832715e92d2e2898b4a9c5f0c7416d831e9c5b5fb4a124b1b92de25a41a6425184a22c6a715cdd915c138962bd86848a071074281843a810f021c303841c841b083499a4e23887e11a47529594880711a475284029c4343d48798cdb2101354627595c699b736f421f8cda8bbf177c03a843f1aa236f270fc9690042079c0b84e1d887e349c75284689c2b5df4564464b8eea1724aac864b0da6188c6054e1396ee2e3c1938bb095170bbc5454e0f8ede1c82270c76f09c1383669a831a9c1734d4a2f4e0583d20502329c1e90ca60a7a701cd410875380629394569bff10dc21d85272b6d17ce2f985849bfb385c6c8866a9bef1bd437889be97bb2aa4b7c8bdc9beb2dec3718baa9be71d8c3604def8eca1d6c6474ded9a6e41d26f4c74d0e7e1b526efc5a32ff11d463a881eb09a937762f984ec9baf1d142f98d349bab10dc21d84110a6d374e3b7864a881f103c9564dcf84a6091c76c4dcd900a08f26dbcd3503bd001e16380069ae70eb414d92af0086) (ReplayFast.packedGroup 6 0xcecab7828705e60bc416d827d02ee4cdc47087590e7a1cfc00485b307e60fc406296990382135457085b101e634cc55293c5298e29fc7b481992e252a9657d8af715fd29fe5528aee8b6347d487c8f9f197a42d2079c0f30b620a9c53f8aa5298d16c62d88ab31ed25b8c0cf94c695672f6c0af8aaa81e710945fa80f315660a9c5528a7f96122c345878b03097629fa552caa517be0dd45dc4aa588ba07f45528bcb15622f42559ce210b624f141478be1176a2f6c3ab8aaa8b632d3466a8b53161608a458a40f3a04612bc8ed4009831e0a1c54093370e7e1cf4030951f04fa0b6c470817705e20bcca9a833b2ade08641d385f5009a38a4b4c81c101e62e746bd80c1000216c41fa842109aa2b8418a842b08fa10cc0049247095a415a004c0091a661f4469f8af715f50026bc88f3d0e0e002432282a7187a3eba540c18f0bea0184026938f1d460ef463b838d1b1e0edc1da873d0e761cfc0fa81d703b2076c0008cf50ba216946ef857b08b2347418e8ab30b6a01a413e802f06d60b5c5408d3305d6381c8c28c2921f244e4196835116d52a065408cad230933d6000818f1d460e341da81db03b2075c1db873f0e761cf46c78c77077a4d840309391273e09f44cb836b19ea135c5708ab508b20fd4210842b08660bac82b849524792ad6bcb9778956716d451184788b6b33642da4a8186560cd45408ab3156a2abc55d84df123d3066231846118313a8e0c7832106764e7c143806905e60bc413e93f700c23a8a7a5c2ad16b13cee5018d0506ea28fa751c03d008218440bb938f26c201347528f4b0b6a3cec2158421003a32d47514f4b95c24e3c79d83f3085606bebc881af1e7a1c1c5f1cbe3054e0acc5174f3da4d2092c8644f3b87ea17442bd8ecda6f204d2752ce17275a0c52656ccad1d4a2ce47668be30a463cea5f1ca79054a2f8a766cecd1e772f6c1528a709d9b5b9c2aa88890f8220244658ecd0d822adc56f824b2a813b662de8901950e2d545a0890116992ce659c8a0308be2d32766d5d52a5134ce57e8baf174e247c5be42839a660acc1414cd999b20a9c1598a2c99b32f841528a769447336415382b3144628a450e961313b53a9615382b3144611745144cd997fa0a9466c4ea39d46027a2dac5b517593a8e6568d1715ee3a8c1568b6916b212ec5464ea382be276268bcafd02be2a72175d5f105d6345a57bcaf715e2584c53e49af973e2ebc5d3964d15390baeaf889af05d53a7e4c384589d3b25f414f4e77975e39dc5c549239d3a0a9c1588923160d3a7637c89c5054614945f14e8386662eb273dd513130539de54e96b317592716bd082a31615248e153852517912036bd082a7160d1be65658b2d18a2304c0fb811f0a4a248a184d39f27ed0b763b389c4831f018416e818f0ba20fcc2d286f911a62034069827d061236866d0916c861359fc2e885a519f65a646ef857b19022134ad2852708fe0c22406c061031e17442d2967f271e143237cc061031e17442d285a12cfe0b7418e81e92d32271a0c7c2dd101a2ef41f7818f11a61084215884d04fa395c30486f922f246148bf90910bbe436a37cd69900c62b84270866b2e29063e5de880d08562134b4c82dd2bc2063c18e86a50629063e21595e107de3764030803f062a184430486a50f0238344c08471058e120c0c786f89cb7551466f873d017e260272bd571007e55bc061829c9c574a2c1fa4bff846e1612406c0610a8701a401f827d27ee1a42286c9ad0d210b7e1988a5a85bb01841a6850d0ba216842d282dd2d3238ba16ec0610a1a0d342e885a50756150c40685a107e659fc16e86910ca6552416f8e409653194c348450d8a1a0d34594821b19be4af42af803b01861cf42158bfe93a34b44b8189d097ff0fd49888e56965314340308bbd085601a42ae803f00761cfc4e3c29f0d2114361798e5b050e0d341908061009a18443048d351cee09f417882db2b3a38a4b4c81c106ca38bc0008dd907ea108421596ed138e2ca4286823712ea2ccc6088b05054e2ffcb28924696532ccc6088b1d056230ec5948e2a9667476c81184ad23a92c862de8b20938f39ac59989c69cef18240d44e5b869a37bc5de4e2b88ba49026f7c3ef1c5537b6933824b218d37560eb96ca85bb4e7c16e4dc18ff64a74ac04bc1855e0a945e04d57a166092c91a4bc1978e2f042718aa285bb4d84034899705ba567269ec1d9036d271619989c491bb146446e4965817e25923c9c75b0f25068e0fb81a29a6f129c69e40ed8cda03b2279c76709e503d673d80f48de31bc47414cad8ec637ba284c1fd2689063e0c7850891bf1d9446f494b88c2507a377c6ef129511c6113847082af0cbc0ab490189be240203ec07d2f9917960fb85e48e37009c38d401f874a007a434c53d10d11e4e19687928e470e8c3914c2d831237020d1c13103452ffe15896ae929b163c656443589d210d2406cc2d1bb11c962c58bfe8ceb1d8c33a45e3822e601a2f0c37529ed150e2f085e28a07115c98840618c1e0182219d1052442430c92085df246506be861824b24c106a61a68d35069a4d849cf8b1b1c5d069e19a8a4e81a3555c068406197f219342e58ca32f46018417382f7034e01940b28161024a367401097f52dd63a7c1458081010a5c7c74e8548834f193403082f105ee321c17383f10b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc01d838d156a0edc5d6873d0e7e0c7422c82eb12c9034e05f83ef07e60304004806101a656f407791851ef645e48cb80e11c3a45fc20f919303de457417c82f7233212b480741ef8e12067cbe840d380c202fc1f783f3018200240f7969901a6234c94181c12ba6086caa2944119861cf42db84d51cee36ec27484db15bd07be32884e90e6903ce05f83ef01820ef4570838d076e2cf439e93612cc903be0778a9d1d062e2a077cbd31799034e03180bf0182396c6f740bf80c2002406080bf177a167cb3f8de905f25dc460540bf818202fc5608061018202fc5de800926c24e3c03489a5071a17042e8803d076e0a2c1da8b931bbe1cec13b81d72d961dfc1738e40817f0304004800107ea12147149699108e070405f85cd01a610dc079840305160be41cd81ef0269034ea148cfb04d6502caf089be817f000424288472d3238a403180d307ea0184060800917264ee42e88cfb1bbe1be421d843711a602fc6408da101de006205fc43b19be02fc700448580c2248a201c2791ccd0e5e9d2828a81e70bdc17380ed051503be28095b681830bcc17880c1068e0cfc190800901e60fccb1e81a900c2248c00083f3009a546c10c8c590382025cade880d12860e5c0af80ef0b6e51746084397950e5b0c56540efabaa057ca0c8b2c812f03bc04b82b107270e4cbb98ae48727137445041efaa36380a079c135177a030419f940b00120b0c16d834701e6546c0e081ef1ae2380a079c06100021a4403480f327ed0c961598a7e85075454acc41ef83de07cc67d8df71d21086634d97cd2cca5a649b041a98e8a1cec36840ed8a865662060c2ed06420024030804d000206a41f982db05160bcc17880c106764d0407680d300c654d499e8e292d32086465b81c1266e2bdcab78b9d017e1d6439d8ae117360064ade85d30afe11fc27783252f223cf46f682830e0a19cc5aa43259a2e2e9a141cf3d1bda355c38284031906323c5758b55087e1cb2076d34100120fcc030804d26c24e3c9cf8069007a00ec07685b5027e56f41419243216a092c4b24283ab7a00ec01e934100020c941418393196a102c22c848115010e4e1758b392f224f14125955c8507599426894331c2e1cf4175848513920a0a192d341072e0e4c39f845905d60a0ebc88f3d1bda1c145f1413f8b6a2b8452a9433144503b601d939f26c24d04145825d07e60004030804d04d6545467282671d3a1d3439f93091bfa0e4c1dd8ae103ea56f40768283248503b652d82eb1672240412593c48183002417682f105e60a2c16d81a907e600041908061069a376419280d300c638a4b4c81c10b76142cade85b70ce603b409f80c119bd19ce82b8f9f033247122dbc9c5165904feade80011bb203b401096db01122a9460897670df625446dd89af027e2c0c7d7413f935e16dc58186731f6503b66ec813f185a03b4acc847f08722a942968c108b77018c06980011bb20eac1f9804d04d609a4a8a8267198634d40108def1c5e04fcade9751046e161432a847d0cca10743ac87810df616ec921926724463ebc70e92348b772c3c55285bb2ecd2c3e9229217245244e42c383c30b322c3a2ddcaa50b6e1f345a9815f191916de2dd85b7135e2c0c7cc8f6f1f620f14587c5d9161b08949794b03833241b48218e1d20992a968ec91b91f0e38748df49af96822c7c5a481c5169925965b98ba72a422a72480d5fb2f2241ac7d7819912010a0e1418479135e2a94b3b863f1f6206648ec42838506092c2de95fb2f224f1476c4325864a1a420d4c00905da0bc414582db000206a421b896500c654d471493370e7600624b2c28b086e17c404482f305b64e7c034803b01e6566443b841d08b21cfc3a383bb03ae2e6a079c03b2a2a339474e84e10e9a03ca0d4c001069a10dc04485f1163606a469a80631c5238bc010975112ca04fa57bd6992ace4cda559cddb0ffd2a063a687470cde261a4b2c84709c11be65c981b91a6a38ba2a1c8772b6d142eb4c8ae1043621345ce80ed2825138621b8d4908750c969c7936100d226943a6959c85eb380421d418f8af61742062ca9516de0c945c140a386e62dea004c00909c21704030800101460fcc26586d7124619fc3048421062a018c4cd869904fa395c4b289808147002400083f50b9a1be4004800107ea173403084e10b820bd46f485432a36018c7149699108e070406297cd0afe028c143827d031e142c75046f98cfe0c52270c2f309c116c6348897d12451386004834700c216c41f9963d1246546c00080090b6201841a383f32c7a248cb4c97cd1c520cfc54084e10df12a0603083f32c7a370c4914975922a418c8154923a6c24e3c4d28690901b31245a68ae52d42323a37cc3210bea013414382db04fa07041b28e570c22537c4ba89430df25e8473589228df325d44a186f918222c14153880d02be2a8a491c52102be4c2c54946f992ea250c491930b1c7a0a9c37c4a7f8562292a2d8c2f1000200241a3833f0bea018414382db04fa0c24069951b00c6395c304861107ea4fdc7149699038226fc4ba83652f9a250c0c784e108960cdc7558e6b1822248c15385691f590c26184869089c325d404b84d909ce03bc1518aa6831f14dc21286ef09c103ce3a3866e818b173418a4009831e2a04560818f15020864a8f953501a617d4030804d0642) (q (ReplayFast.packedGroup 6 0xf9c010848501520a2a242c27b09c10b2656392c11d364d2c742864f0e760da4075cb1d09ca2c140754241810e0bf40b940878b9e021a10fc5c90eea3714651864f26e65a6c65986d4832745b48cb8d19230903d658a8a9281a32e341548b66810f0f2c6ae8241090a2a0446980870456172c6518d8701ea0fb46ec80d12d360b2416380b10152108c2168483043e265c4c08507032503d646980f507ed121604382411aba234c2e58ca301a2297cb4d82e705d2094c7648f2f0906126c7934241810e16cc77c9197048235741e58bf9230a039450a8a1913b2283c50d96250ebe58dc4f8839922ba1c2438295608483021c77c8249212206be2e5822b022e465c77c863719464614072824127da0fdc8bc8a69232606bc86d8e2322fe108c55d828b051a0b8451e41af84f209ec8ae81ef1ef5045e48084d10c52045c39e84c9099d045e4808b4912f1021e0438d5d2bc6234c5708a5506620cbc3e68a5e81eb02a44c08049132d034631495131681021e52a8ae10b960f2c6ae95e301a2021c52a8ae10b96357407a83cb19465e8c5fc83f707be045c21b843b05ee0bf4173828b1a9a35a2043cd5d2bc6295457085cb0796021c068c3ed194613544bc81e925820abc1518484810f357452a80f515c2172c1e58ca317f20fdc1f383df022e10dc3a486290c46189406880871bfa100c1458399035d1d265708d5d19460fdc1f395e30e9224045a097ee8e932b841fb83e7194629541e58637161e2c0c2c789e307a60abc1518835115a17ec2e98d911306121208bc3df07ce02c4054821f0042259c61f8981022e364494589a90e91133e2678dd9120209ac3d149799bb225e25a4d28b009218a45a0c9810036260a59eca9313b22c561548a8c96233bd4124908e961f3bfc124909496073bbc124908a95ef2bac0dac1b5180e136c6254aeb959e2b0a0dac1b518f92b3e22f84e509b2316a561c4e509b22992534c42d083e3dec534917e899f16142768665099d2a2e58e82ef09d62b8a177c2ef15162b3c1b88ac295c730bc075459f9dea054480541c197e6167c0e04adf943213a44ec4ad7827a3764bfc824283d707740f58174959b328ca254ac783b6501a560cd2914312aee77c9197230a436c9998f7a954b0954795461f8c3e1422543d3572e3517ae2f59005094e45d2150cd350639033e31980cf05412a064ec8a190666283a53fd4890b091e8e2d287a294d3037c70e4193802a064c4024a5d9a6a0c6251ed69b26e5278e013802d1d7d17ae25184a5202d07b64df85eb0bde07b24e2cdd9128526be0f182a08223044416b4995a6220fda4bcc60109a9140e28193ec848346142e58637087a52cc66e824122da0fb4a8a49659a863e024a1d28b0c025f32491c51d14d11346968928b099e13442d686009203297c11e9311047e0514bfc48a1930e114a248ce6b182212442de80ea908f1f4428f8b4a8e5f37dc1b340eb81d630541ba8c528bdb5b6c55c836481ff03f407f913e83531a0c0d48c58893b12742254501887610dc2808c0c8b8306747a845b184e630bc26d84e915c512467358c110b7a30ba214d1d923ae18f48e243a7932a0e6c707430994ea0dcc51e4115822a0c2453a846118d50c2622e846314b909ce13984db09ba2b32139cc4309d22b1a0f3c4e9152d06be21d8bd90a6d06b62418490827f044413940eb985e2cba050cd47086d018e1f0842880c3078469e403b88ae4fb2004c03b001201840578041875a0e9c348403b801202bc0208061007608bc33f85b0807700ec030818f0b620bcc63b86848083002403180eb0082018413d822f0611018e00480af00820024030827b2a760c22020c009008203ac03181ad2721018e004804101d64e3c01d8061031e0fcc7668009007601845c980a107e2210a020c03b00120184020813f03ce018cb3f82f1050a0ed4491413f8012010401d8061031e2e4c05083f107e6210c6a28134814302849b040e98da2118c56b406380c625e2020c1e301d21d4a01dc041027e00ec2e0813f068e00ea09fc0610076248c34886310c5a36aa01dc03b008302bc004403b80820024034803f108e05dc01d842f016210b4030939111422ad4397850a807701044238177001201a401d803f00c217b4217842d2722228401e804d06760e34179827b0e4e0a6409f81ae914329546d14847801201a401d803f00c21a4413d8298901b1d346eb4803887a572a08aca79191e117c6374041801202bc020411182220452020c06900820fd22a2c47919120abc15285448bdb02c4004449197e212442568d648a0b1ddc63241598a0a05622f4c5e90bda07cc5c9472fa7ee09e468e472d9c0e2a7237cc23706290b4e169831e890313f424046d193d6200c4f1469b88aa114ca8a81db03d25c7a31ad4310e5d179eae995e3056229522ddc3ab1b6d16de8e38fa1033241622cfc32f06462aea2a1d62315c1142e52a95d305660a9c242cb111451086e31a951484333eb40cc9068838336145f940f384d62ffa069c39b1a01030634e8980817f15e42f340098182034c2e080bf01820fbc1f980d30dae1a0c9aa84cb0012018449182191c525a64a8d80972b7a03cc17482f90efe07045298c112bd209548eb40f39c520be43bf81c118224572069c0bf07de0fcc060800900c2034c07995bd15820ef40268069007a) (ReplayFast.packedGroup 6 0x37e45d74c81a0d2499424d925498fb30d43484bcba636061c5e5496792ce3e9a25ac51f0969316e9209247092648f20b6cc5b02da31be55e967f27720024033834504fa2f5a4d2c26913492e462568b90957f36d4004474f8e9e348c55f4c5b98b60fd2635c9b508b1143e303850e98cb09a46034c3fad6e5b1461f440f804226d42074c5b800205b262ccc591499310e4d68d91008928d651a8c89055a57ea033c067001130f65f18b69175e0ab450d42d592ee0b54603456383b6158a276c4ed2a11279626d89e482db310c057816c91f70a6447d829a82db0ffc61e822f02d92f769dc967f17af0a6c3484aad93d60a9c4ed4a3597ba2f5c51a8aac97af2f74b7c8bd69887310c1a38c3a98b311745254c539bee0da2621c0f1187b0a1c61e83ff18761b3430882f104fa0b6c621956b18970a643484c438e5e2e7419b4c3daebe30ee0b683fe986b0a7c44f944c985f09f410f8e2e985706740cf8f4898534e0c27292769837118c22f8c1a982b066c0cf9026981b25dc3358c0792520a62553c2b3154d2c3e6ca8eb704ae2c3a5ffc2b316a92fd65d88ba90a462bfa5f9cd3f0a4214946484bf19e962dca585c47f02692a9e58582a515f928d626f84eb154d068e5008a3514c2068c4f446bd8eca1af25edc2b3054a2f6a5f4c29d05312f5693b84db17a90116022829e97cb35d4b674211842214cc9b64be18a6606fa01dc03b07f11ff63fe895897b3002c38d4bd18d6219ea4e0c0a5041625fc4e04bcd88aa114c066975897974dfc98d857b17d12e766088e6b05820accb884aa9955201545b14b91895240625b7d02b095646d25acc29903c607a4698490783c6076c0db42d3920e0b4a5a9c29b12ee0a643a6874712520434b944b4d92524aba169c977053207a41698928969701cc38d445d88ba118c5224b4988c230d2572c6d115aa11845724b418c36226258bc52314f526d606489b495ef2bdc4f849fb88ba27ea58ac0710e352c4e17784e915c51fd637587f4961f41c4334c1991f69028e5d580a317110d9e94d970306ce0d94334960c8f171e2c8124b0396a214645a34af794360dd45064abd8692002255dcb391402118459b40cfaa2a4a2c0674973867a002234ac9731a35068e34a81a286c3502c715427781120d8413b4aaf858e38e43a28366936f0b242fd46e98dd226da1bec37d06952a061548aee8a1f1bcc2874a6994d238ca53fc52515f529a6739833106462c5a513ca510a4627e24cad62516d1263e3b286b88def346c37b970292f700b40138ec092e325c4390496781ba3c9248fcd0301c2039475849118ede263c32748c784a6091c76a46e9814a25a49c2408181021ba23e6c47314fd029e05389688e930ca4589470da5ae3dea08bc1171501195eb0891a30e0e466a2f5c5eb065e0ca45f245eb957a0c8c55745c99436283c1b98a0c864f364c5074145828a0c9a2d8cd67115d0c261848a4a8a0f28545078a1b12062832242ca1513e2286c48f8a0c87d3283c50a8d8314350c9e06683e885934b841e9421f83d239120f5caff065a2bc20dac45f187506be0fc89e88327081c0fe89d681eb231c35c40878c1e021a075c2a9064e2d62043c64d0b9e021c3bd83bd0aca598c07581d90c9e234caf0862481d7064c1f680870ef61594b3185cb03ae07641088ca325fa193c26a862501d657849b940eb8ef6157497e842d077a18dc745841f0a4e03ac848918522f245fc6c38cda81d70f2c07582730796121415782a30b62289c5168a2f13e6215c51240eb81d603d406884e3034f30ac5c24193810e52ac0c98087077a1594b3181d91946234c4ca831c8327021c3bd8ce11946598c30192c328f618941fb81932d6e04ac6fe801707d5064e0438ce1295626540c986251d2619842f54117822e0cbc0d3411793c20cc44f640eb943227642718a12810f03ac10f808701d6169465f8175041607d40b9811d1d3607ac563934b0b660f2c16483ed022e4e1c6518bf9090a06bc17382f728be08fca07827b036a141c6c385c904a63c2a2e4c6572e4506d61e38477099e06d456782531e0d141e11f8e332ec6384ca0785230a12097444485e111962dfc5bc891116d506be043934b01d616940b9848507962fe40f58117197e05d41058e9b05ee06bc268c477099e3bb40729158899f2b0c53084db14e513263148e7a859303ac0438ac705924ed44ca83a781e6503a164d58d01d7173c075424184de5ab2075c08702e6047474d8ac726960f2c094824101d60fb49c385cb074e1214651944b2a12133c16484c91cd60bdc8ae44cf878e0bdc23b8e8515ee39f223bcb1d09ca2b8a075c47701d60b24120808702e604a408e934b0b960e9c264ce9b0796328ca258e332ec6384c38685230a12221c3e481c31cde12161c08c79136225ea23bc0eb03270b2477c9091006a064a164cdcf1cc503ae043817302520494164874d131603ac1e383f726a20f9c312802108ee14dc054843a81d7021c164874d28960f2c4c586270c461d1c120817302522b1c9608e9b26960b9c17b8625130a0da40758485051613240da8aeb09ca2b8c73e44c9815237f2075c0eb1d090b260438173024a0bdc16483c70c9e1cf4a7484c92a110b26043817305ce4efc17b82410252049474d83a70592193c1fb84cf036a13642728b90899f1cf420d84c9a6a2))) (q (ReplayFast.packedGroup 6 0x53540ef4b2b98622cac909858d24212cae2c3858924291cae95a872a962f20346ce4b0fa77e307c706472b8de21612309c72b0c252a2e3958a8b03fe292a519c68f146526d60f4811b13692b2658b8a728e231c44b1b8a9a835f07dc0d745c18b822c3a55dcb7d16b60ab45064ab9945a0a8c5274a8b8e56184c5644a858326571253fcf2d0492431a36dc02b1d591b4e62c95db08c62d22309c2071ab11826a078db10535181659d8b5108be281a2f3cb2f1656137c593450b82d200221f1c01707c510c66ba8a84884b300c53f8baa80fb0a1c03e43e5854a2f1a03ec61100f908e660c8c26821719fc4df407d8c120f94307810b04fa0ba414482fd084a19fc1178c0b137e10c4210842b19be1a441d689770472335414e81e303d2046c03e97b726aa5882218c3e50216109433f8609137e302c174827d0a1610c41d689770472341c14e8e951575142e0bc93e71a0e2aea218c425045e3272212c10b05fa0a24174827d0c120f9430785f50d0a38946b186f1084a10842158cdf1b6610c43488b59271a3242218d3472aa6331455f850a884b183c0858e250ba2358c34282fd05d209f41f284250d222d646838c690db60fec9da8068884b183c55f8c3a87cb0bcc085435f8eb6179a085c6110c1e042a18ec3651a162ae218ac0f9144907766c38a8b123d05b60bd835e82170c54085816d085e10842158db5003a5ee413e898d07ca0fcc032842502e20bfc34881db03ba0c745f444259b6a0b9c09280211a161cd45ce8d1287cb0c54085827d1b6a0074304817305ce382c64886d282db09f418a810b02da554c1f28bcb05fd0f9618a810b02da1824aa982e71c1632b434843158c1e0c54117801c862b18443028613084a10c417f8289037e1b5c2e68609062a59c41678b9d07c92f2e3488b39026910c630286130dae37a42e6827d05ce10c43d186d396a61a42218c69d2d3625bc00d8b4c884b182421586d70b9a109417f96710269109630286090dae266c21284310c2609f4173821f1bd21e8c5eb46058c0a173c4cd86d2960b0fac1fb4b0385de015431748f3a3b6473c24d9022908f1ddc36c46f9af322fb218ec609063a0b2c37c482f89ca136c59f454f8496153a060c33f01811bd606694bc84ef17c413b42418dea090237ec0672d990eae3ad86fc800f0eac0034779960a20ba1b6c77906d9171629e85c482af07ec0ab45ed8e9a37722f3c4e32c2d171e04285c68abf0dc4479455dae7e39b2242d7652ec511760138cd0824f211c581410b8012042c2178c3a821709f43048611001217d468b842b0842049c22e82f105ce392409596c519be042c1b2855d02ee0edc662873d047a30fc5708d871a06373c242455d91a62a1c317915f0bda459222ec1271a2e10842158611001217d422e817719f6157419d850b11f632d4a5d450b8a1630f46c38485155a3cec15389f31ad628a22aec2ff076a0edc60a8cc503b21cf463585b509a64f0c6828c5a88bb007417f845d0aba157c39f81db255e1a4222ec6910e6a179ca068cb51672341462141279a2e108421586092f6a5e9c93f928108ba049c17882e71d4a363c66f8ae11796234c6814d17801230ea36dd3b90db52e965d28517175134164fd81150a4a3202681d18f2326124c8cc4c6b8906297c34a48ef87c6103a18ec2cb1a6a0c744be88ee87c70f8c6354cc5876e33141da4cfb91c20b6c1db83b50e76075cb564cf59142115433589b4982b0edc1da873f2ac5170675b8257182a17047c441eb83d629f266fcd35043d2ce608c866d19a92aee00483f893f72ce455d846313f530ae66e819f033a3d024fdcb3913f62aea2dbcc2b0b6d3376801915f03363dd210fc21f06352dc65d48b71065a2a6a0a9c15302aa3b1a0c9c2030325336e2bd86a12d3533564948cc392fa4aba65ed513046a1d344cb4cb780ca2122621d70718865c2265ad3b9031e25da657ca8d16ce0ccc5ae4cad875a2d4c44f93b90db60a7263ec6770e69310e35a86b724a13036133836697e7081cb2d4ba19e023bbc24b8ef68c8f1d8c323497586620cac51849439e9a3ecc24d8fa883cf079c5d084dd153d079e26d81e68e2358dc0c9462fae465c445218371140d158e22984550e7e158a2f6c493093e473a1f0c3e10c5e114a22ec18301150a068e38cad17e5068e6578f8a803b0a1c2f68691050205b421597cb05e20074308842f157a0cfc1a4832118fa2e7448f827d07ca11b432886910b9a0fb459984e70346250c60643e592ea2cca140c5ed05e258f40b6842b0c1218442178abd067e17d434883e5050252ec14d43e5867e1a4410d97cb1336007455e834918fa2e7448f871108ba0ff404b928b07ca310a617c2b52e9d17b60b6842b05e217b419e8611185e05ac2af878102c60fbc1f986090d220eb410d8635050e1cd4348801d18fa2e7465682eb166632ce9e482af099d32b68e291c90d624732648d3b9297531f613386f112fa0b6c32d445d973a121468282b108ba0c92617c5ed185e4ee4b3f8c7c985f17b4178944d067a09f41fe928b189517b6143816d0c120d3469a842b05e210bc210827d05b63244617423b8de217b411d8584979b115c9888bcc9923007430886910e6a194411a84e90bda2e745994711a3923c1c388825713e1323e4c392ac991b123c25391d2985730ac3884c838582) (q (ReplayFast.packedGroup 6 0x21a020c6fd00821d543a18cd6961f1bf434846578cae45948af870322c5273e17982db005d23be1a480a68a1b082c690952515064d3a053c20b02e2029c28682f90dad1b3647782ea8a1b143410586cd02e225a44d6c39927611436729820b06861bf4a05834902e237a409b8ce30a19029e053886c92cb107c6304875a5da01ccabd478f939e2b52390c5db25ea4baa373d18d2016126c8c14479866a0c8423c84eb14be2dc2227c3a1089d135e1658cda825705dc29b4109864a29c201dc2f705fa316c01d827d0e4e14c417e82f705e2316c01d827d016a1a441738b0f025626b408496c504d6392413486e70b0a1c842d184d714ba26fc04b869129fe002446988751df11c8634882f118b600ec13582fd05ee0b9c13e872702562974a7f86510012340439a88d309d257ac29882eb230904ae01d827b05e20bf417b96b71c92002430880b51302194494597ef1a021cd4469896509d21e3a01dc2f105fa1a4417b82e7161e5adc72480092d8a184405a89810e4e04ac0848b5305161e8c9458be9084e135c01d46e78dce245c601872104fa35ca587c97d2d8a5aa256fd4a711a9171e738825504a63c3a0efc5c703bd199e37e807d02ca05840328e4b0cce1d0c3aa864e8ccf199c04087ec934b01f4391c68318623402227c6e50a7a113a0d4c99d0351007e2a0812f0d1e007c05e83550e4521fe09881f70a3621c408f942e8c2b1854408423180ea08c23f0ca19142a1f84275950913b121d68489185109f092417547e98b4a36049dc47e792e64e32388cd530571131601b9804853b1f9c2a9410590ea075408284c4817704ec587409b867e294a017c02f224a1bf404d8eeb193a02ec7b9829d223a0a2c06e825307621c445078215045e2b7c8a4402f805e02ec7b9809b1dd6008c14e911d10fe09e40a790d501ba36b402c47118dfa026c77580bb1ee60a7488e8279224a0ed41d880dd141d00be04d8eeb01763dcc64e9151053a00bc01b8035225e421c9459311051a44f499990d50d6f09a448b80f28137019c04d914f053a44748a486b70dae1c4455f8734813702ec7b98c9d22a21fa417b91250e220a7403383f3225a163c0158c272e1a20d404d90d500122afc09289a50d211fa638880bb1ee632748a8829d223a0bfc427914f07e2019c13c838d001244bc34890d5051a32d470c93e70fd2502c3ef9087048e3722427c29d05fe1c4464e915101763dcc88e858704f20e3486a82550c7e1bf45c592eb142e0aa442747118c6e32748a880bb1ee60a74388900105fe00a4a30827921aa176c1f98af922591c4617b8637193a454405d8f730e220024145812507e644b42c7802b136e176489b808915051c4614e8d5d229e0bdc8928c9d053a447432583b104aa329c5c640bb815e32748a8829d223a09ec14290d5224a0bfc1d8811d0176421c5a98247051e2d746ae81771b1e36d463b88e1187a2aec57787110e1259f205dc27b050a0a7417f8cd101763baa668d39f007e02a472540bba24a44741d882530176039489e4cad80ce4c1205dca0f1b1e31dc05d8af6994f1adc8a4429d853a327614487eb0e9f03c403e429d853a3bac17882ed200244943a78f73193a4522593c025164d32760cc802502a244f4593c0df1b161eac3d387b90f2e5d4c090474fa27a454413d90d50bb60a7477582f1200200943218af90e9e44b257cc58f136d1d3e8a88643053a3bac072874f229e09ec86a83ed225e388c21191368e9f0a7477591510b66095c31f913d0b531934285c0e509331bf450b445d8c7e161c22e856d136d0a76285900122920a748a783f3094a44b214ec00900ca454437e816b22921d3c8438c1d051a000456b863f0b0e44bc285900102c625cc1a282ed048644942d48983053a0a5486a828b25d622a445892a910721fec6d39137084644b214ecdaf037a0a7424c818104f645047b984b903322c9c4fe82af15f130764b9823c8e9f000489785990c7e161c6d7803904964d8c44e92a90f0a1f742a783db183a372486a843d22820a343a747eb80ce01f204dc0710fd61ea4456935b01360dd46664c918b0e329a635c5db0bb243da402c8052fdd02ae371837501551b6e1e9888f0db531a6016802b1ea9318622992ad07de513235fd59709d61afa05ac73d01690e761ce8534933b26746744c5b873a02c4bd982fd0a692c2e1358d72912f588c58546a98d5211fc71a487b8c7a26da361cc5b0d85211e4cd884690e305f4a0a46c387be106c3618458839b1a34370846f2a7a21c4439887b112e0734a044c5b87be316639f874d2c0d0e3e2758203071e056a582cb0507fd18ae31584589863267467342658bb60992613cde92cfd08c62ce8230983f1dbcbd187208f1f3be48bc91950f1e465a60cc6770d7e58ba5e5c3cb00f914d629a81be96c32f2cb699222936b078c4da42dd85ba2d8260ac5350e4d300e39e8de08433300ca9782189807408c7c3819b23a9119e21e846697db13d4452879d10c6017c273846a97d310bc2168726815b02b46884bd790c611aa118c28f007208c25e5c5990b3a43125e3c73f0e8e1c82006c13700192e962c7871a89ff13fc29b49b9ab6e26e4acc4b49974a2bfa166c2cd185917be85b8d6e86c73c2424b8f02836702140d985ef06c52cee63092dc965f456c8b2849722a5213e4278e1883bf) (ReplayFast.packedGroup 6 0x2f421abc57b06ad160e29897b08ad31ad438740e7811a039a22ec20309ce160a20dce870d751036651950883ef07dc0fc81fb13c10ee66158cdd1efa066480842e3827a0f7c20d86790ea2103431a42bd8dfa281c1718b570b9e0af2171c3b905c62cc437e8a07055e2c02171c2e3168a085498b82f12ab50ee637e8a0707e22c041578b3119c62d5c17182b3168a2d54a84830f9796328a171c6fd140e2d4410385b3061e1814a958b01055e0cac59882e316310c3e37e8a0716020abc598830f0efa2f2c961430f8dfa281c15ecbff16010a7648a8c8084c3165c64e907b04c241e415e845c84c3327483d82bd207a0c3c1dc8ed10cce09241298fd5202e1fa414685691eaa09ec38582db1fda00bc2ed8351053a09822b4c30f07723b443338253202e09247ea87e9051a4ee436785a520de0af481e8c9d20f6163c6ad80dd0e3615a40398fed20a64e9414b86652f0d199e1dc8ed1057a40f464e907b0b1e199c7aa80dd136d199e82f83b91da2327483d82bd207a190c470458b81ba0e2e2c589b6857b0af41c583b906cb5b4403e42bd857a0c84333838b20be0ee4768830f20f603943218a17139e4ae417682db01e2530413d8fed06ca374215ec38b20de0ee4768901702aa199c82f80e500be1e643fb874f01e210bc83d8643057a0a141d8902a8e9f0e2c82f83b91da20394837901702aa05cc4ec866787160ee4768866704a6405a333c38b07da412482f83b91da21d3c7aa827b05123fb483d80e50c86388c333474f87160ee4046884d0e9e41ea426c38b20be0ee476880df05da0c8495c906f033e41d4321838b20be0ee476880df07da412470e8922833f17d404685110a9a1c240cf97a5037e281c4268b5087af18f421f92ef07ae22aa1c5c38b0b2f165c768483f80e6008c06f83072b990e2e41f907907163d54217907b0c7e095c1878a17071602bc7aa438ba0f202341c5907b009a1d3a1c5c63f01ba023412b804d061e03c450b430f979619345e5907b07163d542cb8ed101ba218481e858f061e26de5ec9324861f21842cb8ed1207a09241298fd5202e1694176902b07163d545e5907b0b1e165c76880dd004618dc36d89b70e3620c441d88350ae2003c07b87af0ff222b404c85fd06ea0ddc16282bb005e0a34187823e95db163c6e34923883e414a430c3ed20be165c7689049006e0e2c7aa80dd00462f2c83d86371c3a414c20f907503de1c2c02d879910c21ea4456846b1b16148c2fe470b84a64ae21c5c5971da218dc491905320be03941c590491c461c2a1c5d46107da2f2c83d892320a617642cb8ed10c6e0e2c81e445d88ba40f2491cbcb20f6165c76886370846238481e483f81ca417a1ebc599107e1e1c42f83d70b7e137c23248e18b1e009c4db85db0e1709ec7f646678846414a2cbc597193a41ea2cbc597207a0ee483c85f50c7e199c7aa870b04f240ac0048abf0eaa1bf4133826920be193428680e1140628fc1b88a4c8eab2afc37e864d0d211c2e7aa83b920f218fc2c385f51fda0a2c97588a925523864576828d1faa00fc16182e1047a02ec0044667877241e431f85870bea09ec7f692eb11524aa40338abf0c9a1a44211828d0ff6414a2cbd05f077241e42c5866720f609f41448fed0b2e3d52333c3b920f219142c583d10bea199c7aa8c6901c226dc10685db087a3fb427081348ccf0ee42fa864d20f219142c5827b1fda176c975887b11524aa42b3d2a5051a155e00484799b6a2c3a1dcd05f07e640f41f89049193a41ec2c7864320de0ee413d8fed0bb64bac4db88a925524a94146828f03723f521dcd05f20f6190c81e858f1eaa31a40709425136e0834a6e88310ada176c21e800b0f0a3fb427083dd0972419a1b1c0df1c8d0d5e34f8d4e860f20f43c28037087e0ee41ed41eb83d20c6c6d841438a46248a062c143062d00ee333827b05120a1417e875505e20b9c06281eb016208ec183803b173a2cbc1ab4307850a09ec17882e7018a1d540f58667060e0d5e01d8c82860f0bc417380c501621d54183869d2d6e25ba183c6fb050a09ec17882e7018a08ec058875503d6199c0778b9d0cce0bc417380c5060a0a14144885a860b4ee45c98a5c84774ad411d855683d72dc41da857903b23832062c2e705e21d5417e866704f60a2414280c51b1e4d041178c7711c233141db873f0012023461e81eb0cae10b461d41eb8b6a0c140f58335155a0cac1598ab683d707ac1ba8aba860b16d400483050d6a0c1c2e387a3118d0c1e0f58abb0e16027a182c5b51e26094c0f58abb0e5a027c23c8566818b0b9c178875500120bf4333827b05120a14058803b0d2250345a98b9d19062cbc0628f1304a60c9c07291cc818b03141828f0d04a60c9c07291c6860b1c0c7888253064e03948e540c5823a14442169681018a447c24b9120818b1944b368363064e57a406282b50eba150430c80b716da2de457a83a3060a0c1c371939906ae17821b1c25306c52cbe32b842d2d022cba630cbf114152dc61db8cc505ce1cf4b4d445d804e11723aac2f105ce0a14aa982fd0cce09ec3aa81250d22309c5a6475585fa1b5c3aa4b53863a032c56f47558eaa0a14aa982fd0cce09ec144934b158e0d943488735255e344c0588bc717391d5605480651c95199e3aa82f10cce021a3bac7750da91d5617887438012)))) (q (q (ReplayFast.packedGroup 6 0x128c7a6405b82060bc40808f4d1e8a0bcc130805b083e127c7a7410380b60bcc1788261001e1c1416d819f069e40d42a9903907e2019c08185f10112002442183492062038432185fd11622b0c5eb455385e20bcc00782610e0a067c1a79035032e165c233c8bf075322b4972434f80b60bcc1788261001e1c142fa82ed07e6107c3938abf0dfa1934641419f85e2067c76182f1001e016c76380e10c86107c0f78eca833f065c08082f305e2098400787050b1a17d416d834f033e40d481880df02060ea433d93df09d2139424884e110ca119a248c0df00461e7c3d7805900164bda1d4c3a9117d067e17982f104c2003c131805b02020bcc1788261001e1c142fa82ed083e06fc393819f011203c424885b701ba281a248c1bf0bea037c50382190c86286c53c85c11946173cc0883ed2cca133a0cfcfe51fc23f9c06f819e869f016c178800f05b63fcc7fb80df0c8607bc20f8ffa832f0bcc178826105b6196402d81971fe6107c7fd849f1ff1065e2b882f305e209842c6800f0e0a0b6c08086591e7e51cc2ff405b82020bcc1788261001e1c142c682db00b6065c2b886590bfe3cfca398ff2832f0bc408082f304c2003c382858d032e0d3c7a3904b284a20d41d4c8ad0c8617f21a7c19705e20bcc130800f0e0a04049b388b110720984251858d284a3d320cbc2f105e6098400787050202016c2c682db1e8a3fcc81790311a1e08941e285d9257610fc97988b1205a164c3d68d7d1d860fc43f390a70b3640e2081cff304c63f7202dc10105e60bc4130800f0e0a040c32c834f00b609840cb85d90b1a17fc45887ad1e9201cc4038ec6832f163495d88b1115e218c45a867b032e3ab432180e508d613947a64197a57622c443187ad1afa0384321846b09ca3b2202dc2f305e209840078103069e196408087050b1a3d1c762802301ba0ea433d904b0c8617f445488b101ee1e743d68863100e0264002846b0016065c62384e511be1d9402d8d6d00b10ea645f88ad0bfa190c825434f87e60fbc17982f104c2040c32c800f0e0a0d3c2c6904f207e413431f85990b2e1ac4248434f8bb20f1432c82250b1a4bcc2ff8593115222bc3f38785116a2d8433d859709b641149818fd08207040417982f104c2003c382858d05b63cfc7fa85d90bfe22c445788ab0f5a22d43c381031ffa18fc1a7856f1b2e3fe21a7c5971ff1040e03983f31d7a4bdc7fb4101820610b408082f305e2098400787050b1a0b6c13d834f1fea3fcc7eb9367115222c495488390ff618741468fbf0cce223c75e434f84c63f742518fe484c71c142c685db199a22a495480f704c50aae1a883a8820709ec179810105e2098400782db02063f9c24f8fe482071c142c685db199a22a495480f704c63fd40818ffa84c719646124103999a22cc41088b110c622a495489c307521fec28d851306a20dec7fb82ab055211aa080c2f305e2098416d8427084604047fd84a91fe50406179842708460bc4130800f0cb209ec22584a920b23f9c2ed8c9b02ad003e00782ed05e2040c80e82f304c2108c80c84a90201055e3218af882070bc417681031d82003c17982610b1a176413d8fdb02ae098c80c901f0c8617ec454883d2b2a10fc1f6901a84c70bb4178810312f6003c760815704f63f6c03a85d90aa62be441886372552098c146828f0fd23f0a0abd0270c7e095c2fa85a9203d040e17682f1020640741e2800f00ce0bcc13082db1fe21964112858d04f62af455f8fdb0002406c0ab87210b2616743f38fc282af18dc31f8953196a409a081c2ed05e2003c1798423066d04062139024801f0bcc17882ed066e003c17682f11e860bcc13085f507e6409c0339023203e1ac431e8abd0c9a038453b400f801e17d4161400f85da0bc47a18ec10202040c80c82f305e2098417682db1fe2163406e800f16964072007d599051a407c06e80230952163499a94dd0c8620c441d800b001e01bc07b87af0ff2236cb648c471b16055c15d410385e60bc413082ed1d8204047a1802301ba040c80e841f204a1c0c2fa8727037e566480f80f10c86290c5038a7902f63714a558ac927a229d2081c58d0db5040617882ed069e040480c8ec11e86008c179826101ba16340819025083e407436dcd890c86407a081c2f105da0bcc13082db10ee17d428887030e4e0bb41788511037e3b047a1901f01be03c4503851b14dd040617682f11e863b04179826105b63fc432c8d2b1a5e163425486db106220ec07b87af058a003c08080050206522c06a80db29e5205e5b2891b17691d461cd828a8e9f3a5414f462d8af64ed412145bf806e20fa248c8a30b7d11ee3a384272d7a3632118c0b10461107663e8c8285a71c146414231853618b4ac194ff12ee301c3a7847d083a0a64065847b2de20b541698d1b051207a40f18e7f2642537c142964711f60bfc55e967f04622e74813423189223f6c8148fc3203640742ed824b04611d3e4bb8c0705a22d62049c02302421edc3da87a90f2e016400580928e3703f432c881682b307940ac457f8afe37f2385c51b10e1117628f845c8cf31dec9614667807e30720c4c1891cd1184e545854b0c2506be0fe81ae875b090c2bd8cc30479082610486fd17e504fe1d6813e81d70cc4075415983ae056231ac3af194918163a886348b8b1d7c2e245978b12) (q (ReplayFast.packedGroup 6 0x6fc1e9418d85e20b6c1768163045a01ec0f080f1193a0b0c00782f30872144434d81df1b0e07946418651023e0a0c14e869104b609ac14b818d277216944e2418d82c603c411582ed05e60bc419082270d9e17344df81f30cca1bcc479818d17c22e7214ec29d1f0d096eb7480990f4e1e5cc02825b049242d2141cf0b1e5e1c14796425badd2601453f82490c8642c470e90b2844f0b6c2e8967f27720d34594954883cb0d24a26818f27723a7434841e198a631e4a658d0b0ba24ee458d97152a9230b41a6944d0d91077e21c81e100c214cc69081df1bb25f341a641e181e22e74253891f239a470c8dd8f8b23ce190c70e41df812e077607883491a4211dc48f84ce830344e4922924704c643e20acc11f05dd03fe92084ad248d01ee07f81d702c6327416181810fae058c07f8c9d058606042e682ed133a0784be686cf0d8e0cfc1a38de505e24d3c0f281e305b60c8403d801700961fa414b821b0cb607cc0ac81df0de606fc2888097031b361c2838c83021206343698a49079a291a0c6c2b1120628fa03dc1e5134606343038537087217a4141807a8303078c0f085d12cfe4ee4025829f260103fe0f281e303c2075c2d98163193a003c17682db05e60bc419083cb2926173c67e85cb270e4d3c2b2834d0c26376457085f10bc607740ca81bf030e060442485110e82132402580ff044e193c6c387590a0e31fc18a8555128622243f288cb04b61d2c0498a4f0c3b29b43658a4089ff3c2c7738f2f1e5a098c76f41dda69e075ca49834d1bb22b841e581dd0c5e0b3427f88f28be321dc0c2872b0a6e56dc21c45e38c525b6416145df993a0bb416d97a306d11706012802d1d6516a672693aa8b2f3c2c0cc8eb48b230924b64458ba4121c1490544fd9a1659921ddc3bb09fa0a9c514891b143913f651b891b14e10eee5ed82a50566205a164c5b5146a5fe40ec83bb0ee630f4164872d155a2f6c55382a505664c745dd42c982a213ac511809e841f083c0db429d9f661c147d8422d87ee058e55f8162836b0a7448a84ad092a496a0b1c00100120b240b182f105e604d4007822d05da0cdc1a486fd05b6178c667956b0b1621dc296852709fa39ac3178b1d08ee0abc5ce8ceb036a1ce22c5c2ed05e200240078163045a0b2417981350bc6333cab58349193a162c2cb8537016a307c2c84597a7ea598c39e8591831e225a2c5c16307e915be1578c2e893b2f245c782a514a1112e1578a8087af3e340cc91a885930bc4179800f02c605ae2258d37093a12ac9324163801205ac37e8c9d001e0bb416d82f305e20fcc164816304f62fa4216864d00ca0c741e9cb9d05990a060ce81991f6d058e17882ed001205ac16483ef07e6058c1a486fd12e63274179806507a6107cbfd8280859b2ccc25384a123c10a06393828b0c9a02242f8878100421814166959904362e7414082eb0da62ccc57582af02110f4e17882ed001205ac16483ef07e60d2437e8c9d001e0bcc14583d307ae154e1f9864d07de1bf43aa873504ce2e7405a85832a1232cc1e343d787e6193414583d70ce656f45968d6114050f5e1f9864d07ae3e6491b923501c20664b8543d787de0fcc1eb922524463e54ade8587005203846c443d7887e0fcc32695bd07de0fcc3aa82670e525d9c52c82af186d0f4e42d83d3238a46fc7c391d92372038470e43d3894e470c8f291bb23ce47341b2c58707ad0d3e84e91c5237e438c2ef91b8859302c465b422d845a1294115419fa24e482c8f7871b21d5030e0338068803b1ce425384a523f5003e64e801d0692002419f805b001e0bcc17882ed05b641dc06182c904c241dc76790291ffe095c0cf905106ca0d441a7419fa0ee3b3c12b8423033d0d9683b8ecf04ae162432c87f1069f3fac13d819f833e3d4a164c5990b36411c9458fd281870bc4007801d06920024767805b018641dc12b905d0c9a56d407280af142d030e83b8ecf04ae40ec2c58f52803b0bc400e800f193a3b3c164903b004e016c83b905d05e609842c482ed20520b6c32682572b6a03942c88251208e3f4c9459311142e0cec061944f17162b7cba742c9801e0bc464e82c9003a3b3c02d90770c9a095cada842d05e2003c176902905e6098483987270e0e2eba164c2f1001e016c64e9077003a3b3c7a98257033f037432680f12b6a285a0cbcaf316422c7a00ec2f3032e2afc37e860f0039065e02d800f05e60bc41309077157e1bf483681018d62193439a405b80b62f2c637836480b70bcc178800f00b6411c1f6819680b70bcc080800f05e209840cb83f31d9e417431b906d00b610b420f8f5320a2037c039843f060e2174234410185e60bc4130800f02020d240048ecf046640ec1f6905d208e067c216841f1ea6414401180df00e60c1c645419f80b641b2080c2f1001e0bcc0808ecf07e6065a080c00f05e24ee42e885a3208e0bcc0808197846640ea080c00f05e23f4c179905d020210b420f8f5320a2040e01180df1b7a01cc7188844820341b4130805b893e41ca007c2f305e209842c6800f0e0a016c081802b02020b242fe4101820217d417895b48203190c31b82f305e2098402d800f0e0a065c081849700560f44080858d0bea56ec1e985db106220dc3c288b50cf61aac2e893b90b4641547f08fc92082200c270410385e20404179826100b6) (ReplayFast.packedGroup 6 0x146179805105da02b47c5800f00ee0b6c01780fd02c6068c049815123b502b617682f300a2003c178842d0599014603b801d193a0bcc02880ad01b310b4326926f249a033e07282570c8a1262056c01d193a193407180cf00a201dc00782db05e600bc07e8225003a058c17682f101b202b45f081bf0a5e03b47dd8fa701ca095c50b40ed8e02009407680930132242c5388a6b0f4a117450b888500a621e43c1807300de13ea076c0df12cd0366067807705e6058c06c40e3819e01dc00e8163193a0bb417980e3178e30546e980d981e2036450140e3819e01dc179801d02c6327432680f114f203660728966819f0bcc00e8c9d2e1e18fc928405185e6007464e82ed05e214443848727019e01440df864d2e1e2d52028c2ed193a0bcc2888727003a1934b878050819f0bcc00784a1248d01de17981631e4a058c00e83ff05e6058c00e8f37193a3ce431e858705da3c4c00780771d7600a407081ef1b123ccc20f8f1a80ef0bcc0b1801d1e6e327479c863d05da3c4c007842d17d21934799819d0e1201460588b54809f03f431e8705004a162406c80e300a204840a58055009e01dc44e88a9272e326203bc65901fa0894382858901ee528ca1e83a106a20d4c0ea87d5101601dc2fc88af115622d43c3867b290a54ca03bc5730bb21e443c1405181b2196407e82250c7a1c1401285890f661edc3da87bb01ee22b43c388c3294617e433d83a106aa0d441a9856d0ae617642ea86ad0d5e326444d805100ee1e0a05ac63d2efe362a03ac35100ea099203dd1f1055609ec87640138f7a1ebc0908013009e0252030c63f01ba3622025d1dd24de1c14936402d805a06740cd8f88805b19a48ee401d80960bb417982f107da0cdc02583ed05e6033c1768c9d19fa173c00782db05e200741a28177005a10ec030898511050186a4a8d40805b05dc3be863704f602a4651864f0c4a15fc570816b084e067c0168233095e31ac57c401d80960fb417980cf05da327467e85cf0796168c2d98163001e0b6c178806104f61cac03d862f003a02d407284a5094e3c62030ccfd087610dc03088770e564e9463c937b03ae159429b4061887633f42e7863701da06540308383069a0c0407f41598052170207fc01d02b203fc01684a52c1e08cc99a8f2f01be30ca07fd20b1f2603fc78c4159894e12bc893858b24122acca1e40ed879639ac09a8d412cc62c4c5818f2f095e3c5a067c1632d9a012c2d185d1067e0bcc16d8c9d0d8e1b3c1f6815905da0604067928b133a03b4487829b053225dc1ab81db2aae36343eb96fe83030d1c348415984f602fc21b858502b2113410d81b30805056621b808909c214043374103983608e2076cc9d00f702c4161404b82c6327400782ed05b60bcc03d804b01da0d1c1a281028257176c0ab41038ba2168413d93b9268202a405780b12cca0fdc211842d15c20f84219834f033a27ec0c040ed809601ec05780b104f6058c64e800f05da0b6c17982f101da267439783f7085a0f4a076c07b009602bc13d8bdc816b02bc0588ae31cd618bc19082af054a02d40768b1d2956598c0ac8b0681db082460c40b58c5e39ac1578b31093a0564314833d0c11012e03d80af016209ec0b18c9d001e0bb416d82f305e2012c2e78cfd0b960fdc395842d30220b34317847709fe03940c0404b81520d1c19d83452926075c0ec81db281e4dcc025802102362444054949303b60764025802103ae1df496181770162328c44196650c4a2c14570847d08f610b4219834f033a049a03dc5b302c6327400782ed05e60bc4190807b016a0f2c2e78cfd01da0cec1a2877d02ee083ca49894f26e6180c0fa81d90c0a2b846c38103140e280460c8a048207047c9e2859704922762076c0b5193a08b403d85df05e60bb40b1800f05b60bc407640ff82a22c9a076cca319fa173c1e585b3064203b40308d21037e2f8429784d5069a184c2888ae1063e361c28380ff25fa1d640818a7314c20c24aeb8a4a8207155444488cb0256040c527412b98321d2c533410393da187453240ffaf460f2c2d98321288631fc18a80151736180c3ac85551112232c3a58ab881db33f42e782c3079618dc09586270c525b84076801501fe510c253810308ee598c5894103a142473478991c32376040c7c5412b8b9633f42e782c3079618dc670812b1cce03fc23b84a7123e47348e191bb1f1638748f3412b8c9e33842e58cfd0b9e0b0c1e587c304d209ac4218585180604ac21c95b708fa13241a681dd0432361c15e89f7140227e422d8a0482570f2c31b841f0a6e1bbc264834d03ba03fe6c3862f237e46e48ec91c51c3a3e1a05ac07b045a058c64e800f05da0b6c17982f101fe02d439385350b0614b4721899d083e063c9dc88a12c462f1c078812b1b0e2b841a28c3517a904ae07884cf025619cc9e2884f0b2d04ae4fb89ff140a28040e289fc81ff08b403d8163193a003c17682db05e60bc4161818d068e0cec1a2820f031e1744b3f85a101fe21dc27e812b08fe06d207fc5d1031e2e4c0bb825d01fe22840ef8d872ba60acc52a41df81e2077c0f0811f0da1078607881df0ce6133cbfc86530591077e4eb89f513e2281450089fb123503fe078841f01125664421951515c208644fd80fe831b08b40b180f100f6003c17682db05e60bc40f0818d083e))) (q (ReplayFast.packedGroup 6 0xfc480d859d01b20a344d48dc90fc61f7c41c80db0b0a195444985db1fb609eca128f4281b700242bd8e051d3903660568ec1157e1bf434883f100123f0c8018247193a328ca2595092cc6173c8118ac1090a033e06880eb036102b6056901e806b00d42c840ad993a40a401381570bb63f6c05680b584f63d0a056cc9d2052009c0ab85db1fb603942c7888f1066217c3218469087a20d445685fd08d61d7c2eb883b0f5e0f4404688070922362c270806f2042125c2f2409584ce0b52049c5272ff501ee1d28b4080ef099c5a940758d66098202fc1f72cda10c202cc68f0d79014e22c89fa80a31c5438b8470809f2cb41578a028097169451e40339aaa00c6ac88806805f02bc01d402d84ba0a2a008c0dd049200443e784c4803f0e8c34794f0803b193450b401389be5e72008c0370b3a0924a69400f803a003c1e88050801f00bc00784ad005e00740b18c9d001e0bb400880130b12007c01680311e0646bc012842707f246a48d385d90c7a095c072957d04a222cc84c87f90e2100c600e8163193a0bb4216864d10b63654786850b238d00b68d9842d23bd007e0098011003a058c64e8077085a193400f924b019e3cc200fc42d005e003c16d84a7228610b431f802f0e0a327400e864d05da0bcc5f4816304f6098c5d782571dc1004e008802f003a327417682db05e6004c00f8b2b241a484489484270e0a01ea00fc02f003a327417682db05e6108c216926d0096452c91d858d055609ec8864013a36210b48ee4011805e00740b18c9d001e0bb4178801100263ae40168025003e46c47c491e3083e16348e491c101be478c42d8d88803f003c176801d02c60bc475c8025005a00bc64e82db05e606647c88f711f72342420f86590b1a1c147d18f9b078a1764586859301e2193432192e901ca22c453c811f094e1e74431852d12e201642358a6b0eb200cc01896b080270044009801f005e003c0b182ed009e129c2cb404f801e00bc0b182570c7e4ba4458811f094e1e746c3805e803f0044009802f003a058c00782ed05b6007c0ac8f03223e3e0c07e83f9235218f406f836321324c44945828d0602311c3ff87f700e9007e017800f05da05ac017801d02c6327400782ed05e2007c027863d00521624029841f01fd014e2538218809f471c20f91bc803f00a42c484a7238a038c7854013805e327400782ed01da00bc0078c9d0332013a008c07701b200bc00e800f0022004c2538fae802700740b18c9d001e0b6c0098f35249e453406f80fd012605449334013801e007449c802f05b60c8438280ad0026025402987a50f561ebc07b88b51166007c30a85fc803f163438286590cf606341d084a706aa50f400f868f06f653c440f8641115e17f204ad14b083e44d200fc659031a0d5425383a1287a19ec347876729e1004e915841f2491004606c802f02c6003c16d83210b12007c0098705015a025405a815d044a03f432c818d06a60d5425383a102420044036819f01b6068c0c086ad029a19ec45d8c468347162431d86af0b6217f20a6c7050cb2162434786930cf6305c45e40db829a036c04941818302052c06e8092833f16542ea92f2830324ac9cc4121801e00bc38286590052162442c87a50f5622d43dc881f0cf60dec35583af0241057689d841f2261048607b800f01fa50f4090830102920d3204ac0ad0e0a162449d809501fa196425384670cf606341d0835503020d4c0ae88592f16311a0c0c705031a0d541d085890cb2119c33d84a701fa01bc0c0815d06f6206c623418d86f2528a0c0c39f00de1624382865908ce19ec25380fd06aa057462383a90ffd057638280290d5a1abc0ae81210f6e1ea440e88ad01320dec15a85fc82bb04bc0ae81ff0402317404c415d82ba1efc3d0889500da18e4bbf8858812b3ba420f8ee48027003c0178163193a004c2538f2c80a7366c0074013993a24cc007802f0026129c9224013801e00bc64e82db0026129c8a3401381be003c0178c9d064203f40498151002648dc20f9262802705340a580fd044a00a42c483c500e6004c04a88a70f4a03dc3c194a3287a00d4018805307420d4c0ea880b061a54cc34985c2803f00bc64e800f003e013e2538fb0803f00bc0b1800f003e129c75a401f805e24d40078deb005e003c16d801f094e3dba00fc00f01b200bc02780250e0a162432c80fd0c7a17f445488b1116622bc07b87bb10c61fe441088b5294650f4090846908d60dec33d8353029a1dac00f807481b300bc00782ed01b205ae2538f8681b300bc64e800f05da0364076c4a723b10366017801d02c60bb42c680d9083e3c348ee91c7016a362c31e86770f4e1ebc3c388b3056d036606c80ec81ff193448f80f11b12285c12b8f0481db00bc2c6800f005200740b18c9d05da3c2c8e291bf01c710a406f8d8881b300bc253800e815b176403988112932216203bc01d00a101d612b82b8805f0074017805182c60ffa017c077003a3274179802f24e219340679252805f003c03b802505e6007402880ad033203641408fbb083e161c7d3863d005e3d8c0728250805f0bcc7ce8fa705b600bc97788a925521e1403a82591eda3e5c02493112516140c18982690afe03ca06cc00f00a202b40ce8077003a327417980d8815b01dc00e8c9d05da0bcc8f2864d10b6473407282570931) (q (ReplayFast.packedGroup 6 0x1604807817317da13a44f543a9a026402c07282570c8a10bc2108f41201201cc40380330f4e1e1c42f84f508d613ac80743a78b9e192a1cfc33b18ed0e762728c18861b4c341db81db06190e0e925870524990dee190874286f31be471d4363826258a2109c1d704250d5e0078399049705a4094824a86ab007c55c8a1886a7003c0dc803f0d6e4aba1a7cacd00110d1e321918484b3096463f8a14866f327c977431f894212b48cc410d821a260a189c3ad009d0c3613c8298859f0e0416780ac861308d406043019cb251e41a642ef8e1a3dec8cb919303de4572091c16502450bb62f980ac828714540a18a6f0a2e29d216dc21713750b56225825905520abc4ca40d19796244200fc0d1055e0f92001c003003d0b36001841a839b000c0e6410580060412164c00307550b0e00194f4857b000c65442bb8006249a15cc0032ad90ade00194e6852f000c3d0428180062262132c0031129096e058839c83ab130c4b741c783aa00220cdcb9116dd000e4958003094a2504001819b085a128449b400384ca000a0cdc25b03360bf4001419b83361294495419b84ca24d44a080030502071c49b819b0a8214f429f853b052e2cdc5a388eb167d0a5e49b825b2f963a2c6b18495125d071e12d80030a8214ec0e38297166e066417c8904852f107c12d829707be114c7138661130d0a5e20f86f507c2096c001853d0a7e14ec6398b3f0a1e047c3308add130e25920e3c25b0a4e071c36197b7125e123c49541c784b6150429e853f166a315408f819915a6241409e8217038d0a066d985410a7a14fc29d841f0a5e14cc62f8c732f3633d2132c2fd04b724b412d8941094624aa12dc25b126a10b4132893684eb019c01d426584ca24b212dc92d04b624dc132c49f1255096e4968c9d126624ac12d84a31281096e2a0841f12621764693883d1152204448282f7094e000a12cc9d517120a945e1425180ca25fc658424b814a32c211dc2ef0c6a1d2211cc05b191a23ca119c2cd00b506de4948269036d06f60b08120836f25a40de413982520e0c09c934f04160e644e081b684630d1c63b422d8b9e25143e9422b87364ed44d88aae844f020c4d342258b66013a111c3811c2106d68c691810b7e45f2088c111036a418c13042218a62083e30897a4840305ec1ad4111836a3204130849320c101060208110810701040414081808202020fbc041100906ae02081aa83e7010432441f18082387a0f6c0411b99079602081f083c301043a941df808213320eec0410e8107560208548838301042a341bd808206f20d9c067273d068e1238ed6833f010414b85a6831b01040f641278fa2049a0c0c2bf0ce20474056416b8a4607f473a9319034905a6094886c82a7054cb6f416384f60a1400782c7047505760e083750bd639aa0acc62908e6172c13a87cc829b1a042c241238082020470f41218082082c27c41018036319207fc27922b903b609d812280f713ac28488891196186c44688850a4614ec3b1832d0dfe1a3c09788e92c3655b494a807b071e166c2dc86df0fb1036632689fa80c7018c647404f801e013a05ac4a3094a0982027c0b500122afc02780d905fa0be42ae8c9d0eaa03b4941864d012a1d3c43689ab1821036606c8d4b009e02d4000917b0786424c2ce91a101fe157455f80090dfa2ad436b8c9d024200ec09481008243036455a804f2342129c80940ffa1260a1414382e104f23dfc07f911b21ba163432c9586809f036412381211fa2013c17c90cf094e5e5a027c0d9048e04847e880b5157e002437e855d00fa17bc07680ff0c9a190c7af886d0332013a090c0b51a962afc06c80090dfa00ec17b82fd0252431436b855d00fa04062a9828a81ff467c12390cc81b302d412a824b01b2003c7ab8c9d01db00243aa827b1d2a0a6206cc0d90496095407f80ed001e42240cc8fc081ff327406c824b04aa02d400486fd02d2554c84882fd212e1b5c08040ed993a0364046824b04aa02d400486fd001e554c84a863f00ca03ac326804e81d7082c42440d9993a092c12a80b50002003c84a908d0c7e036413c907c81b316641e182f9212e162411182f9212e0b8484186590e4102d606c80eb1db6091c05a40eb84aa02d206cc253016b003caf540ad801e0bfa02dc0ad20321bf405a902707e6016c760900304a6407c072817319de276205ad01f193a40a431f85b30dfa193405a8fc30496036455f801d0d2203847a1827b0461036605a8fc3049632742d990290c7e1bf406c8ec0816b32742d990290c7e1bf405a8ec101c7095c06cc0e5003902d664e85b30c9a02b480c86fd007e4e7c1f78755001e18b44be89832a2a400c0068255042e0baa056c0ad1d8202d41e88bbc816b02b476080b50002406a05ac3d5015a3b0405a81b9051a3274814858f07a234ac80f95150c8603647a1802b1a1a50940708af91fb620c441d820d29ba38b42b684e10f0a1ebc3fc8441001601bc21d902101320aec1ee8511097e1dac25c92b681b302d40568ec100121694a0581b9007e036471b8da50fce381448b83a681b302b476080b5281600fc9dc80a9018102d664e902901b2409c31f8fc30496163c05a8fdb290a227406dd2a90fba153a05ac0d9204e3f0c2cd8c9d205218fc1258cbb0169036602d8fc32006091c11080ad1d823274814858f0782) (ReplayFast.packedGroup 6 0x15bc9e4873480db004453483b10da619ca035c0091d2a009c0928213007e006c09b862d12fa4abc56b868500d64e349d2898112a21aa2035c5ad039e1fd4174811a806b0abc3694027807e0024316897d1305004601a9195230a01ac0138ef90c8a019c03e91970b0e0044848804f00da521413d889d01b6436a008c0271df2019c01a806b007e4e7c55f80010d2218b41fa897d1d2a308c008406d806a4654848859b009e46143228f7b002232ec8b6406b847617d401a864c80233dec0138ef9006a46548c2864501c21bf40048001142e45e40278abf007e32743168691232e25f4a8a89831d2a387409b812502424abc8bf93a913f609e40084035804e3be401a83f322d900d60138ef9006a1fac8cb4035804e3be403385b3230a190c01a940b037200242d2803f01da03fc0008cc72a2a338c67f869d13f61b4c17582af14e258943898c82806b17d41e880271df2019c2d9918507e22afc0048357006a2fe40de8ca3069e598c2e7950900d609641048355189a01b451986c1119e2344446882d2f3a57cc0a18a27050a09ec94d877880db038415782a508be3dec5df803b1c0a4e1a035c0271df22afc1f480e105aa3dec6558b5c806b1a443a789a90c6259fc6058c26804f00d40138289232d009e035916d004e00d413d90db0bb6055c8c2406b81c64654026812a806b00d464e9196806b17d47bd8023009a1c34035917900da45b403790db006a46148488643041a10f407b406f8b1e2c52036c0e3232a09fc035c04d0e1a17d47bd828f21b609e48ae834705de01ac8c28e1d25e101ae01b804d0e1a17d47bd80231b7e45b4130858f12be223c57c806b00de01b40a48831107615b42e98cad0f0a1ebc1ed83dd013210f409882f5035e0664161428f809a1c347bd80e3232a01c409582619ef62e948b640e38b6632748cb91850c7a1bf4071412ba30a0fb48bc8ef901ca04ac7bd8c9d232e190c70e917f083e464c13082ee825709ec14490db232e190c711812a84ff0fb48bc426185ee0be4130423b8c1e465a0aec15d047639aa074c0e915c9098618f800482235cb442a8d1481d72b044ba80ea815f02bc142842d08460fb401d811082330c243d14111815a044408c97030cda120ca1b8dd905ad08fe38191c6837b003c07f410d85a202b207fc743264e1cf43148e970b4a03fca89810d28bd03fe993873d0efa1d0c0de8e970b4a32fc07f876f0ef633043148485047e1e8c9459701041205cc12e82672a1229a408e84e509b2148461085e1190906f607f8743264e1dbc3be877b0e7a330431483cb037a08fc563934b2582503ca2d81f72516082ca8484d104fe2a1c267423f9d321d0a0dec743264e1cf4314951328be512c2d2810d821a3814a07826904d618a4a8989170b0903fe993877d037a46143a1876f0c520f2c3a78e950b4a32fca07945b04d61614af0940b1df25c04072862f01fd06f63a18e970e863a5431481bd19ca4c9c39e940f04d22604a0541bd8e864c9c3b7877d198218a41e58ac72582503ca2d85a5197e05d410581730076361c317826b0b0a09e4af08f0b04a62b02095c42322fd0416671800881d7286452783231471037e0b2808303e1002e0de80ea800b402c002900500163d0406f84232011037e002900501be002c7a08401020a404421783f3202a3afc0b9900f07da1534803843f025608fc3c78e8b051e1c0c1308d6309124032147cad909d231c211fd7cb172a2b54057805514ad04ae37a8de308a6158c22a8021130e078c0f4866b1cfe37a45704105800a4014005842d1e81037e00283ab2009002e00290050756002c75f800507e64012005c005200a002c210800b01be001480290150c86107c80881ef2572190c06f800b000a401420f901103de400c011858d0e06526c1e0400b8016404c8048073100e1e94002900507da0c1c8034011883e0ee2005c005200a16cc1d44005800a327480a40058c8600147a0800b04f63f62005c00b1d7e1fac80a858f0bb617ec45492a90022404c57c92a5051a0a3c0dc8fc080231fac80a85db0b1e16cc43d864d0acd002e013800b02564052005c00505123d02002c00b1d7e037c015808d07a2001480380111fb209f480a820d006a10f47e080f789c22a22008cd0d051a0a3c9888fc0800b03dc80a810500163afc002901301ee405406f8d0d0022388c1468fc1201216941ec84d7047d041613e8fd881ef002c75f803701be00ac04683d10bea163c99a815712be10ec7168831106a15b42888785115a55ccae085fc80170014809802b011a0f4469287eb202a163c0708aed1fb2509457c8e2d041a5374418883b106a15b42ba85d50bae10f4005806d0f0a1ebc45683f109c202642fe9007201a07f43af83dd097a0a0425f84b9020900160159727106a22b41c587eb202a0f1480192e915f217f4130857101c25c9c41d87af106203dc392800506ea0b141748fee87173afc06f825707150f16b938835115a37ec1e0c2791fb10eae1d48ebf2016404c1f78067200e403c1d583c100fa40521e0c64519420d94452900910c6107c21190111e82153469c43ab87523afc033900f07de401c809900b009e002401f807d202a193455f83650c5a1a44804897d2a2a260c74a841f084604dc09092af2ff627ec13c83b887530ea432690132016039412b804d0c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3254154820106b24c1c34880d701c21ccc12e8dc1281a111c5cb42f58ffa1a42171cba705c61424448882d05ea0c841a2960317150bd65d386fd142e0b8c4aa81f912ae187c5be964516e60bd42368cf3005a57442be974885eb142444288792e5a2e8c177c57d05b71bf416d42e3974e1d7c290813d0dfa285c0fc895712aa1394016845119e623d45cb82eb07aa02dc6cf94830c422df45b283810b56099c34a807685b732e434840a78252029a16bc1950dfa285c3fe856e85ab316c57e42d198b62eba163c60b19ed08d600a8235132d0b16a84873d27e906ae01381aa81c71bf42678acf01c6315a161c82f169e13645a141f38e8e1cec0f9428f80ca25a44d3817084ff33c4676406380c63a7a13bc76d0d061f2a137d34b158e0b6a130c32106f6060e09486e881b303649dc40e79a42060c28640b38166039c483424f91a60d34008423b87ee02bc1fe41b59f0206d4780401389be549c9dd8012830b0e040c241fd83fa38e211cc4dd06c508de313840e839f04a447741cd80562bb20e4c69f0afd071e28c81cc837f137443f4035801e00d20dbc39b134906865f3831482bf0b1c18b415988162f32046c62d0d0900b60168ba902ee07240df402d839e2bfc0af8bb10a962fd40ac8b7f0342071c5d681b70dc605ec1ba94271b96118c04685f5263a0e3401641c78342073c57f815916fe057c5d8895d12b618dc3be860f0476386a0d0c15916fe073c57f8b8d037e0f2c50c860f003e4f8c54f81c7064206820acc159046e06fc1e5801f143108de1bf815916ce1bf450c82ad175a524c0eb807d110631e43124159a8fa06fc1e5815884575aec1c286a50d4226c20afc15f0dfa1cd40078c76838f073c57f8521079628642a58371261650841e3845f038d057e0af88f90c1a0f2c50c876f25fa007a0fec6a50455057e1e58a190ede073c57f854b153e08dc5c68a5527c62dfc376898b02b6234c1c2826f0b75056e3b593b7023e14840fe815f01ba056a11bc54b14aa1dbc306823b039e152c11b8b49072a321c190823884770f2c50c845f25862e6211cca9f039e2bfc08f96570cfa2dd211bc60d04671bac29696fa839f073c104821f801e363a104c6fd0e69073ea4a81c98796286400f860f001e068607f864c82b7222444387c10f92056c0e481a0838f0b8c5cc41598e6a01f4133940f03c60e04bba947f02b25eaa0dfcbad171a0ad40dbc6fd143106160c282c711cd06be00884a50009058610281ff1595055e02f8c830286054c57a8afd056a27c20a9c5250bc1050e5068b79056a2df2098c579046e2972093c3ad053104362e585848107020c72540f7ae062fda06dc1c10ba103661cd872281a75dd413389ae81032e9c5c59767261501a63ad88c90e1d014e988977708b100e6033807d001b0034033803b05160066004806502ca05840408e4a801b0fcc00c842f0c9a003c033827b00123814aa98691001a132c957401980ce01f400783ef00ce0fcc00c91c52372475c8ec8f870072107c19b91be8073475c8ec84292372471400881bf0872086401c909d007e06ccbfd8e050c5a3a7c06c40398b0e16641278039290a324444e90e30f0a1f741ee88011b9212dc21e828d1371006602d800f07de019c1f980f7037e10e400c86d709960e9c06997cb05d2014c0d98069271e021401e83e318165f3420895af024e036a029d7cb099606fc70293e711ea0d2c315810d22b20ee4029410d80b612848e391df23ba0bac369863d0646054a00cc0f7001e0fbc03383f3021a0064c089559190e5a4c0988e052a124e1c2678acf028612143c482e90465050e02d84a122bd04c69b0966515c1006600780f7003210e2086c05b0942471a00cc28b00120034044806504260064acc8e67004225a413b93db185903de20f80f7021a05dc00780670012587410985392752085c09b898d036e2f52086c3f328c1041e406821e81ef0fbc20f800f01ee0bfc076806707e6216c32681070726084c0b49553021a4d5406993e706d204c40a186d302a60c8c8b1916122aa0d948ab4153980a136460041439d1a4562098c2eb175e2e5c5c58ba7003a2dcc57e8b7d016e157a086c06507e60f1c006804f017608f2083c3f30c9a003c1f78067001223d4aa9800d185103de20f805b07de0fcc17480f705d2016c25391cc81ef129c8f291bb23ce0d948e140ed9142115433086631369038e2308c7a81b7471c033937d13f502664fd811f01d10216265869880df1384145406dadbe054c2cf406baad6048201ac2350d6d009e0f189291cfe0432006c009001a36d401a400d80120194013873f2ff6156c0068982806b009c3c0839b07de009c3c08c5b0012019439f874f0c5a3a54957806b0e7a5424a8a86fd04fa00d4216852d0e2e11fc11c86b704ce01b2035c009038e0214725403580121d3c3168e95255e1bf41f9806b078e133c01a827b0b6e0abc2f3406ba55e004439a95bd01e62102013c3ef2a2a00240328e950dfa0fcc9fa93ff004e01bc035804f0e9e3a74175874d0cc61984a8483c7002244e490b923d020e42d2013c009038e392c0928085004e301a037c3ef0012019474a806f0c5a040414c802105a209e417f406f80121bf4b2093f52a2a019474a8e9d12fa2b5c01392af28b6006c0798251080e09ec13c80ad0dee08e4036c06d099e) (q (ReplayFast.packedGroup 6 0x5a4c6bb8197056e06748c341f1993a002400782fd05f20ba411e822100ce01a403283f304ee07c455f82b72ff61214272831300590ade00482f900ca0ba418e8221001e092c01c82fd193a10b420f898d27521d4423b4277993a002400782fd05f20ba411e822104962afc534423d9b3a2c5c3c4841f29390886004800f05f2092c01c82fd0426019c64e83f309964d54633834b1c121dfc5ce40618b0e008c03040b58e7202d48fd84a7206108467928ec709363c72106c9e513d907160e282ea831b13742748a64821719fc085818d11b108065fd8323187107fe007808683f3038c52d41f1a38a415c339819d085a49020f0c9ef14ea13ac53d41cb95ea0a944fc41c581d20cd452d41a99e2a053c8184191823e00120c3cef5193a3bfc0c883ed1dde061c0088eaf00565c3441d87af150e190c23a820d1dba10f4270848b1ded064664e8eff1dea3bc40c88eef002206a477d854d038a3bb43848ef50c8617f4458886308d61194543843f08463bca0e2c1c505f600120e2c1a903773bec2508010835306447778ef1193a3bfc77a841f085a3bcc7578073087e349c42887af03523bb417d800500522a1c96641a9885a3abc42c82fd000906461e883f6830f0644213818683233bd47778ef3193a3bfc2ec864315f20bf44f141879df63bbc17e84ab0009061634e937282ff37dc9aa40e389b6038a05ac0b50e71058e4f88a150a46286a0afc38911a9056e64e839b0351002e032800a826704a435141058436010a029c1370235010e11e804300a5035e64e80a90871031e180804e818301dc5ce4093842e07c2040c1050d2101a60f181db1c0a0782003c0930102001c54e80d715fa057c0608b73018e00b433b84e90d1e12ec099832d174e2e8c0c886e100d1031e00380c102be035c57e97e1171657a40408007153a1bf450b81ff117220ac446845d17662e9a060c15f0102001c0b18ba72bce147c0ad8b8b26160c84077808102c62e9c28f80072bce035c57e80930dfa5f8434e8b8b0d22061411a8b7d018e17d4052828b04d20302052c0a50181058e0af80d715fa024c04086fd142e001c54e81ff082e2e2c3b0816316fa1b8c0c881bb064203bc34e954d0ce219fc38788d710261a444be81cb056e05fc0c341bb81021b8c049841717161d8437e8a17000e2a740ff88b9104e230438789190ce200b419f869d2a9906460408519030f238c5d1415f8102057c5c5837316fa035c57e80930dfa1a4403e856a82c7035c1088afc82bf035c57e80810dfa285c0038a9d03fe5f84016815b16e60cb4ae8942d174d056e06b8afd01260cec9b4413381021bf450b8007153a07fc3c9832d2ba204742958ba681af02040038a9d01ae0ddc1ba8b8b16fa20545b996ab045e00b206bc081000e2a7408f81950126255c4aa805b1c925adc06b8177174e579c22e861f110e2df43e4973d1746130c43b40d78126001c54e811f00b6065437e80d716fa1a44b9c807681af02040038a9d17165acc0168761032a5adc7248525023e04cc06095e88127020437e8a17000e2a740ff836f071a0e641c08b8b15fa2df43b0811f0a4a5acc0bd86e302a6070c099802d04ba1f1c19095e90d22503434e8b97016e0ada040cbaf073602045c58baf18b62bf40038a9d0dfa285c0498ba72bce4f8c0ad8b7d064208acaf44093975e024c34185828127001c54e86fd142e02045c58baf18b62bf4077802d09d2056c5d3869105ae184421a89090a362e8a040cbaf0ee60e44118802d076e0c845d78c5b15fa05dc5d38521000e2a7408f838f025e0cec5b94007800e2bf4168809306de02045d1800715fa5ed45d386fd142e1b844d981cf0059024e0038afd2f6a2e9c0408ba30a261bf450b8207041604a40498b8b01ae2ebc0af802d11da139422d867711122df446593f309e6058c5b9415f800e073c57e40d7800e0b52049c00710322bf2040c00715fa061c040852f03750206003839915f9001e37e895712aa06540498b9f01ae00b426d800716fa057c5d38521038a2e8c30f8baf1aee003c37580812e921a441cd86110a5a53f4a4e8cbd1301057e0038b7d01262e7c06b802d0d1a136c0ca81772ece064419097490276057c5d18221259d057e10080d702ee0644ba4813b064200b45c58767032a001cbb38b7d02f61bf450b81f902be2ebc3719653044304749d4420181ae00b433b8baf0ce208820c8c0d7005a05dc5c58767032a001cbb38b7d01262e7c34684db0dfa285c0fc83b3164620ac5d7882302be23c45d1415f8ee214a49cd400781262e7c06b802d0d1a1bf450b81f904022ebc0038ba7077e36e45d1832105dd001e1008baf01262e7c06b802d0d1a136c10b817717162c8c1bb83212e92215c09d8e3902be2e8c3a285ad0322001a100cd770dfa0bd206bc093173e58745d3852109b2035c1be873717162dcc9f2888910e60f3c16d8ba281af2df40498b9f2c3a2e9c26c86fd12ae25541a4861f036e2eba049c0d72c3a00b437e8a1703f2035c0bb8b8b04022ebc292867704ee024c5d1427786ee1d84370891d0cbe2b6a100d54b01af0b8c5d78ba701ae1394016834904ed035e1718baf1aee2e9c29086fd032a003c13b80d72e920bd404040d785c62ebc0078ba71aee2e2c29093e5110e1f2444288531026065437e8a1703fa4b745be9767057e) (ReplayFast.packedGroup 6 0x271c0fb81f5001a03b6145825d01d900361e88025001a00c6735803081db1b344fd86d3022a054c08182b1147d037e36b82fd019f01440b940bf883235fa04ac68f0501024e2d4805a811b19dc4334079ae1a223c757406184a62a92018c03100c20bf46184061845a216c00340318062173c64b80338dfa320a018c2fd001e1b5a011c00d05ee327401182fd00f208fc8e64023a3960bf403c400d808a0094215800d248a10b420f8fa5245a01cc7d280511e4600cc0aa82f123150036022802505ee0bf40068023085a107c049870500c1008e21582fd00a20232006c42b001a008c17e950b07da46dc382921a8047493c1f69218801b10ac0069245249e0fcc216841f1e4648b401182fd24a5008e7d280232396003c8c5815515a21ad43cd8799101e1ea419c83771af10036215803105fa023400683f32a0900c6216841f012a00c48de870505fa48ba04acf850e0a0bf47d34031883e10b417e82f100e6008c02683d5012a02fc0188ad0817f47143829246812b456438281b480c33e9c030922e81273e1403091bc80f3324c1c1407787e61b5a023c63f000d00960128045001e011c1f9807905fa0bdc17380af01e201dc9b9804b06820c3c12f4077808e0fcc05780f100f203fc64e80d900ee320c046825323163a048ac408d9e463954783404780a20232012c045008e01440078025011b023412982551e41023677a82572311015e03681730ca10096007805100f2169401282e901fe4ee401bc6c50cfe067c0f58cc2804b014405780f100fa02bc007805100f21694146808d05c209e4683802504a63b1c79284a71e3d009686980051dea462c8bb90d91ef2446401283c3006e03f402b408d815a0a2c13596710dce094c1084077929e08bc9dc4047808a011c007805100f24c441fe404780a2003c03c807726e6135c1a0808d008e4ee44808173179604ac1e58625048a1512023c00f26e6510c023805114a61a7417480af01e21dd412f408d80a2003c03c807726e60d0426b9443008e16940468a5305d202bc078825f1326397a046c25300a2003c03c93b9120205cc78f83cb1782045a03ccb1104a6068a03bc00f00a20a1c142827905f20b841c680f104be2334a308ca300960c64a30800f00a205cc3ba83ed11a645dc86c8ef5211e2a1c27840718dfa097a037c31b1c1a026ca4e8cd280af01c43c68e18808b01dc03c81bd00ae000461d8c9d23f201e402b80770b461bf4022821b29fe5034319826b033e09e40f2836d23f60b4c8d4404580ee015c64e80790dfa01141f5808d01262a2417b803b00dd024e08089a9039226fa046c00f00ae000478a91f52062054403c86fd22d2024c0b9825326ba3e32022c05700023c5403c83e7009202548528249001e327403c89a90202015c03b85a3008a243c39f827b04f2028418680ec80f301e4007916880f3015c03b83f11e2a168c37e832104a6021c2e8869123ea338c0aa872c80ef51848fb8c9d00f2015c000800704ae3c5202bc057193a01dc8fb946100f2001c12b8255044a3c54333916880ef0fdc02b86fd00ee2afc3484077801e45a402b83f7037242941238c9d19460024a2588f90dfa47d4a84966304b238fc06787e080af003ca8a91e90dfa45a40498f8d011a3c5401b825301ba015c17b82e7235201dc1d88a0f1b1e31dc57b405781263e3478a80dd264645a4129828d0dfa40c40d4805713b21e546da89cb255202fc4f890e907ae386414391f8811b037c0499515157e02fc071808c817f09f405f827904d2099c05080eda352243473540e38012038c44f80ec81bf00240499169048e095485291f7007e502c64e803501da10dc74a80de812745a437e828904f600ec049814d04aa03b48fb414d81da518403c800681db002470280e38532330c9da940a81271bf401d9169050a46a41d8827b198a0a2478a81a904a62a4c4e98183281e4abc66180070e7e1d1c378807901b633a4735408da8c2001c3f580788117252ca87933880cf1b4c16f82ea80a30fcc0078c9d00ce01443268abf001201940458e05189618b46618690811709d43f640518012006404683f3001e014413e864d0dfa1b5c13c9553011601941f78e050426038ca8a819d08a90236032800f1c0a084c13c824b2aa600e41f9954b2752024c10b813b04d209b40f681968117310c39a4051801e0fcc1f780670012019417e82f905d201a4109803904960884045827b28c22afc04680ed01c61a4413582690182382c0a689690d025fe474e80510b6e29a4161801081c71b4c1758a5b009e0cc456b80e3002103b6a8a80ed033b39e4201408d801e2afc17c824b05d20194aa58093011a342c0cbc04f1cd5022e1108009001e0be4125803900ce0bf403482e900ca32741f783f3063a08f40cb808b157e29a400882b70339022e55f8197193a002400782fd05f20ba411e82210426019c034806507de0fcc0f8842d083e0adc076898d011600449d4802101d61214176846308be5a4c4208c6c83e3065c64e8009001e0bf417c82e9047a019418e8221049600e4033806907de0fccbfd819d0022086424284230a420eb4219419daff611dcb498681293a3a7ca8481f8832f002417c806505d20c74110800f049600e417e8c9d07de0fcc0f88011231245dc88c918b21b200142c385990bb60d4424391831ac6))) (q (ReplayFast.packedGroup 6 0xcc16184cb001219c40088061000e1d74b0c814f096a006c1bc40858126009c4d48085181503760139354807300e40818047139903661138006819f14bcbd3409785ea00cc0038143084a4a1c113400d804e398404b800102e600341ff4097804e39841fa800d019d024e01386d680370c2400d8e7a804f3984117809304d609ec13e82791336009c2d2819f01b200d4aa68033271a4a2c4e28119039e025c0088283053a094c06e82ee8233398401385a5012600d494589c50c024e34bf7826b1336067caa6827d01b209e4133825d1cc208bc17a8037023205cc0ba811d03ea08dc084825303e213640084119845e39841618e4904fd009e049826b137e024c13c827d04f6099c134825d045e39842bd867f1a5a37a414f81e9019626640138e4b05ea047400c803702ae092446390888127024c17c82e1023237a414d41198b9a046434b81eb1bd24aba08cc97d19861e8c34e81ea81273274147828b0532024c4be8da50231024e1478299193a0a2c39185cd01c65034117867f059e02b40578b391d520b2c5448601138a06b463180930356057214cc29912ee07a4013428f85ee00bc64e828a84e30c440ee41f184e2053415881f084e30abc1598c40846f00cc0038143084a1784113c245056a2bd2085c151054a2a8a05ac025161d020605a82e9016a003c0048e05004a02040c793b91d3a155a040c009004a02049f3940b021502d61f980b483ff08bc5874075a0b601d400241658e86183c0ff808700ca0fc40b28de72a1213b4147822704e217b20ffc60f02e60fc42064125846e07fc092800f02e508de0ff812528c20fc49c3800f1c09049609281ff801207fa092c62707c6049411b41d59306006c0ea410982120b8c6f843398476304c68a8c0e81af1bf406b40998dfa02620f0c6fd03c1072e37e81ca80af1bf402b40678dfa019a0e2c6fd0389030637e80c081031bf404040698dfa01a20b1c6fd02c5050e37e814282af1bf40ab42598dfa096202fc6fd00bd0c9e37e849c803b1bf400e43258dfa1072191c6fd07750c7e37e8c6082131bf4084431d8dfa1f8218cc6fd0c250c5e37e8a84862b1bf455d43138dfa141a187c6fd0da5068637e81a0861b1bf439643078dfa30f204fc6fd013d03a637e80e886031bf45f242ff8dfa2bda17ac6fd17390bc637e83e883271bf40c940eb8dfa03aa177c6fd064d0bb637e85c880971bf402541178dfa045a175c6fd0c5d0b8e37e832485bf1bf45f142db8dfa336216bc6fd0b690b5637e8c8885a71bf417540f98dfa03e2168c6fd17f90b0e37e865085831bf416042b78dfa254a150c6fd2c6d0a1e37e89ea85031bf450f42778dfa23fa13ac6fd11f909b637e88f684bf1bf450942578dfa2822125c6fd1415091637e89f0847f1bf4507423d8dfa28fa11dc6fd147508b637e8a0c84431bf44ef421b8dfa27ca10cc6fd1439085e37e8a2e842b1bf451042118dfa28a2106c6fd1421080637e8a4483f31bf44f741f78dfa133a0f8c6fd14c507b637e8a7083cb1bf452641dd8dfa28520e4c6fd13b106f637e8a24836f1bf44ed41b58dfa28b20d4c6fd13d1068e37e89dc833b1bf44f641978dfa286a0c6c6fd1461061637e89f882ff1bf450141678dfa275a0aac6fd146d054e37e8a2a82a31bf44f0414d8dfa291a09fc6fd149d04ae37e8a50822b1bf44f341138dfa2922081c03704ae00e2078c6770bc903b65c9805ba7720a82025c18d041900de08185f5001e021c02d811301da3bb400388c72772325c0258037015a00bc078891f0516293401a8323146d00de02585a5006d03b6007811328c203b2089cf070c86040a025c1850095016e17382e91e26016c2538f0a8207327478840fd883e3bca01cd4610206327401c800f01f9040e0818c9d23c5040e5de85f5001e518407ec85b01db171c003407784020cac1988bea80db0e6412580088077598c004402580ee00ec036802507a202d203bc1ff28c2003c17e80ed0206002410982e917f202a44b485cf00ca0bb4010406d80da51841f9803b02060f2c00780fc80db01dca30800f00760f2c0818c8701fe01b4004821301da02c4022827b0226016c25291c48227183cbd1836b17f239aa03bc0450076040ca30860f1d1e01dc13d800f1aba3a241d88c1f1cbe02c40168e6b06ce044c33b8b8e81fb321c07f806c807703f41e5803a82075184142807681fb518403bc00f00ed01b60b9806d167901de04380510c1e10dc07e8077001103f602880b501db183c00797a301fe0bf417c828b03fe014400482e9086e084c1b4959881bf00d466140d78b4a00240349449007e502c316897d06a5029e371816e81070e04557407d8c2e4b22020d40d006a53fa01ec5230ad21422018cef1087e3bca006c2fd007a05940b3811d041608540ed81d703ea0034c0186fd0dae37a42e683ed193a1c7c22c812504760b9c17b8c5301da0f440118025006100f61a480cf007a010203bc065010500f603b803d0b9a0fcc56393151322104c20a81dd133626fc6058c030da901de006804107e6035c4c8404185fa1b5a01ec2e7069201dc33183430dfa05c40b98e05007a0104172837d02fe04fc3484077869201dc0b9400d8692037c1f683f3158e05cc20f8455085a04749a586fd0b9e01f4b0e80a705ce0bf409281b705ee4f9c6f4834b18a6) (q (ReplayFast.packedGroup 6 0xa941568007190e0aa400681251706009c012816508be0964b3181e7049d009e00d801f054a0ab400384d70c4a006c00f82a9003a0a941568007190e04945c180b519c2117c12c401f80360074006801f007a00b4136803b075e4d046438d8f2aa60ed4013809f000e2e4c122830d03b201ec02d831e80772c3c307803d003e00340218009000200ec0dc8ca3063a512c07580108087021c587403d80360074151803d00e2010c068812a808700f4038801b0546003409f801d008601b40c18151003a01b4130801109d651ec12c404380360a8c006803d027e1d6c021805904b2139400d82a3007a01c40928201001a04fc3ad804300b209640e58509110a1fcc008824701d60a4c52f825d01f2020c34680850475016601e807100360a8c006813f003e16cc01d8e5d01f2024c114826f0319010e00d82a3007a003409f8071003e054408b801109c6059407c403d80360a9c00e800d2682321caa982d705a20a1c19a8010803f0074006801f007a00b416d8c87027d00f601e86fb003e006c00e804304da518411f800726820edc6c79553076a027c39e873b048a0c340ec891300f6221418f88132d720c6c18a82ff057e2312021c03d0eb6006c00e82a700864d046438d8f2aa607b40bf819300120b441438913020622241ba8925047a20540aa4043a8c201c201ec01f003a009c01e8071058e04aa01ecc8730160b7a013c19718ee08fa00fc3af28c22c3a00dc02728c2003400f81b500360074013800f190e08541988011007a05940de403d803a009c0078c87001a007c0da84e3012606da00fc027003a00f400d801f055e009c0928bbf08be009200fc0270c1e193400d82af003a010c9a0802700b216cc00d82af003a010c9a08027001a007c5fc83270eb656fc06e81a080b3598c5514043804e006c00e800d04b223e45fc94952926321c0048aa917be2c240eb803706ea2ee433e8c79048204340634027803600745879341004e2f6c1084027803a2c3c9a0800d05ae006c23c802705662aac02a805906462ed422f8757179e010c112405980362c3c03f801d08f20024013801b05662aac02a8037161e0cec40a8d8f17760dd4553402788f2003416b8b0f0036054c0db8059043231d400d800d05ae054c23c81b700b20864587802700ff0e7c16f40598b7a1d5c12488e8804f086c23c81b70406003416b84eb00360cd40a985bd0eca2c3c48985231112221418b892510261cc43468219037a0cec40a92dd05020afc0bd837506b5006e00d8b6304ae0074006802d004e00f400384631b6a0c34acb8885102601045f8833b073e20541db8d8f076a0c1c18a873d15de0764371817b06ea53941ad4041ab2e2224465880909d61d94196812f061601640c083c8807b003c643402780362d8c12b8b0f007a02d200dc257001a00b400e9341161e2d743078767040a598c3268a8d195e16cc01280e51562037400d401d814600741c68b0f004e2d8c5ae8257001a00b41b79663151a009407280dd05b9009e051801d071a0e6c02082b7161e24fc49e825700fe009ca41803d88be04945af401d871a009c03f803d003a0aa41cd832680ff028c1c6839900fd009e1c680a30702009a01ec0a3003a0ab400382a9007a23e44a48947012e0964a41845f024a2e0a04bc0a3003a0ab40039663007b0e340bd86e3003a0034051802d05520dbc0658a92803b0034051802d06de0e341cc8381073601fc11f802700821d9c371801d03ba00f405281c9022e13ac178403d83f61d9c442882511ae00f4b67401d81460e641c6807f047e00340168767073601041c0802706de007404b80a5801a00b44098085253e1a1c34782bf1b3a092a00ec0a3071a2c3c3078679041a02f431082b7003a16cc1cc807f0702009c0bd839b00821b8c11f81fb001a00b43b3836f0392045c18082bb105220ac412824b11964b6404297dd025a1a1c00d82d9262216944bc40a3871a003403882b70c1e0e641c0839b01460294157801f160e0c9c5db875b01a6096432680dd0b66598c0d095bf021503763bd860f001a1934bd196630c9e07043118c5902ca4c440a3834c81a725b44b5948308be04945df40a581460e6c1c0839906de003410d8215042e0a040da83312c06209c46080a681470e6c1c0839906de003415182a5064e072c11d813f0eb6029407c868d014502961cc82a303960e04152823b02f60e6c19386e3001a04fc1b780a50216032e3ad80f0814b0a8c00682a5027e0e6c193875b070208ec1cc81cb06de029c46b80850d1e5f7c0c640a3810a025e46b80a68127137cb318258810b1b8c1d2881304ca0a441ae407f95de2bd4154824480832e3c5b482a9032d009e5bc8b5b055208b200dc1a704bd003673081ff001e006c0498027010a01fc006804f00822b9c9f6407f8cfe0b9403f8179026203cc487400d9cc2021434e80930cfe25f411a81d501ba009c28285dd045e00341618c67001251fc13f82f505da028c05284e71b0d021606e80930cfe25f4117802718ce006c3388e6125160464080804f12ee3a7406987590eee097406580970732393cab5401b810a0034004802707f60f4400d411989961b646b9826b1335006e64e80270996037400d87770a0a2c2c423401b9cc208bc00682c30036139c0848271174d006e006822f0632024c730802718ce) (ReplayFast.packedGroup 6 0x102c73289c90a5a36640c588eb2b5d008600c8020806f237443e97e7119618f435c4031802e0a2a014c00d2656006a00cc01905e600c417e8028806300641798c9d00a21aac03382f905fa00dc018821301764efc09d945f1c1600d440684151506014c03780991ac500c60d98030806f006417980370011019e174801880a300641748abf00a1012602483290125014600c82f9002e0bcc64e800900a202ec9f393bf276a03cca2f81070d0a0264a4e405180a20d84006801905f20bcc17e8069002e014464e802d009e0a2c1f88081018e3a7c6ff806680330064028800f00d2002409a801b006e4ed406f87da80330064147410187323a9a07fc2b5000d00de6da805900363a5464e800d00ca03fc093825112d2392c12e8267007e4ea4080874f29fe00a407580a5090a019c1598037073626ac5e34029809a00a2080c06500363a5407f8e4b12d24ea46da8001009a2b5cbf7802900b2327400680eb014a121415982b5036256f207fc10104d20eb207cc00715f6118c12240998d02109c38e871901fe0e5a002c0f90132001207fc7170e2a03fc20f81df07e903fe34180da805700ac0f840fd80560ce2076c02b01d90266015809880af00ac02b40678056019a07cc02b0389001e015800681e300ac0a140ef8056058206dc02b01b503a601585d081cb00ac9dc403d805600f2019c02b0065038e015830481c300ac08440dd80560c3a06cc02b1969035e0158c3a81a700ac07440d1805603ba063c02b031d03160158bd280b300ac02c40c380560b0a060c02b172502f601595fa815f00ac60840a9805659a2053c02b2b9d02960158840814700ac3c040a180560a1a04fc02b0479025e0158bc4812b00ac61b409380562ba2044c02b03c9021e0158b2c810b00ac5f740838056313a03cc02b189101d60158c1280e700ac55b405b80563112024c02b1811011e015899e808b00ac4d0403980562b2a017c02b188100760158c50802f02c40158285008a003400b801d04f60a24017801b05e60ba414c8cb51356341c95780690071011601580170152007413d8285051200bc174801b001a0bcc14c8cb51c4a1a14683865d007225bc9c64017803a09ec142801705d200ac00d82f3198a030200bc0a9003a09ec1428289005e003400d82f305d226acc058b4d255e00fc00b81e303b607a408d80471312011496e806f0a5a5eda023c2f300d1011601588d303220b0a00ec02b001a006c02280b1003a09ec142802f001e32d466282c300b200fc08f8074808b00ac058827b050a0a24017800d0036003c6da80ad053232d402296470c6225f416782cb05ea4a2c9c68038808b2d349578137028100fe01f80438056010c59682af02fd010e15982b1030900fe01580d8803b02c4015802f05120a1413d803f0036010c022803d051a011c17a91e721ca190c0038049003a46d4213894d2385012602880af0205011e00d82cf03123352022c2850b05010e015805904f6006ca06800d050a0a2403382d3061e042415782b1016213940bf83030a4200cc9858bc712b20dc411e403f8036003c66240379c264c747374031818a030a014c1af005100ae007801b01fe5182014c029004200ac00d800101c60fd2015c04504f600ac64e8f7701c209e48a984370112002400d806512d2010caa994ff04ce0284175402b807e06cc00d800104d20a544b4812301ae0fd2014c05100433bd40108083005206ea010c021006200ac0024021993a00840148439006e09ec76e4037993a3bfc0148efb006e0084779805b1dfa161c38482ab05d23b8a018cc9d005200840178438804300dc0148efb00423bbc64e8eff08463abc0188efd0c7a01ca018c0291df6016c008849f1e0100ae7808029095a3bea014c0211dde327477f802b085a016c7578efd0b0e18f401880050052011c01b819910ea03f2023c2f9005500c6015803105f600da018c0211dde00ac02d8efd085a3abc64e80491dfd00ae0108eef00563c04017841f00620bdc01b40319de63abc0108eef193a3bfc2c680490e0a3bf468783ed006100ae015800500423bbc64e8eff1e0216347578029083e3bcc54386431b1100ae010842d1ddd00860108c9d1dfd00860158021010d00ae017808680430bdc01b858f00f220d445680870042021497482fd1e010086043858f07a217d403c8835115a00ac0238f01102217647798089174212a40878efb004212040a284e0808f016c023408787a2024a023c0871dfa013c0234093835e3bba015ceef1d5e3b742c7802b1c321fbc41c80788057024c780805b1dfa3abc76e8eef005618fc0e6402b9dba3abc77785db00560ab457c40939dba02540498004812b12bc777409385ce0bdc7718263006d021631b863f1dfa00349dc408385ee0012039ca8703dd01262c3863d00a2107c779833700e64bbc77888a9116222ac41e87ad0f0e349c42c843d000a0b9c0248ed3044a5212024c0490b5e4fb496e824280ff002401b403b8eb61a3411c803b11ba5f9c437863901e901ee39e9350803f007c08940138eca004a038c2e304e101b61ba80a680d71bb40af405b801e061a00ac015197901660068208808704a4035403d801a0c9201dc75b038d009e058843a804b0e8c04a401f88de053200ec19b0f15006e007801b003e0a9415680070c1e193400e801b003e)))) (q (q (ReplayFast.packedGroup 6 0x1da400c89cb030a1394ae188de807700ac231800301ba3274bc4833d03ee00ea02fc02b08c604fc00180dd193a0c8408b80eb2f12053426f803b827603b4ade402b80060096070800a8013018c0ed80c9019a392c0b840039d16002c001800900b60094bda93f52c3a1cf439d8083007600ac017403b810e007437084db0e16215c43e80af10e638e41e7808480575ed40438e8b003a016c370808926a211b4b81972d10f2235c152806d02de025c03a836f11a900960018e8b003a002402d86e10112002c077803900aa00945d987d7010e07640be81bf005e1b0c5fb80f7012a11b405b972d11020af404d8084804b000c044800b0072015407780091d16029c00e805b0dc2020c01b867709d2093cbda92d1010e11b408f87c48013149cbfd97cb00060224005803900aa00240418e8b003a13a4bda8f290a4a01a2001c08b0016000c3618d3b004a5ed4b0e93f50e7e0acc3ae814d022604fc0c2868d09b601bc2de867701e90096005808b00061b0c69d805905661aac139814d022600ec03e40238566002a001ce8b00165ed464e8003001a0164159802b004600f426d97fb2b7a149c0638685003e11fc92d400380b2002c00180250a4e5fec02f40258566044a001d7b50116000c592802517d601dcb96846d2d562b1403d93f480ef2fac34786ab001601dc2de808b0eba21f446586770d750096001808b2f6a2c9428e817d25a211b4a04887911ae13bc4e8806d011a303c1b78c0c8007022c37084ef0eba002c30c82b30006208c012818d25a21a9cb818d9d00bd000ebda818501161b8400585bd0d561d74b96846d25a2063407583a30d1e000c24682cc81173a2c160406f88de136c43788792e6613dc1ea840108a500ee33b803a806f022400e808301de19dc01b4069830a0acc043405f8016030c19a84e90087003c0084037801602240688039003a00bc02a835e804700f43b1805f0566010c01580c3022e4f32005c00b17125ed457a800b17123a2c5c78059047e001c0118b87006e01a45c1808b170a02ac2748a93058a4fd409e83d50e7a01bc26940ab993a002c5c4800700b21aac7458b8f0cee00dc9238e2501d256f2045c00700462e1c0058b89006e01a45c186191d162e3c02c87630d1a136c728968480d3002c5c480b51d162e3c370806900b2037c361845707aa2e14200846f09b6074201bc05900162e247458b8f0cee008c5c380070ec608fc2308b830d862e1434692d509b600da011c00b17123274293802307a2005c21d402380162e2429397fb1526001c11f8d3b170611840348e8b171e008c08f905880d3002c5c48e8b171e01a42928af480d3002c5c48e8b171e02c428c8101170d002e00580690a3e2e3a034c00b0a42316c57a400b81562bd462d80ab15ea001c11f9339111221cc2318059001610040458b8300d204a454980bf01bd01a611f8007001610040458b83171e02ac57a9339110a21e4444887300d20dbc2318059019e037c5c383df01f5002e5c780ab15ea001c11f9339110a21e4444887300d20dbc02c80e7170e03cc058956b01aa002c09980fb81422e12079c0ab15ea04a406ac0ab15ea02c402c8a9309d60354003823f193a081c3b186772cde12d2073c0ab15ea3274058852f087103560558af5023a0354549806906de02c407340d581562bd4003823f26722224439805901e602fc06a40f381562bd4003823f08c6081c02c8763170602dc30c8d9f07aa035602c84eb023a01a41b7800704b65e9c5c7852f170e19dc01d84bb170a37645b640ab800e08fc99c888910d601a41b78c9d08c6081c02c8763032a02ac73580d5170e1bac028852d1706527439384e5016e18640458d9f0ce21a0420083d52c423664a84846d1526047c25940d58036001c11f9339110a21e40558b792cce11b4a2884010dca0e84231820700b21d8c22b8b8309ca239405b86191b3e21a4b588b8507aa1b7205fc3d507be131a055c06906de3274055803080bb035414b814b01f60172034c069193a08fc02c803101562de405f8c5b171e1b8c4d940bf80d2327401880ab16f2001c11f8af502f61484a13801919f102ae133801a80d30e04003823f08c6081c02c894916f20e6c1cc8b8f15ea02ac73a8885110e1f2446082ad00d101be236811080d3148c2fb8069017e01bc0b540dfaa2a02d2069c05b005e332403a40bbafa62a52050c68d09b6158203ec0d300fa05dc0d4407d8176045407981f9014202640c980df044251f440a81b703460e9430d822f033a139403e40df81e607e405d81150dc202640b38193071a0dd4b8e80de81e702640b380a11d1608c40d4819d11be139444488cb0392014c1cf81a281bf325c0ce40bb8176006a056ce75110e23043e488851026148c3718375253e070c9a982bf023a19c41c680ac80a314b464e94fb00a102ee05d81f90dd614b49a180d382a2028415881c8817702ec0d4809902ce149c10e97cb02a2034c08b960281a7209440980bb0352149c04c8167197208841ae825d199502ee2a580bb2872034a05dc0c30132059c73a8887118251f4110809902ce01b4117819c8133087c06140938a5e23aa040c68d09b659e203ec68f0b8901be3458689259101a64098769034a1b8c94f8da905720dd498e867526a6196403e4067870e099c01840538d1e0cac2de8df280a3) (q (ReplayFast.packedGroup 5 0x2400080d1056a045a004c3210252082c01089ad04a1000e02c84eb018500060068003004a004c0048003193a002c3b480010292080caf1961f11122214465881300b216f419a82b312361afc153952b0d82063433b8215029a1cc4095839b18b600c43fe818504ba08ec0b682bf001e4b72000c0590186008c000851f0a4204ac62d81848003004c00f82010c32139413a8277001616f43b480090aa22224442888b10e621ac465885310f222dc0298647031a0004277801d029a1a344c78671007600f200ec8530c32376496883d508da112422181d301721764204883d109622a400e82c90bee1a243458576803b17642ff93670b1a12c2000c01b0026080430c800b0b7a044c015814d1bb24b441ea800108da5c0c00e96672e5a03f4035812a8057113c3a580a104760c84115812a803f139400480df005602d41ea814d2872044c00f85130981008e011801280570f7c06f40218642272a00ec1390309004e0018083015201e404480090016004c043802b005e007401b80c5007201540078020806f147c094820b026604f4026806502e2048419080b306de357a017c01318b6021a015c013010e316c041802f0d1a004c043800300f20224103801d006e36e4094820b064252e405240138006020c0548045008e01e4004800b005600bc00980a50086007470d83bf00ea26f402d4043801600240018079010602a40158013014a0c84017868d0a420224103822b01a609549398671007714b41074013805e1a3401d8521011213942ac8889119620241038013010219c400e820f00860934aa1808503fa14b40694043811213942ac88891196020400e887300420cf404283cf0a5a016a01dc089018a017a015c009000601e40418521011213942ac888510f2214c409802b064202943d8964512024b74bc48dd925a201d414682bf012a0f542369667016e111422487331b8205b2015c083000601e42728042801300ac01d80870006020c054807901120374005800900a2017ea77803880a3000c03c800b09ca237c44488cb00a2016c02f8085013a0414112405faf124ed402f802e80a3000c03c8089040e002c0ac8051003a08941ce40098056000c04180dd06420344052813b276a002202fc8df110a261c037403b800600ac04180dd01620e6401d832102d2034201dc00300f2022410384e518b60074b178889119657440408085005e0f7c049800f167500ae02f800b0056118c09f85bd0006037401d831900fa0e7409580510226144c6a888ed0e621a34347888518b605340c68879030a0f7c68f846d080900ee02f800b0056118c09f85bd00760634347800f08c6) (ReplayFast.packedGroup 4 0x2dec6fa817b06ea032a005c38d001e00c401a8d1c800b000c9a0838d00070034014800b004a000401683330006001c64e85330162008c21d4003800a00040148007001a004c0388003022e0bc2002cc9d000200a4003800d0036004c03880030012003c03392830626001428880268053316c007802880572bec07c804115e100a60038029048a0ad40154029805231dc012800127c6006c3fe80f0805731dc00040299d16056c0148c771c2900a6745815b14aa0042012c0291536001c061809914fa01f400d947d1522009423180ad15420e84015802d193a08cc1cf8a99151e3324372868f152e21a405d402b845e030a014c0292682030a014c38d01850096103820300f9008e00780052505008664b802c803f003400c80d7000b001400680d90035001613c800d003e005c011800f18ee0fb41f980211d1605cc02b801b2a2a0012011c01f01ca003c1f9802302e6002c68e801a8047327400b80c1003e039400782e70042554c1db83b51a3a5adc39d8dd48043003c17380e301d2168407283f3004230fc469824f150e012a010c00f07e62b1c014401f993a005c0078c5b1b1e5ed405183f313960fb406d8009018e1d140f98011150e150c0f0852f0cad00760248335065601ca009c2af01fd002e000803f00b200ccb5980c28013))) (q (ReplayFast.packedGroup 3 0x4c1588371013d000e00d8003000a32740054005800608bc012802d000e0014001838d043e00aa003c0290042008c1b78005032e001c5d58463193a000c012801b045e00c4016826900822ddc19d83b7002a1cf44c04023805200140ca8003084a0e34014802100462e040bd83a1000e065c0028bab08c61da44b08963004a0a8499c942712422214047809100ba01fa011c00328fa006a010c025000a008c014819502c60774003875d0542000c27393b7023e221c3e481c3045a0dfc40a824b2d560082011c025000a0a8464e80030052001c006801b005a51f40118463015a12ec0058b6a8047006ca3e800d005a) (q (ReplayFast.packedGroup 2 0x1415982d500c20042004cdb50001001600e80bd002100060068013000a000c000832f01850016009832100120012009c00f0022004c02c84e90185004e00c800f1396003c002c01902e60bf40008017193a0bdc02c803f1a260dc4009800501e1004e111801a801700d400d4007998a006a002c001007e) (ReplayFast.packedGroup 1 0x3e0064000822f0012000c02780090006000400783bd071a001c1da83b70016076439e928b09aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39301 : (runProg 6 (evenMask 217) (s39301,get4 s39301 0) p39301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h86 h88 h90 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,Z7106,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4764,Z7757,(R u15 Z764 15)⟩,⟨Z1871,Z5640,Z1871,Z1871⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6552 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R Z7302 u108 108),(R u65 Z232 65)⟩,⟨(R u86 Z1111 86),Z4908,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2131 u106 106),Z5860,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z2998 90),(R Z6676 u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z420 1),Z4008,(R Z7474 u108 108),(R u1 Z420 1)⟩,⟨Z1341,(R Z5072 u84 84),Z1341,Z1341⟩,⟨Z2329,(R Z6083 u108 108),Z2329,Z2329⟩,⟨Z3186,Z6828,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z645 79),Z4448,Z7666,(R u79 Z645 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5257 u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2535 113),Z6308,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3316,Z6981,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3604,Z7122,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4802,(R Z7787 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),Z5696,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),Z6588,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3795,Z7352,(R u86 Z276 86)⟩,⟨Z1181,(R Z4936 u84 84),Z1181,Z1181⟩,⟨(R u42 Z2149 42),Z5970,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3057 127),Z6703,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4100,Z7582,(R Z480 u26 26)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨(R u42 Z2361 42),Z6112,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3225,(R Z6866 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z693,Z4543,Z7686,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5301 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6410,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3363,(R Z7018 u104 104),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R Z7138 u104 104),(R u65 Z118 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4847,(R (R Z7823 u104 104) u108 108),(R (R Z966 u81 81) u84 84)⟩,⟨Z1984,Z5740,Z1984,Z1984⟩,⟨Z2873,Z6619,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z7387,(R u79 Z331 79)⟩,⟨(R Z1256 u26 26),Z5000,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2210,Z6018,Z2210,Z2210⟩,⟨Z3096,Z6737,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z551 79),(R Z4196 u84 84),Z7622,(R u79 Z551 79)⟩,⟨Z1427,Z5180,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6143 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),Z6889,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z723,Z4692,Z7709,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5458,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6474 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3434,Z7056,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3691,(R Z7158 u108 108),(R Z167 u36 36)⟩,⟨(R Z1045 u22 22),Z4890,(R Z7843 u108 108),(R Z1045 u22 22)⟩,⟨Z2040,Z5829,Z2040,Z2040⟩,⟨(R u113 Z2946 113),(R Z6646 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3879,Z7434,(R u24 Z369 24)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5045,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2249,Z6059,Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z6789,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z593,(R Z4249 u84 84),Z7640,Z593⟩,⟨Z1491,(R Z5216 u84 84),Z1491,Z1491⟩,⟨(R Z2503 u108 108),Z6234,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),Z6930,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4740,Z7729,(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),Z5506,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2727 113),Z6522,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3501,(R Z7075 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z7110,(R u1 Z7 1)⟩,⟨(R u15 Z768 15),(R Z4769 u84 84),(R Z7761 u108 108),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z5650,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6559,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z7332,(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4919,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u42 Z2137 42),Z5865,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3019 63),(R Z6682 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4036,(R Z7481 u108 108),(R u65 Z434 65)⟩,⟨Z1350,Z5098,Z1350,Z1350⟩,⟨Z2343,Z6089,Z2343,Z2343⟩,⟨Z3197,Z6833,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4472,(R Z7670 u104 104),(R u79 Z656 79)⟩,⟨(R u86 Z1535 86),(R Z5264 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2543 49),(R Z6322 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3322,Z6989,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7126,(R u1 Z40 1)⟩,⟨Z922,Z4809,(R (R Z7798 u104 104) u108 108),Z922⟩,⟨(R u102 Z1960 102),Z5704,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2841 127),Z6596,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3810,(R Z7357 u108 108),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u24 Z1190 24),Z4962,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u42 Z2153 42),Z5990,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3068,Z6711,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z497 90),Z4116,Z7594,(R u90 Z497 90)⟩,⟨Z1402,Z5143,Z1402,Z1402⟩,⟨Z2377,Z6123,Z2377,Z2377⟩,⟨Z3229,(R Z6874 u108 108),Z3229,Z3229⟩⟩,⟨⟨Z704,Z4628,(R Z7690 u104 104),Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5308 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6430 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R Z7022 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,Z7144,(R u65 Z130 65)⟩,⟨(R u24 Z976 24),Z4854,(R Z7827 u104 104),(R u24 Z976 24)⟩,⟨Z2002,Z5747,Z2002,Z2002⟩,⟨(R Z2906 u104 104),Z6627,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3859,(R Z7391 u108 108),(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),Z5008,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,Z6024,Z2229,Z2229⟩,⟨Z3108,(R Z6743 u108 108),Z3108,Z3108⟩⟩,⟨⟨Z565,(R Z4211 u84 84),(R Z7626 u108 108),Z565⟩,⟨(R u90 Z1436 90),Z5184,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6150 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6894 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4716,(R Z7715 u104 104),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5463,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6490,Z2678,Z2678⟩,⟨Z3452,(R Z7061 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3708,(R Z7163 u108 108),(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 Z1052 86),Z4894,(R Z7847 u108 108),(R u86 Z1052 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5833,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),(R Z6652 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,Z3883,(R Z7446 u104 104),Z380⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5054,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u42 Z2258 42),Z6064,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3152 127),Z6814,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z605,Z4324,(R Z7645 u104 104),Z605⟩,⟨Z1496,(R Z5221 u84 84),Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6256,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z6941 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4747,(R Z7734 u104 104),(R u79 Z751 79)⟩,⟨Z1809,Z5597,Z1809,Z1809⟩,⟨(R u113 Z2738 113),Z6534,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3519,Z7079,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3587,Z7114,(R u1 Z14 1)⟩,⟨(R u79 Z788 79),(R Z4776 u84 84),Z7766,(R u79 Z788 79)⟩,⟨(R u102 Z1905 102),Z5659,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6566,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨Z258,Z3764,(R Z7338 u108 108),Z258⟩,⟨(R u24 Z1133 24),(R Z4925 u84 84),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u42 Z2141 42),Z5871,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3031 63),(R Z6687 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4048,Z7486,(R u65 Z446 65)⟩,⟨Z1375,Z5115,Z1375,Z1375⟩,⟨Z2348,Z6095,Z2348,Z2348⟩,⟨Z3201,Z6837,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4500,Z7677,(R u79 Z660 79)⟩,⟨(R u90 Z1539 90),(R Z5286 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2549 49),(R Z6332 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z6998,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z7130 u104 104),(R u1 Z89 1)⟩,⟨Z940,Z4827,(R Z7803 u108 108),Z940⟩,⟨(R u102 Z1970 102),Z5726,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2850 127),(R Z6604 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3816,(R Z7365 u108 108),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u24 Z1200 24),Z4980,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u42 Z2157 42),(R Z6003 u104 104),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3085,Z6720,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z519 15),Z4148,(R Z7605 u104 104),(R u15 Z519 15)⟩,⟨Z1412,Z5147,Z1412,Z1412⟩,⟨(R u102 Z2388 102),Z6128,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3237 63),Z6879,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z712,Z4640,Z7694,Z712⟩,⟨(R u24 Z1617 24),(R Z5312 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2645,Z6448,Z2645,Z2645⟩,⟨Z3395,(R Z7029 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z147,Z3670,Z7150,Z147⟩,⟨Z980,Z4858,(R Z7831 u104 104),Z980⟩,⟨Z2022,Z5751,Z2022,Z2022⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6633 u104 104) u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z349,Z3864,Z7397,Z349⟩,⟨(R u90 Z1271 90),Z5030,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2237 u108 108),Z6032,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3118 u108 108),Z6747,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z580,(R Z4236 u84 84),Z7632,Z580⟩,⟨Z1452,Z5189,Z1452,Z1452⟩,⟨Z2475,Z6158,Z2475,Z2475⟩,⟨(R u127 Z3259 127),Z6898,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4728,Z7719,(R u15 Z737 15)⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6506 u104 104),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3460,Z7065,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3718,Z7167,(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),Z4898,Z7852,(R u86 Z1059 86)⟩,⟨(R u42 Z2089 42),Z5837,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3930,Z7452,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5060 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2300,Z6072,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6820,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4340,Z7649,(R Z614 u108 108)⟩,⟨Z1503,(R Z5243 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6274 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),Z6968,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4751 u84 84),Z7745,(R u79 Z755 79)⟩,⟨(R u100 Z1854 100),Z5606,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2745 113),Z6539,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,Z7096,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z7118,(R u65 Z27 65)⟩,⟨(R u79 Z792 79),(R Z4782 u84 84),(R Z7780 u104 104),(R u79 Z792 79)⟩,⟨Z1913,Z5683,Z1913,Z1913⟩,⟨(R u63 Z2814 63),Z6580,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3773,Z7343,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R Z4932 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2145 42),Z5954,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3049 127),Z6696,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4072,(R Z7571 u104 104),(R u65 Z452 65)⟩,⟨Z1389,Z5126,Z1389,Z1389⟩,⟨(R u42 Z2354 42),Z6100,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3220,Z6847,Z3220,Z3220⟩⟩,⟨⟨Z688,Z4532,(R Z7681 u108 108),Z688⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5290 u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2597 49),Z6346,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,(R Z7011 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7134,(R u1 Z104 1)⟩,⟨Z962,Z4836,(R Z7811 u108 108),Z962⟩,⟨(R (R u102 Z1974 102) u104 104),Z5730,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2860,(R Z6612 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z315 15),Z3830,(R Z7381 u104 104),(R u15 Z315 15)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z4989,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2191,(R Z6011 u108 108),Z2191,Z2191⟩,⟨Z3092,Z6728,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z543 79),Z4180,(R (R Z7613 u104 104) u108 108),(R u79 Z543 79)⟩,⟨(R Z1420 u26 26),Z5169,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2401,Z6135,Z2401,Z2401⟩,⟨(R u63 Z3247 63),Z6883,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z719,Z4680,(R Z7700 u108 108),Z719⟩,⟨Z1655,Z5450,Z1655,Z1655⟩,⟨Z2658,Z6470,Z2658,Z2658⟩,⟨Z3417,Z7034,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3686,(R Z7154 u104 104),(R Z163 u36 36)⟩,⟨Z990,Z4880,(R Z7835 u108 108),Z990⟩,⟨(R Z2028 u104 104),Z5825,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6639 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z360,Z3874,(R Z7427 u104 104),Z360⟩,⟨(R u90 Z1315 90),Z5035,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u42 Z2243 42),Z6044,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3122 u108 108),(R Z6774 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z587,(R Z4244 u84 84),(R Z7636 u104 104),Z587⟩,⟨Z1468,(R Z5209 u84 84),Z1468,Z1468⟩,⟨Z2479,Z6164,Z2479,Z2479⟩,⟨Z3264,(R Z6925 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R Z4734 u84 84),(R Z7725 u108 108),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),Z5502,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2706 49),Z6512,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,Z7070,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3733,Z7171,(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4902,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2122,Z5856,Z2122,Z2122⟩,⟨(R u42 Z2982 42),Z6671,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z406,Z4000,(R (R Z7469 u104 104) u108 108),Z406⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5067 u84 84),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2318,Z6078,Z2318,Z2318⟩,⟨Z3175,(R Z6824 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z618,Z4368,(R Z7655 u108 108),Z618⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5247 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),Z6286,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z6975 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4757,(R Z7752 u104 104),(R u15 Z760 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5628,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2774 u38 38),Z6546,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3551,(R Z7102 u108 108),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,Z7107,(R u1 Z4 1)⟩,⟨(R u15 Z765 15),Z4765,Z7758,(R u15 Z765 15)⟩,⟨(R Z1892 u38 38),Z5641,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2782 102),Z6555,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z7320,(R u65 Z233 65)⟩,⟨(R u86 Z1112 86),Z4909,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2133 u106 106),Z5861,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u90 Z3004 90),(R Z6678 u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4020,Z7478,(R u1 Z423 1)⟩,⟨Z1343,Z5089,Z1343,Z1343⟩,⟨Z2330,(R Z6084 u108 108),Z2330,Z2330⟩,⟨Z3194,Z6829,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4456,(R Z7667 u104 104),(R u79 Z646 79)⟩,⟨(R u90 Z1532 90),(R Z5260 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2537 113),Z6309,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z6982,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7123 u108 108),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4805,(R Z7788 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),Z5700,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2834 127),Z6590,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3797,Z7354,(R u102 Z277 102)⟩,⟨(R u24 Z1187 24),Z4955,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 Z2150 42),Z5978,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3061 127),Z6706,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z486,Z4104,(R Z7583 u108 108),Z486⟩,⟨Z1399,Z5137,Z1399,Z1399⟩,⟨Z2364,Z6120,Z2364,Z2364⟩,⟨Z3226,(R Z6867 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z694,Z4544,Z7687,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5304 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z6412,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3366,(R Z7019 u104 104),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R Z7140 u108 108),(R u65 Z126 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4848,(R (R Z7824 u104 104) u108 108),(R (R Z967 u81 81) u84 84)⟩,⟨Z1998,Z5741,Z1998,Z1998⟩,⟨(R u24 Z2875 24),Z6622,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,(R Z7388 u108 108),(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),Z5001,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2211,Z6019,Z2211,Z2211⟩,⟨Z3097,Z6738,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z555 79),(R Z4204 u84 84),(R Z7623 u108 108),(R u79 Z555 79)⟩,⟨Z1430,Z5181,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),Z6890,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4696,Z7711,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6475 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3437,Z7057,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3694,Z7159,(R u100 Z174 100)⟩,⟨(R Z1046 u22 22),Z4891,(R Z7844 u108 108),(R Z1046 u22 22)⟩,⟨Z2050,Z5830,Z2050,Z2050⟩,⟨(R u113 Z2947 113),(R Z6647 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z371,Z3880,(R Z7439 u108 108),Z371⟩,⟨(R u90 Z1320 90),Z5046,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2252,Z6060,Z2252,Z2252⟩,⟨(R u63 Z3128 63),Z6806,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z599,(R Z4251 u84 84),Z7641,Z599⟩,⟨Z1493,(R Z5218 u84 84),Z1493,Z1493⟩,⟨(R Z2504 u104 104),Z6242,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3269 63),Z6931,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4743,Z7730,(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),Z5507,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2731 113),Z6528,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,Z7076,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R Z7111 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),(R Z4771 u84 84),(R Z7762 u108 108),(R u79 Z785 79)⟩,⟨(R u102 Z1899 102),Z5651,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2793 102),Z6562,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z244,Z3761,Z7333,Z244⟩,⟨(R (R u86 Z1126 86) u88 88),Z4920,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u42 Z2138 42),Z5867,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3023 63),(R Z6683 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4039,(R Z7482 u108 108),(R u65 Z437 65)⟩,⟨Z1364,Z5099,Z1364,Z1364⟩,⟨Z2344,Z6090,Z2344,Z2344⟩,⟨Z3198,(R Z6834 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),Z4484,(R Z7671 u104 104),(R u79 Z657 79)⟩,⟨Z1536,(R Z5265 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z6326,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z6991,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7127,(R u1 Z42 1)⟩,⟨Z934,Z4810,(R Z7800 u104 104),Z934⟩,⟨(R u102 Z1967 102),Z5705,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2846 127),Z6599,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3811,Z7359,(R u86 Z287 86)⟩,⟨(R u24 Z1191 24),Z4963,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u42 Z2154 42),Z5994,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3071,Z6712,Z3071,Z3071⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z4120,Z7595,(R (R Z507 u66 66) u106 106)⟩,⟨Z1403,Z5144,Z1403,Z1403⟩,⟨Z2378,Z6125,Z2378,Z2378⟩,⟨(R u63 Z3232 63),(R Z6875 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z706,Z4632,Z7691,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5309 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6432 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,Z7026,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R Z7145 u104 104),Z139⟩,⟨(R u24 Z977 24),Z4855,(R Z7828 u104 104),(R u24 Z977 24)⟩,⟨Z2003,Z5748,Z2003,Z2003⟩,⟨(R Z2907 u88 88),Z6628,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7393,(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),Z5009,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2230,Z6027,Z2230,Z2230⟩,⟨Z3110,Z6744,Z3110,Z3110⟩⟩,⟨⟨Z567,(R Z4212 u84 84),Z7627,Z567⟩,⟨Z1439,Z5186,Z1439,Z1439⟩,⟨Z2454,(R Z6151 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3256 127),Z6895,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4720,(R Z7716 u104 104),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5482,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),Z6492,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3454,Z7062,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3710,(R Z7164 u108 108),Z194⟩,⟨(R u86 Z1053 86),Z4895,(R Z7848 u108 108),(R u86 Z1053 86)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5834,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R Z6654 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,Z3884,(R Z7448 u108 108),Z390⟩,⟨(R u90 Z1324 90),Z5055,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2261,Z6066,Z2261,Z2261⟩,⟨(R u127 Z3153 127),Z6817,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z608,Z4325,Z7646,Z608⟩,⟨Z1497,(R Z5235 u84 84),Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z6264,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),Z6943,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4748,(R Z7736 u108 108),(R u79 Z752 79)⟩,⟨Z1817,Z5600,Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6535,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,Z7080,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7115,(R u1 Z18 1)⟩,⟨(R u79 Z789 79),(R Z4778 u84 84),Z7767,(R u79 Z789 79)⟩,⟨(R u102 Z1906 102),Z5660,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,Z6567,Z2806,Z2806⟩⟩,⟨⟨(R Z268 u22 22),Z3765,Z7340,(R Z268 u22 22)⟩,⟨Z1155,(R Z4926 u84 84),Z1155,Z1155⟩,⟨(R u42 Z2142 42),Z5872,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3036 63),(R Z6688 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4052,Z7487,(R u65 Z447 65)⟩,⟨Z1376,Z5116,Z1376,Z1376⟩,⟨(R u42 Z2349 42),Z6096,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3203,Z6838,Z3203,Z3203⟩⟩,⟨⟨Z669,Z4504,(R Z7678 u108 108),Z669⟩,⟨(R u86 Z1540 86),(R Z5287 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2594,Z6336,Z2594,Z2594⟩,⟨Z3328,Z7000,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,Z7131,(R u1 Z90 1)⟩,⟨Z941,Z4832,(R Z7808 u108 108),Z941⟩,⟨(R (R u102 Z1971 102) u104 104),Z5727,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2852 127),Z6608,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3817,(R Z7372 u108 108),Z300⟩,⟨(R u24 Z1201 24),Z4985,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u42 Z2159 42),(R Z6004 u104 104),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3086,Z6721,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z524 15),Z4160,(R Z7607 u108 108),(R u15 Z524 15)⟩,⟨Z1413,Z5166,Z1413,Z1413⟩,⟨(R u102 Z2389 102),Z6130,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3238 63),Z6880,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z715,Z4644,Z7695,Z715⟩,⟨Z1629,Z5431,Z1629,Z1629⟩,⟨Z2647,Z6454,Z2647,Z2647⟩,⟨Z3412,(R Z7030 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z149,Z3680,Z7151,Z149⟩,⟨(R u24 Z987 24),Z4877,(R Z7832 u104 104),(R u24 Z987 24)⟩,⟨(R Z2024 u104 104),Z5752,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6635 u104 104) u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z3866,(R Z7416 u104 104),Z353⟩,⟨Z1277,Z5031,Z1277,Z1277⟩,⟨(R Z2238 u108 108),Z6038,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3119,Z6767,Z3119,Z3119⟩⟩,⟨⟨Z581,(R Z4240 u84 84),Z7633,Z581⟩,⟨Z1453,Z5190,Z1453,Z1453⟩,⟨Z2476,Z6159,Z2476,Z2476⟩,⟨(R u127 Z3260 127),Z6899,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4731,Z7722,(R u15 Z738 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5495,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,(R Z6507 u104 104),Z2700,Z2700⟩,⟨Z3462,Z7066,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3719,Z7168,(R u1 Z201 1)⟩,⟨Z1063,Z4899,Z1063,Z1063⟩,⟨(R u42 Z2093 42),Z5853,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u42 Z2968 42),Z6663,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3976,(R Z7456 u108 108),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5061 u84 84),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2313,(R Z6074 u104 104),Z2313,Z2313⟩,⟨(R u127 Z3164 127),Z6821,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4356,Z7650,(R Z615 u108 108)⟩,⟨Z1504,(R Z5244 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2519 49),(R Z6276 u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3294 127),Z6970,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4753,(R Z7748 u104 104),(R u79 Z757 79)⟩,⟨(R u100 Z1860 100),Z5607,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2750,Z6540,Z2750,Z2750⟩,⟨Z3536,Z7097,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3598,Z7119,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R Z4783 u84 84),(R Z7781 u104 104),(R u79 Z793 79)⟩,⟨Z1917,Z5684,Z1917,Z1917⟩,⟨(R u63 Z2815 63),(R Z6583 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3774,(R Z7346 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z4933 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2146 42),Z5958,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3050 127),Z6699,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,Z4076,Z7575,Z455⟩,⟨Z1390,Z5127,Z1390,Z1390⟩,⟨(R u42 Z2355 42),Z6106,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3221,Z6862,Z3221,Z3221⟩⟩,⟨⟨Z689,Z4536,Z7683,Z689⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5298 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2598 49),Z6347,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3355,Z7013,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7135,(R u65 Z115 65)⟩,⟨Z963,Z4838,Z7812,Z963⟩,⟨(R (R u102 Z1976 102) u104 104),Z5731,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2870,Z6615,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z318 15),Z3842,(R Z7382 u104 104),(R u15 Z318 15)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z4990,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2197,(R Z6012 u108 108),Z2197,Z2197⟩,⟨Z3093,Z6730,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z544 79),Z4184,(R Z7614 u104 104),(R u79 Z544 79)⟩,⟨(R u90 Z1421 90),Z5171,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z6885,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z720,Z4681,Z7704,Z720⟩,⟨(R Z1656 u88 88),Z5451,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2662,Z6471,Z2662,Z2662⟩,⟨Z3418,Z7035,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3688,(R Z7155 u104 104),(R Z164 u36 36)⟩,⟨(R Z994 u18 18),Z4881,(R Z7836 u108 108),(R Z994 u18 18)⟩,⟨Z2029,Z5826,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6640 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z364,Z3875,(R Z7429 u108 108),Z364⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5042,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u42 Z2245 42),Z6052,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3123 u108 108),Z6776,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z588,(R Z4245 u84 84),Z7637,Z588⟩,⟨Z1470,(R Z5210 u84 84),Z1470,Z1470⟩,⟨Z2496,Z6166,Z2496,Z2496⟩,⟨(R u63 Z3265 63),Z6926,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4736,(R Z7726 u108 108),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),Z5503,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6514 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,Z7071,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3735,Z7172,(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z4903,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2125,Z5857,Z2125,Z2125⟩,⟨(R Z2987 u26 26),Z6672,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4004,(R Z7471 u104 104),(R u1 Z408 1)⟩,⟨(R u90 Z1333 90),(R Z5069 u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2319,Z6079,Z2319,Z2319⟩,⟨Z3177,Z6825,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4424,Z7657,(R u15 Z621 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5254 u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),Z6288,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z6977 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4760,(R Z7753 u104 104),(R u15 Z761 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5630,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6547,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3553,Z7103,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,Z7108,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4766,(R Z7759 u108 108),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),Z5647,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2783 86),Z6556,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R Z7327 u108 108),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4910,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2134 u106 106),Z5862,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6679 u108 108),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R u1 Z424 1),Z4028,(R Z7479 u108 108),(R u1 Z424 1)⟩,⟨Z1344,Z5090,Z1344,Z1344⟩,⟨Z2340,Z6087,Z2340,Z2340⟩,⟨Z3195,Z6831,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4460,(R (R Z7668 u104 104) u108 108),(R u79 Z647 79)⟩,⟨(R u90 Z1533 90),(R Z5262 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6310,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3318,(R Z6985 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z7124,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4807,(R Z7789 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),Z5701,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2837 127),Z6594,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3799,(R Z7355 u104 104),(R u86 Z281 86)⟩,⟨(R u24 Z1188 24),Z4958,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u42 Z2151 42),Z5982,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3062 127),Z6707,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4108,Z7587,(R u90 Z488 90)⟩,⟨Z1400,Z5140,Z1400,Z1400⟩,⟨(R u42 Z2367 42),Z6121,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3227,(R Z6868 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z695,Z4548,Z7688,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6422 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,(R Z7020 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z7142,(R u65 Z127 65)⟩,⟨(R Z969 u81 81),Z4851,(R (R Z7825 u104 104) u108 108),(R Z969 u81 81)⟩,⟨Z1999,Z5744,Z1999,Z1999⟩,⟨(R u24 Z2878 24),Z6623,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R Z7389 u108 108),(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),Z5004,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2212,Z6022,Z2212,Z2212⟩,⟨Z3099,Z6740,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z556 79),(R Z4208 u84 84),(R Z7624 u108 108),(R u79 Z556 79)⟩,⟨(R u90 Z1432 90),Z5182,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6147,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),Z6891,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R (R Z7713 u104 104) u108 108),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5461,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6476 u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3439,Z7058,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3696,Z7161,(R u100 Z176 100)⟩,⟨(R Z1048 u22 22),Z4892,(R Z7845 u108 108),(R Z1048 u22 22)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5831,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),(R Z6648 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3881,Z7443,(R u24 Z372 24)⟩,⟨(R u90 Z1321 90),Z5051,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u42 Z2254 42),Z6062,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3140 63),Z6810,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z602,(R Z4252 u84 84),Z7642,Z602⟩,⟨Z1494,(R Z5219 u84 84),Z1494,Z1494⟩,⟨(R (R Z2505 u104 104) u108 108),Z6246,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),Z6936,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4745,Z7731,(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),Z5587,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2732 113),Z6530,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3510,(R Z7077 u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7112,(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R Z4772 u84 84),Z7763,(R u79 Z786 79)⟩,⟨(R u102 Z1900 102),Z5652,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u86 Z2794 86),Z6563,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z247,Z3762,Z7334,Z247⟩,⟨Z1129,(R Z4922 u84 84),Z1129,Z1129⟩,⟨(R u42 Z2139 42),Z5869,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u63 Z3024 63),(R Z6684 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,Z7483,(R u65 Z440 65)⟩,⟨Z1366,Z5100,Z1366,Z1366⟩,⟨Z2345,Z6091,Z2345,Z2345⟩,⟨Z3199,Z6835,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),Z4492,(R Z7672 u104 104),(R u79 Z658 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5266 u84 84),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2546 49),Z6328,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z6994 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7128,(R u1 Z44 1)⟩,⟨Z935,Z4811,(R Z7801 u104 104),Z935⟩,⟨(R u102 Z1968 102),Z5706,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2847 127),Z6600,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3813,Z7360,(R u102 Z288 102)⟩,⟨(R u24 Z1192 24),Z4964,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u42 Z2155 42),Z5998,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3073,Z6713,Z3073,Z3073⟩⟩,⟨⟨Z512,(R Z4124 u84 84),Z7596,Z512⟩,⟨Z1404,Z5145,Z1404,Z1404⟩,⟨(R u102 Z2382 102),Z6126,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),(R Z6876 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,Z4636,(R Z7692 u108 108),Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6438,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R Z7027 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3666,(R Z7147 u108 108),Z141⟩,⟨Z978,Z4856,(R Z7829 u104 104),Z978⟩,⟨Z2015,Z5749,Z2015,Z2015⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6631 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z7395,(R u79 Z344 79)⟩,⟨(R u90 Z1267 90),Z5010,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨Z3112,Z6745,Z3112,Z3112⟩⟩,⟨⟨Z576,(R Z4224 u84 84),Z7630,Z576⟩,⟨(R Z1445 u84 84),Z5187,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2465,(R Z6152 u108 108),Z2465,Z2465⟩,⟨(R u127 Z3257 127),(R Z6896 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4721,(R Z7717 u104 104),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5484,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6494,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3456,(R Z7063 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3715,(R Z7165 u108 108),(R u1 Z195 1)⟩,⟨(R u86 Z1057 86),Z4896,Z7849,(R u86 Z1057 86)⟩,⟨Z2083,Z5835,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6655 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3885,Z7450,(R Z400 u88 88)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5056,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R Z2267 u36 36),Z6068,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3154 127),Z6818,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z612,Z4327,(R Z7647 u108 108),Z612⟩,⟨Z1499,(R Z5236 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z6268 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),Z6945,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4749,(R Z7741 u104 104),(R u79 Z753 79)⟩,⟨(R u100 Z1847 100),Z5604,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2743 113),Z6536,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3522,Z7081,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7116,(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4780 u84 84),Z7768,(R u79 Z790 79)⟩,⟨(R u102 Z1907 102),Z5661,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2808 63),Z6568,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3767,Z7341,(R Z269 u38 38)⟩,⟨Z1167,(R Z4929 u84 84),Z1167,Z1167⟩,⟨(R u42 Z2143 42),Z5882,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3037 63),Z6691,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4056 u84 84),Z7488,(R u65 Z449 65)⟩,⟨Z1382,Z5124,Z1382,Z1382⟩,⟨Z2351,Z6098,Z2351,Z2351⟩,⟨Z3209,(R Z6841 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z671,Z4512,(R Z7679 u108 108),Z671⟩,⟨(R u86 Z1541 86),(R Z5288 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2595 49),Z6338,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,(R Z7004 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R Z7132 u108 108),(R u1 Z91 1)⟩,⟨Z960,Z4834,(R Z7809 u108 108),Z960⟩,⟨(R (R u102 Z1972 102) u104 104),Z5728,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2855,(R Z6610 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R (R Z7378 u104 104) u108 108),(R u15 Z308 15)⟩,⟨(R u24 Z1202 24),Z4987,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u42 Z2162 42),Z6007,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3087,(R Z6726 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z531 15),Z4168,Z7609,(R u15 Z531 15)⟩,⟨Z1414,Z5167,Z1414,Z1414⟩,⟨(R u102 Z2394 102),Z6131,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3239 63),Z6881,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z716,Z4648,Z7696,Z716⟩,⟨(R Z1653 u88 88),Z5440,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2652,Z6455,Z2652,Z2652⟩,⟨Z3413,Z7031,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z158,Z3682,(R Z7152 u104 104),Z158⟩,⟨(R u24 Z988 24),Z4878,(R Z7833 u108 108),(R u24 Z988 24)⟩,⟨(R Z2025 u104 104),Z5823,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,(R (R Z6636 u104 104) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z354,Z3868,Z7422,Z354⟩,⟨Z1280,Z5032,Z1280,Z1280⟩,⟨(R Z2240 u108 108),Z6040,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3120 u108 108),Z6768,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z585,(R Z4241 u84 84),Z7634,Z585⟩,⟨Z1454,Z5191,Z1454,Z1454⟩,⟨Z2477,Z6160,Z2477,Z2477⟩,⟨(R u127 Z3261 127),Z6900,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4732,(R Z7723 u108 108),(R u15 Z741 15)⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R Z6508 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3463,Z7067,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3722,Z7169,(R u1 Z213 1)⟩,⟨Z1064,Z4900,Z1064,Z1064⟩,⟨Z2102,Z5854,Z2102,Z2102⟩,⟨Z2976,Z6664,Z2976,Z2976⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3980,(R Z7463 u108 108),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1330 90),(R Z5062 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2316,(R Z6075 u104 104),Z2316,Z2316⟩,⟨(R u127 Z3165 127),(R Z6822 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4360,Z7651,(R Z616 u108 108)⟩,⟨Z1510,(R Z5245 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2520 49),Z6280,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3295 127),Z6971,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z758,Z4755,(R (R Z7749 u104 104) u108 108),Z758⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5626,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2753,(R Z6543 u104 104),Z2753,Z2753⟩,⟨Z3546,Z7099,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3601,Z7120,(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4800,(R Z7782 u108 108),(R u79 Z794 79)⟩,⟨Z1923,Z5693,Z1923,Z1923⟩,⟨(R u63 Z2821 63),(R Z6584 u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3793,(R Z7348 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z4934 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2147 42),Z5959,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3051 127),Z6700,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,Z4080,Z7577,Z459⟩,⟨Z1392,Z5134,Z1392,Z1392⟩,⟨Z2358,Z6108,Z2358,Z2358⟩,⟨Z3222,(R Z6863 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z690,Z4540,Z7684,Z690⟩,⟨(R u86 Z1546 86),(R Z5299 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),Z6348,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z7015,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7136,(R u65 Z116 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4845,(R (R Z7818 u104 104) u108 108),(R (R Z964 u81 81) u84 84)⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨Z2871,Z6616,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z320 15),Z3843,(R Z7383 u108 108),(R u15 Z320 15)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z4991,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2203,Z6015,Z2203,Z2203⟩,⟨Z3094,Z6735,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z545 79),(R Z4193 u84 84),(R Z7617 u104 104),(R u79 Z545 79)⟩,⟨(R u90 Z1423 90),Z5178,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6139,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z6886,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z721,Z4684,(R Z7705 u104 104),Z721⟩,⟨(R Z1657 u88 88),Z5453,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2665,Z6472,Z2665,Z2665⟩,⟨Z3420,Z7036,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3689,(R Z7156 u104 104),(R Z165 u36 36)⟩,⟨Z1023,Z4882,Z7839,Z1023⟩,⟨Z2038,Z5827,Z2038,Z2038⟩,⟨(R u113 Z2940 113),(R Z6642 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3876,Z7431,(R u24 Z365 24)⟩,⟨(R u90 Z1317 90),Z5043,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u42 Z2246 42),Z6054,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3124,Z6781,Z3124,Z3124⟩⟩,⟨⟨Z590,(R Z4247 u84 84),(R Z7638 u108 108),Z590⟩,⟨Z1471,(R Z5211 u84 84),Z1471,Z1471⟩,⟨(R (R Z2501 u104 104) u108 108),Z6167,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),(R Z6927 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4738,Z7727,(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),Z5504,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2717 49),(R Z6516 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,Z7072,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3737,Z7295,(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z4904 u84 84),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2128,Z5858,Z2128,Z2128⟩,⟨Z2992,(R Z6674 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4005,(R Z7472 u104 104),(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5070 u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2326,Z6080,Z2326,Z2326⟩,⟨Z3182,Z6826,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),Z4428,Z7659,(R u15 Z622 15)⟩,⟨(R u90 Z1527 90),(R Z5255 u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2532 113),Z6290,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z6978,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4762,(R Z7754 u108 108),(R u15 Z762 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5638,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6548,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3555,Z7104,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z7109,(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z4767,(R Z7760 u108 108),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z5648,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2787 102),Z6558,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3759,Z7331,(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z4918,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2135,Z5864,Z2135,Z2135⟩,⟨Z3018,(R Z6680 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4032,(R Z7480 u108 108),(R u1 Z426 1)⟩,⟨Z1345,Z5091,Z1345,Z1345⟩,⟨Z2342,Z6088,Z2342,Z2342⟩,⟨Z3196,(R Z6832 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),Z4468,(R Z7669 u104 104),(R u79 Z648 79)⟩,⟨(R u86 Z1534 86),(R Z5263 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2542 49),Z6312,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z6987 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7125,(R u1 Z39 1)⟩,⟨Z917,Z4808,(R Z7790 u108 108),Z917⟩,⟨(R u102 Z1959 102),Z5702,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2840 127),Z6595,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3800,Z7356,(R u102 Z282 102)⟩,⟨(R u24 Z1189 24),Z4960,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u42 Z2152 42),Z5986,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3063 127),Z6708,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4112,(R Z7592 u108 108),(R u90 Z491 90)⟩,⟨Z1401,Z5142,Z1401,Z1401⟩,⟨(R u102 Z2376 102),Z6122,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3228,(R Z6869 u108 108),Z3228,Z3228⟩⟩,⟨⟨Z702,Z4552,Z7689,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5307 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z6428,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3373,(R Z7021 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,Z7143,(R u65 Z128 65)⟩,⟨(R u24 Z975 24),Z4853,(R (R Z7826 u104 104) u108 108),(R u24 Z975 24)⟩,⟨Z2001,Z5746,Z2001,Z2001⟩,⟨Z2880,Z6624,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R Z7390 u108 108),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),Z5006,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2214,Z6023,Z2214,Z2214⟩,⟨Z3106,(R Z6741 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z557 79),(R Z4209 u84 84),(R Z7625 u108 108),(R u79 Z557 79)⟩,⟨(R u90 Z1433 90),Z5183,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6148,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),Z6893,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4712,(R Z7714 u104 104),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6482,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3451,Z7060,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3707,Z7162,(R u100 Z185 100)⟩,⟨(R u86 Z1051 86),Z4893,(R Z7846 u108 108),(R u86 Z1051 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5832,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),(R Z6651 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,Z3882,Z7445,Z375⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5052,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u42 Z2255 42),Z6063,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3151 127),(R Z6813 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z603,Z4320,Z7644,Z603⟩,⟨Z1495,(R Z5220 u84 84),Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6250,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R Z6939 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4746,Z7732,(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),Z5595,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),Z6532,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,Z7078,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R Z7113 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4773 u84 84),Z7765,(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),Z5655,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6564,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨Z249,Z3763,(R Z7336 u104 104),Z249⟩,⟨(R u24 Z1130 24),(R Z4924 u84 84),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2140 42),Z5870,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3025 63),(R Z6686 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,Z7485,(R u65 Z441 65)⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨Z2347,Z6094,Z2347,Z2347⟩,⟨Z3200,Z6836,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4496,(R Z7673 u108 108),(R u79 Z659 79)⟩,⟨(R u90 Z1538 90),(R Z5267 u84 84),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2547 49),(R Z6330 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z6996 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7129,Z88⟩,⟨Z939,Z4812,(R Z7802 u104 104),Z939⟩,⟨(R u102 Z1969 102),Z5707,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2849 127),(R Z6603 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3814,Z7361,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u24 Z1199 24),Z4979,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u42 Z2156 42),(R Z6002 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3082,Z6719,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z518 15),Z4140,Z7604,(R u15 Z518 15)⟩,⟨Z1411,Z5146,Z1411,Z1411⟩,⟨(R u102 Z2383 102),Z6127,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),(R Z6877 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z710,Z4637,Z7693,Z710⟩,⟨Z1606,(R Z5311 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6446,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R Z7028 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3668,Z7149,Z146⟩,⟨Z979,Z4857,(R Z7830 u104 104),Z979⟩,⟨Z2016,Z5750,Z2016,Z2016⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6632 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,Z7396,(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),Z5011,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2236 u108 108),Z6031,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3115,Z6746,Z3115,Z3115⟩⟩,⟨⟨Z579,(R Z4232 u84 84),Z7631,Z579⟩,⟨Z1447,Z5188,Z1447,Z1447⟩,⟨Z2471,Z6156,Z2471,Z2471⟩,⟨(R u127 Z3258 127),Z6897,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4724,(R Z7718 u108 108),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5485,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2690 100),Z6496,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3458,Z7064,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3716,(R Z7166 u108 108),(R u1 Z199 1)⟩,⟨(R u86 Z1058 86),Z4897,Z7850,(R u86 Z1058 86)⟩,⟨(R u42 Z2084 42),Z5836,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2961,(R Z6656 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R Z401 u104 104),Z3886,Z7451,(R Z401 u104 104)⟩,⟨(R u90 Z1327 90),(R Z5058 u84 84),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6819,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4328,Z7648,(R Z613 u108 108)⟩,⟨Z1500,(R Z5239 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6272,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z6966 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4750,(R Z7743 u108 108),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),Z5605,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2744 113),Z6538,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,Z7095,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z7117,(R u65 Z25 65)⟩,⟨(R u79 Z791 79),(R Z4781 u84 84),(R (R Z7777 u104 104) u108 108),(R u79 Z791 79)⟩,⟨Z1911,Z5662,Z1911,Z1911⟩,⟨(R u63 Z2811 63),(R Z6576 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3769,Z7342,(R (R Z270 u22 22) u38 38)⟩,⟨Z1168,(R Z4931 u84 84),Z1168,Z1168⟩,⟨(R u42 Z2144 42),Z5883,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3045 127),Z6695,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4064,Z7568,(R u65 Z450 65)⟩,⟨Z1388,Z5125,Z1388,Z1388⟩,⟨Z2352,Z6099,Z2352,Z2352⟩,⟨Z3215,(R Z6843 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z685,Z4524,(R Z7680 u108 108),Z685⟩,⟨Z1542,(R Z5289 u84 84),Z1542,Z1542⟩,⟨(R u49 Z2596 49),Z6342,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,Z7008,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,Z7133,(R u1 Z92 1)⟩,⟨Z961,Z4835,(R Z7810 u108 108),Z961⟩,⟨(R (R u102 Z1973 102) u104 104),Z5729,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2859,(R Z6611 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3829,(R Z7380 u104 104),(R u15 Z309 15)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z4988,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨Z3091,Z6727,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z539 79),Z4176,Z7611,(R u79 Z539 79)⟩,⟨Z1419,Z5168,Z1419,Z1419⟩,⟨(R Z2397 u106 106),Z6132,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3242 63),Z6882,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z718,Z4676,(R Z7698 u104 104),Z718⟩,⟨(R Z1654 u88 88),Z5443,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2656,Z6456,Z2656,Z2656⟩,⟨Z3415,Z7033,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z162,Z3684,(R (R Z7153 u104 104) u108 108),Z162⟩,⟨(R u24 Z989 24),Z4879,(R Z7834 u108 108),(R u24 Z989 24)⟩,⟨(R Z2027 u104 104),Z5824,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6638 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3873,Z7424,(R u24 Z356 24)⟩,⟨(R Z1287 u81 81),Z5033,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,Z6042,Z2241,Z2241⟩,⟨(R Z3121 u108 108),(R Z6772 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z586,(R Z4243 u84 84),Z7635,Z586⟩,⟨Z1464,Z5192,Z1464,Z1464⟩,⟨Z2478,Z6163,Z2478,Z2478⟩,⟨(R u127 Z3263 127),Z6920,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4733,(R Z7724 u108 108),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),Z5497,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2705 49),Z6510,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3464,Z7069,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z218,Z3729,Z7170,Z218⟩,⟨(R Z1075 u81 81),Z4901,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2121,Z5855,Z2121,Z2121⟩,⟨(R u42 Z2977 42),Z6668,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z3983 u84 84),Z7467,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5065 u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2317,(R Z6076 u104 104),Z2317,Z2317⟩,⟨(R u127 Z3166 127),Z6823,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4364,(R Z7653 u104 104),(R Z617 u108 108)⟩,⟨Z1516,(R Z5246 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6284,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),Z6972,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4756,(R Z7751 u104 104),(R u15 Z759 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5627,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2764,(R Z6544 u104 104),Z2764,Z2764⟩,⟨Z3547,(R Z7100 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R Z7121 u104 104),(R u65 Z32 65)⟩,⟨Z810,Z4801,Z7783,Z810⟩,⟨(R u102 Z1955 102),Z5694,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2824 63),Z6587,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z275,Z3794,Z7350,Z275⟩,⟨(R Z1180 u88 88),(R Z4935 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2148 42),Z5960,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3056 127),Z6702,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4092,Z7578,(R u42 Z472 42)⟩,⟨Z1393,Z5135,Z1393,Z1393⟩,⟨(R u42 Z2360 42),Z6110,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3224,(R (R Z6864 u104 104) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z691,Z4541,Z7685,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5300 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6404,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,(R (R Z7017 u104 104) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7137,(R u65 Z117 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z4846,(R Z7822 u104 104),(R (R Z965 u81 81) u84 84)⟩,⟨Z1978,Z5739,Z1978,Z1978⟩,⟨(R u24 Z2872 24),Z6618,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3845,Z7386,(R u79 Z328 79)⟩,⟨Z1235,Z4996,Z1235,Z1235⟩,⟨Z2204,Z6016,Z2204,Z2204⟩,⟨Z3095,Z6736,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z550 79),(R Z4195 u84 84),(R Z7618 u108 108),(R u79 Z550 79)⟩,⟨(R u90 Z1424 90),Z5179,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z6888,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z722,Z4688,(R Z7707 u108 108),Z722⟩,⟨Z1659,Z5456,Z1659,Z1659⟩,⟨(R Z2668 u36 36),(R Z6473 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3432,Z7055,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3690,(R Z7157 u104 104),(R Z166 u36 36)⟩,⟨(R Z1044 u22 22),Z4889,Z7842,(R Z1044 u22 22)⟩,⟨Z2039,Z5828,Z2039,Z2039⟩,⟨(R u113 Z2943 113),(R Z6643 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,Z3878,Z7433,Z366⟩,⟨(R u90 Z1318 90),Z5044,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2248,Z6056,Z2248,Z2248⟩,⟨(R u63 Z3126 63),(R Z6788 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z591,(R Z4248 u84 84),Z7639,Z591⟩,⟨Z1473,(R Z5214 u84 84),Z1473,Z1473⟩,⟨(R (R Z2502 u104 104) u108 108),Z6168,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3267 63),Z6929,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4739,Z7728,(R u79 Z746 79)⟩,⟨(R u100 Z1796 100),Z5505,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),Z6520,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,Z7074,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3739,Z7297,(R u65 Z227 65)⟩,⟨(R u86 Z1110 86),Z4906,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2130 u106 106),Z5859,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z2995 90),(R Z6675 u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4007,(R Z7473 u104 104),(R u1 Z415 1)⟩,⟨(R u90 Z1337 90),(R Z5071 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2328,(R Z6082 u108 108),Z2328,Z2328⟩,⟨Z3183,Z6827,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z634 15),Z4440,(R Z7662 u108 108),(R u15 Z634 15)⟩,⟨(R u86 Z1528 86),(R Z5256 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2534 113),Z6292,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),Z6979,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4763,Z7755,(R u15 Z763 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5639,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6551 u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3557,Z7105,Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39301 ok39301)
