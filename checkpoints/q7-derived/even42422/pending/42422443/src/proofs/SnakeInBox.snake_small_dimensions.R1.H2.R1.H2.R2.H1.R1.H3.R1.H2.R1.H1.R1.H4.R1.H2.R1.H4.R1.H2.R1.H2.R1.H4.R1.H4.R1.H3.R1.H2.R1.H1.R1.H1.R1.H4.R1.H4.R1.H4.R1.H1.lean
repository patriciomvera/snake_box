import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s32145 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 6789203553321033809962) (lf 90117)) (node (lf 103365704237196) (lf 783720896249823272) (lf 103365704237196) (lf 103365704237196)) (node (lf 8781650092566125265038) (lf 1044957718492545036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991999184976) (lf 828739303156154380) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161191059) (lf 107213926793256) (lf 945870276460675120) (lf 14161191059)) (node (lf 64325255864341) (lf 1117010363385823272) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330785941) (lf 1004403883113906214) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 1044916484390125588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230797) (lf 1008901984982138926) (lf 7674737348549831868472) (lf 121506572230797)) (node (lf 33539064438813) (lf 819750793317351470) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305051) (lf 882810542673657912) (lf 15101305051) (lf 15101305051)) (node (lf 9445859000902036996286) (lf 747687705345048612) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 57727112241189) (lf 954876383787122766) (lf 107759388000324) (lf 57727112241189)) (node (lf 126458200121538) (lf 1080983764853276724) (lf 126458200121538) (lf 126458200121538)) (node (lf 15369543845) (lf 122609506025552) (lf 15369543845) (lf 15369543845)) (node (lf 3309875) (lf 9002902910864219226148) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 936842186887659562) (lf 2617434119)) (node (lf 1071961176664260750) (lf 927837185984806952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131956429430990) (lf 882810540257738772) (lf 131956429430990) (lf 131956429430990)) (node (lf 7986896947) (lf 8117450174931155845132) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295408787) (lf 117660831105064) (lf 1099005860212703280) (lf 14295408787)) (node (lf 101717107859607) (lf 819749693805723692) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 105014769352746) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315186360) (lf 8117396136133673811988) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86441664369572614215221262) (lf 119857706909748) (lf 990893080339775544) (lf 86441664369572614215221262)) (node (lf 12684992669) (lf 9150422825756193669166) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 1004418178241675324) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 882795691481890852) (lf 17248952513) (lf 17248952513))) (node (node (lf 90068884478223274941366282) (lf 1008923975214694486) (lf 108858899628102) (lf 90068884478223274941366282)) (node (lf 6107553867) (lf 9150539929242110165056) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 127558314983528) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 1044925280752042020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7453250302387237781643) (lf 3416479) (lf 882806686598234160) (lf 7453250302387237781643)) (node (lf 1466419) (lf 864791188308672552) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 1004393987374891044) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087124272316500) (lf 936825694213242892) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12349259924) (lf 864785697394393132) (lf 7305793456577180106802) (lf 12349259924)) (node (lf 66524816023605) (lf 8855256905078282829868) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288981) (lf 105015977410608) (lf 6510288981) (lf 6510288981)) (node (lf 17248985309) (lf 891794097328144404) (lf 17248985309) (lf 17248985309))) (node (node (lf 352291) (lf 1008906383028650038) (lf 8560226102284798001212) (lf 352291)) (node (lf 96718788228421268288241712) (lf 8265123225404600696878) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 1004423676336767044) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 8560090981101837107236) (lf 3391773) (lf 3391773))) (node (node (lf 1417261) (lf 837755296490520604) (lf 8560235120479169036368) (lf 1417261)) (node (lf 6241738821) (lf 9150566962934502342742) (lf 6241738821) (lf 6241738821)) (node (lf 7315742795) (lf 7305649320498383061004) (lf 7315742795) (lf 7315742795)) (node (lf 3342667) (lf 7453286337776762372134) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11745222795) (lf 878301993364799516) (lf 891820483057057840) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 981890277923356712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 936853736860024868) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 6936714443421567451156) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025429) (lf 95668450787374) (lf 8560280139982768406578) (lf 33537051025429)) (node (lf 103916399648923) (lf 8855364991469339918380) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 860290894866645042) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 81371108933652) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1368103) (lf 1116994973108994106) (lf 7748542345840383574084) (lf 1368103)) (node (lf 1728707) (lf 1008911876090232884) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1004417079669555274) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8560136017098110894116) (lf 3211559) (lf 3211559))) (node (node (lf 59926672416781) (lf 6715398554930970476572) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285802479684) (lf 860285394758287372) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16175194347) (lf 846753699786522636) (lf 16175194347) (lf 16175194347)) (node (lf 3490133) (lf 7674755353052736733222) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 7453313361573549899818) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 864785690750451752) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223439) (lf 1099000914021089292) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279994892218925104) (lf 9002839847275296391180) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161240211) (lf 13086654504) (lf 114356457701424) (lf 14161240211)) (node (lf 64324987297813) (lf 1117024657037197352) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 1004413778718703654) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955257345633878072) (lf 6936777493816350752788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730837) (lf 1116988376039227438) (lf 7748542339243313807416) (lf 121508719730837)) (node (lf 33538661785629) (lf 954858784151732270) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853149) (lf 1004413779926663224) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 6789167521225479897124) (lf 8658034753) (lf 8658034753))) (node (node (lf 31339370061861) (lf 1008919579315667022) (lf 1044942872938086468) (lf 31339370061861)) (node (lf 7047012421) (lf 1117024657037197364) (lf 7047012421) (lf 7047012421)) (node (lf 7047274535) (lf 1099000918718709842) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 909817291930681380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033271307) (lf 3277173) (lf 1044928579018358826) (lf 5033271307)) (node (lf 35737416622125) (lf 1080959575597105192) (lf 35737416622125) (lf 35737416622125)) (node (lf 63228026200147) (lf 909832138022010900) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 7453376395475658784780) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175943) (lf 131952334995496) (lf 7305739413381651562546) (lf 3691175943)) (node (lf 9076653869361651925158) (lf 954857684640104492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 882810541734133802) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255266875) (lf 7674692292762348781588) (lf 8255266875) (lf 8255266875))) (node (node (lf 1826971) (lf 131954482479156) (lf 7453367414664683094076) (lf 1826971)) (node (lf 516155) (lf 8043645202929371578414) (lf 516155) (lf 516155)) (node (lf 106389051217826615441096736) (lf 1098983325056270396) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195139) (lf 990882084149395492) (lf 3195139) (lf 3195139))) (node (node (lf 129204361732267) (lf 1117010368419266646) (lf 936859780415881290) (lf 129204361732267)) (node (lf 58829979607051) (lf 9150593972437638709312) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642281) (lf 666609713886167052) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 765703202024013862) (lf 3408193) (lf 3408193)))) (node (node (node (lf 3020136461) (lf 3506559) (lf 945857082320945200) (lf 3020136461)) (node (lf 63225878470707) (lf 1008906378532012072) (lf 63225878470707) (lf 63225878470707)) (node (lf 8043744303020015894674) (lf 860285396368900132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114419) (lf 9002956940865608237068) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107389979) (lf 954857689941966892) (lf 9002893911361545863218) (lf 6107389979)) (node (lf 12953526455) (lf 8264979109117012951084) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 111063492804656) (lf 1794139) (lf 1794139)) (node (lf 140754267570396) (lf 909808495837659156) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 1400995) (lf 927843788759089210) (lf 103361341489212) (lf 1400995)) (node (lf 141300197728441) (lf 837769590141796404) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 122608700719172) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 7674674287159932289060) (lf 3522845) (lf 3522845))) (node (node (lf 59926672416811) (lf 1008892084880736284) (lf 1098992666073038928) (lf 59926672416811)) (node (lf 6241738765) (lf 107764958093380) (lf 6241738765) (lf 6241738765)) (node (lf 16040943787) (lf 738667310608580620) (lf 16040943787) (lf 16040943787)) (node (lf 3490125) (lf 7231952430489609371686) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1712271) (lf 878307490923020316) (lf 990899676335603760) (lf 1712271)) (node (lf 64325255864371) (lf 954876376337989672) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133264076821) (lf 122606553071652) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880279) (lf 738671708655091732) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 846777892263657528) (lf 51129237020685)) (node (lf 102816351084699) (lf 8265096202707324796972) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 891817741525762098) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 1044916484659019796) (lf 2105567) (lf 2105567))) (node (node (lf 30239724199943) (lf 954868685058244672) (lf 909834884116725828) (lf 30239724199943)) (node (lf 14228693186) (lf 1008919572671742004) (lf 14228693186) (lf 14228693186)) (node (lf 7047258149) (lf 1004423676739420234) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 7453367401470543560740) (lf 3195179) (lf 3195179))) (node (node (lf 59927477723149) (lf 819740897712701468) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523139655) (lf 882810539720867852) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 76971719917580) (lf 16040943823) (lf 16040943823)) (node (lf 3473751) (lf 9002947947960004640806) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 7231970447087142141994) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 981879282806915112) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192783) (lf 860280997248581652) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541480) (lf 7748479264659274694668) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 29139004465171) (lf 107214597963816) (lf 1044950569250865200) (lf 29139004465171)) (node (lf 1499191) (lf 7084333445201925619756) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 122606687289382) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303956283625) (lf 7748434233061047418900) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990895282651873428) (lf 107214866432052) (lf 8117504242315940200504) (lf 990895282651873428)) (node (lf 106115557187741) (lf 6863008546213539004462) (lf 106115557187741) (lf 106115557187741)) (node (lf 14832803997) (lf 1044940129259290680) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 7674611236765148987428) (lf 2105593) (lf 2105593))) (node (node (lf 10920940896786848227364) (lf 963886881576763476) (lf 909835982286176326) (lf 10920940896786848227364)) (node (lf 5973352517) (lf 9150449851752004452406) (lf 5973352517) (lf 5973352517)) (node (lf 15638257863) (lf 12818677848) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 9002947946860493013028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10403029131) (lf 3375481) (lf 846774590507466800) (lf 10403029131)) (node (lf 62126769446959) (lf 105557411659816) (lf 62126769446959) (lf 62126769446959)) (node (lf 102157552558725185994768402) (lf 105013293285396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 9002902897670079692812) (lf 16846315731) (lf 16846315731))) (node (node (lf 1499287) (lf 783720904101576748) (lf 8560118010396182773810) (lf 1499287)) (node (lf 1515577) (lf 1080958476085526572) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 122606955724842) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056411) (lf 7305793440084505690132) (lf 2056411) (lf 2056411))) (node (node (lf 1564815) (lf 864791194952532022) (lf 882808888305942588) (lf 1564815)) (node (lf 1564859) (lf 7822347324439237607470) (lf 1564859) (lf 1564859)) (node (lf 123709958095056) (lf 909834889686761540) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326211) (lf 6789203550022498926628) (lf 3326211) (lf 3326211))) (node (node (lf 129205167055019) (lf 1080987068958376032) (lf 9002956974950468698186) (lf 129205167055019)) (node (lf 981897982089117834) (lf 8855401038958056620110) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803301) (lf 7748299120674179547148) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522881) (lf 846767993437683750) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11611119757) (lf 89620666974236) (lf 1098979471933243440) (lf 11611119757)) (node (lf 102816619585683) (lf 954865381221548072) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 860290893927120932) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 990868891083964428) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698127515) (lf 981879287706239020) (lf 9002902918560800620594) (lf 14698127515)) (node (lf 1531963) (lf 7822284272944942678060) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 12818513968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 137455329837244) (lf 936830093601931284) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 88253503491431971867082756) (lf 963872585778118714) (lf 1044938474891575356) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 1008906378532012084) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892515) (lf 1004417079401119814) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 828752498637864996) (lf 3522847) (lf 3522847))) (node (node (lf 33538124898317) (lf 6715389547731715719196) (lf 115455969394770) (lf 33538124898317)) (node (lf 5436383245) (lf 860277698176778252) (lf 5436383245) (lf 5436383245)) (node (lf 7584194667) (lf 8560036924712169029644) (lf 7584194667) (lf 7584194667)) (node (lf 3457359) (lf 828753598149492774) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543675923) (lf 981891931620196380) (lf 936857579513495600) (lf 1543675923)) (node (lf 29140480991253) (lf 1117005965339246632) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 122606553235492) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 6936741465019331723284) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 927837191689322542) (lf 7674728341350577111096) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 8855401020266358947884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 945860937054306354) (lf 6241869909) (lf 6241869909)) (node (lf 2056415) (lf 6567788577942053109796) (lf 2056415) (lf 2056415))) (node (node (lf 127005875364007) (lf 981890282822516800) (lf 8560226106682844512324) (lf 127005875364007)) (node (lf 5839118407) (lf 981901273039798324) (lf 5839118407) (lf 5839118407)) (node (lf 7852564549) (lf 122609103372362) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 8560172045895129923620) (lf 3359023) (lf 3359023))) (node (node (lf 90673421238059478307602444) (lf 1116978477548339228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929432590) (lf 1004413776973873164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 1098955282677366796) (lf 16040714415) (lf 16040714415)) (node (lf 3440987) (lf 9003056034351061729318) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 2483134469) (lf 3375473) (lf 7674728333653995716650) (lf 2483134469)) (node (lf 131403384971407) (lf 95661001654312) (lf 131403384971407) (lf 131403384971407)) (node (lf 7584096337) (lf 860288693830090772) (lf 7584096337) (lf 7584096337)) (node (lf 140753663492304) (lf 7453367388276404027404) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10182981059645083369476) (lf 113262784528424) (lf 134148203937840) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 8043564137036567134252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 105014501408806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284712) (lf 6936804515414115024916) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270359) (lf 113262784528436) (lf 990893079266000952) (lf 270359)) (node (lf 12685107357) (lf 8264961095818015064110) (lf 12685107357) (lf 12685107357)) (node (lf 778327) (lf 882810542942093372) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 9002776810074652622884) (lf 17249018097) (lf 17249018097))) (node (node (lf 58827831877675) (lf 1008922877850550356) (lf 8560226107782356140102) (lf 58827831877675)) (node (lf 1477229061658427460) (lf 8855365002464456196160) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16577781959) (lf 1044957723861254236) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 90167201955876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 1044932977064558640) (lf 13624270987)) (node (lf 62126769446953) (lf 123151745187880) (lf 62126769446953) (lf 62126769446953)) (node (lf 120410953392339) (lf 122605479493652) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 8117477196528920117260) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 846774592386596914) (lf 14429905047)) (node (lf 35737953558569) (lf 7600878308063751618604) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 1099000916034355242) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 8117450179329202356244) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830173) (lf 954870335600754742) (lf 7748542341442337062972) (lf 6509830173)) (node (lf 35738222010417) (lf 8265096203806836424750) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 1004418178778546244) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 7674647265562168016932) (lf 3293461) (lf 3293461))) (node (node (lf 8633913991695816810658) (lf 774704900767809564) (lf 1098989367538155594) (lf 8633913991695816810658)) (node (lf 5436432453) (lf 8265105231896812109908) (lf 5436432453) (lf 5436432453)) (node (lf 136355080093924) (lf 738667307924226060) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457353) (lf 1044926379994775590) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5301985295) (lf 783715955829489692) (lf 103359999082544) (lf 5301985295)) (node (lf 837769598262853778) (lf 1116994970222805032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972369429) (lf 891817740586237988) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 6272631656766815633428) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 1080958479508570156) (lf 990889780731117618) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 8855301941074556616748) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733439131) (lf 134153237332016) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 945837292856688660) (lf 1056879) (lf 1056879))) (node (node (lf 88255274414894044026257412) (lf 1008908582051905594) (lf 8560181070686570725444) (lf 88255274414894044026257412)) (node (lf 680003) (lf 1008908577555300404) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1044957722384859206) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 7453331372673524531236) (lf 3260709) (lf 3260709))) (node (node (lf 26941055082509) (lf 8264916049926136627228) (lf 1044956066809086040) (lf 26941055082509)) (node (lf 7315628101) (lf 860280996711710732) (lf 7315628101) (lf 7315628101)) (node (lf 1957999) (lf 7231889365801174908940) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 882796792335859750) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5570453523) (lf 1116999920441557020) (lf 111056580591664) (lf 5570453523)) (node (lf 33538930286613) (lf 1117009263874179112) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762089264516544363790356) (lf 105014500917286) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306077753) (lf 882786895388868628) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 963865988708352046) (lf 8560172056890246201400) (lf 86322065875085)) (node (lf 35738222026797) (lf 9150566939844758159404) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 105015306715186) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 7453232293481722200100) (lf 2023615) (lf 2023615))) (node (node (lf 126456052375714) (lf 1080969474624847936) (lf 945863681135755332) (lf 126456052375714)) (node (lf 5839052807) (lf 1008923970718318644) (lf 5839052807) (lf 5839052807)) (node (lf 15638241477) (lf 990906280049344592) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 7674737337554715590692) (lf 3178801) (lf 3178801))) (node (node (lf 103915460010125) (lf 8855364982673246896156) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 122604942458892) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 7305739392490930634764) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375457) (lf 93464394334250) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 6936777505910978658346) (lf 155653)) (node (lf 846771849111306380) (lf 94561490010152) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092016033906830) (lf 105012756578316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225344864161882050265136) (lf 8117396131735627300876) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013723795) (lf 95668450738216) (lf 114355115524144) (lf 12013723795)) (node (lf 33538661720085) (lf 1080983764853276712) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470319301) (lf 882810541465698342) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 81371108605972) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121508719730843) (lf 1008913530592428078) (lf 891813887195267128) (lf 121508719730843)) (node (lf 35738221977645) (lf 837765192095268910) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890977949) (lf 1004410481391730744) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 9002758795676143108132) (lf 2105473) (lf 2105473))) (node (node (lf 31339370061863) (lf 963883583041880142) (lf 1098986069003272260) (lf 31339370061863)) (node (lf 1035945575865442498) (lf 1117012562409111604) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1099005867796758692) (lf 1099000918584492112) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326259) (lf 7748542328248197529636) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 8560226092389193351210) (lf 4765048839)) (node (lf 1071961176664227982) (lf 954858784151683112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 8560172032700990390284) (lf 8255332403) (lf 8255332403))) (node (node (lf 14295474325) (lf 119859854393384) (lf 134148204101680) (lf 14295474325)) (node (lf 135802102669479) (lf 837764092583641132) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 860285396771553322) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410180968632) (lf 8560117993903508357140) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1269911) (lf 119859854393396) (lf 1044936275868319800) (lf 1269911)) (node (lf 864795044787617948) (lf 7600923345159537033262) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1827023) (lf 105015977639996) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 909817289648767012) (lf 17248821441) (lf 17248821441))) (node (node (lf 90068884532266470469812234) (lf 1008923977362178134) (lf 1044943972449714246) (lf 90068884532266470469812234)) (node (lf 5302214667) (lf 8855401031261475225664) (lf 5302214667) (lf 5302214667)) (node (lf 8121032807) (lf 1099005865245966440) (lf 8121032807) (lf 8121032807)) (node (lf 3277117) (lf 9003056033251550101540) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1155085) (lf 3359103) (lf 891813885987192880) (lf 1155085)) (node (lf 32439284441139) (lf 927841584031383592) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 860280998322323492) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 8117504218126684389388) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269787) (lf 864785690951942188) (lf 7674728338052042227762) (lf 1269787)) (node (lf 66524279119913) (lf 9150404810258172526636) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769429) (lf 107764957872176) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248985277) (lf 9002902902068126203924) (lf 17248985277) (lf 17248985277))) (node (node (lf 417827) (lf 1008913531129298998) (lf 936852083834486844) (lf 417827)) (node (lf 96718788228421268288241696) (lf 8855446057362144362542) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 1044942878508122180) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 801730900873592868) (lf 3440925) (lf 3440925))) (node (node (lf 26941055131685) (lf 864776894657396764) (lf 990906273405534288) (lf 26941055131685)) (node (lf 7315480645) (lf 8855446079352376918102) (lf 7315480645) (lf 7315480645)) (node (lf 7315742763) (lf 7453223273088327909388) (lf 7315742763) (lf 7315742763)) (node (lf 3375437) (lf 7674647266661679644710) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13892968591) (lf 837759151358033948) (lf 909834881834975280) (lf 13892968591)) (node (lf 33538930286643) (lf 1008911876090232872) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 945860936114782244) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 7231862348601457147924) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 107214061076526) (lf 9003056040948131495986) (lf 33537319477269)) (node (lf 138001394393267) (lf 9150512896649229615148) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 1004406082942500914) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 1098959680724205588) (lf 2105595) (lf 2105595))) (node (node (lf 30239724216359) (lf 1116999922454822970) (lf 909834882774548548) (lf 30239724216359)) (node (lf 1613893) (lf 1080969471201902644) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 111063492919370) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 846766897147379748) (lf 3227943) (lf 3227943))) (node (node (lf 33538124849165) (lf 6862972507520915324956) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249052440094292082700) (lf 860288693293219852) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16175194343) (lf 882782497342357516) (lf 16175194343) (lf 16175194343)) (node (lf 3359063) (lf 8560199068592405823526) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 7674674290458467172394) (lf 1204363)) (node (lf 25841409253391) (lf 927836086473162792) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965263) (lf 860277698713649172) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074449) (lf 7231970430594467725324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161436819) (lf 100059182333987) (lf 1098992666072973360) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 783720896652492844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 945860936248999974) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 7231925398996240449556) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730829) (lf 1116999921649516590) (lf 909828285704781880) (lf 121508719730829)) (node (lf 11658630518499585720364) (lf 1008901980485484590) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15101305045) (lf 1004418177973239864) (lf 15101305045) (lf 15101305045)) (node (lf 8657969249) (lf 6936741473815424745508) (lf 8657969249) (lf 8657969249))) (node (node (lf 57727649128485) (lf 1080977173353726030) (lf 9003056050843736145988) (lf 57727649128485)) (node (lf 5973352519) (lf 7822257256844736544822) (lf 5973352519) (lf 5973352519)) (node (lf 6912794663) (lf 120959097602136) (lf 6912794663) (lf 6912794663)) (node (lf 3506485) (lf 936838888352776228) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2885902347) (lf 3309941) (lf 93465736839210) (lf 2885902347)) (node (lf 62125695688749) (lf 1116988373152940072) (lf 62125695688749) (lf 62125695688749)) (node (lf 50033483997203) (lf 1004413777510744084) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662515) (lf 891789697939456012) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 131954482479144) (lf 7453313365971596410930) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 963864884029063212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1004410480452206634) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 7748479269057321205780) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 136350381572148) (lf 7748515319844572790844) (lf 1237135)) (node (lf 516151) (lf 8265006131814288850990) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 1099000917242314812) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 1044925280483147812) (lf 3219847) (lf 3219847))) (node (node (lf 129205167038635) (lf 1008926176385433690) (lf 945866978328461386) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 9150666030031676768320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161833) (lf 7231790286609372577804) (lf 7584161833) (lf 7584161833)) (node (lf 3440961) (lf 765703203366191142) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887652997285959254020) (lf 3539327) (lf 101160975794224) (lf 9887652997285959254020)) (node (lf 92484965266054652776169490) (lf 1080963973643681832) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8929188018558074372242) (lf 1004400584444756004) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 990868890010189836) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537361555) (lf 954870334929666092) (lf 7453376416366379712562) (lf 10537361555)) (node (lf 16711622839) (lf 8855274919476792344620) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 114362027737136) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754267570364) (lf 9002920916466635718676) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 1466531) (lf 927848738104918074) (lf 1098981670956761148) (lf 1466531)) (node (lf 106115624304824) (lf 864791188308672564) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1098986074036666436) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 828752497295687716) (lf 3359007) (lf 3359007))) (node (node (lf 33538124898341) (lf 1080949679992406044) (lf 990906274479308880) (lf 33538124898341)) (node (lf 7315480589) (lf 134153237332063) (lf 7315480589) (lf 7315480589)) (node (lf 16846250155) (lf 8560027917512914272268) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 7674674288259443916838) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1712269) (lf 927848736091652124) (lf 1044942872669356080) (lf 1712269)) (node (lf 33538661834789) (lf 963883575726948392) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610181) (lf 990896932388569124) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 8560027921910960783380) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569877) (lf 878304193596047406) (lf 9002857885863061717048) (lf 51131384569877)) (node (lf 138001260109979) (lf 8855392013067104190508) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 1004411580500721714) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 9003056024455457079316) (lf 2105535) (lf 2105535))) (node (node (lf 56628540203047) (lf 954870336271843392) (lf 9002920942854914785348) (lf 56628540203047)) (node (lf 15302435010) (lf 1080977167783411764) (lf 15302435010) (lf 15302435010)) (node (lf 7852630117) (lf 1044946177043005514) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 7674728330355460833316) (lf 3326251) (lf 3326251))) (node (node (lf 90671650296583557193433100) (lf 837755296490618908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465414) (lf 1004410478438940684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 990868890009862156) (lf 16040943791) (lf 16040943791)) (node (lf 3490135) (lf 1044926379995103270) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 7453331375972059414570) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 1008900880973791272) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 794705) (lf 105013292957716) (lf 794705) (lf 794705)) (node (lf 132507124957392) (lf 846753701665669132) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 29139004465157) (lf 102265520603176) (lf 1098993765584617520) (lf 29139004465157)) (node (lf 31339772796967) (lf 7600842279266732589100) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 1004423674323501094) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956283577) (lf 801722103438393364) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 990895282651873420) (lf 105564055535668) (lf 936849884811231288) (lf 990895282651873420)) (node (lf 12953559227) (lf 7084369475098456277038) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329564) (lf 122607895412792) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105585) (lf 765702102512386084) (lf 2105585) (lf 2105585))) (node (node (lf 1400875) (lf 981901277938794580) (lf 909835983628353606) (lf 1400875)) (node (lf 7047094341) (lf 8265096208204882935862) (lf 7047094341) (lf 7047094341)) (node (lf 15638257831) (lf 14966161496) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 945846087607533604) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11476770955) (lf 3408249) (lf 882803388063301680) (lf 11476770955)) (node (lf 35737416605737) (lf 113254932578344) (lf 35737416605737) (lf 35737416605737)) (node (lf 102158438002440724053245970) (lf 122605479329812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 7674755338759085572108) (lf 16846315699) (lf 16846315699))) (node (node (lf 1761431) (lf 878297596391964716) (lf 828760195219259442) (lf 1761431)) (node (lf 35737953558581) (lf 1116987273641361452) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1044940128319766570) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 7453367392674450538516) (lf 2056379) (lf 2056379))) (node (node (lf 1826959) (lf 878307492667850806) (lf 7453376421863937851452) (lf 1826959)) (node (lf 1564855) (lf 8265069182209072152622) (lf 1564855) (lf 1564855)) (node (lf 140752589668572) (lf 1004413780731969604) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244301) (lf 6936777502612443775012) (lf 3244301) (lf 3244301))) (node (node (lf 129204361715851) (lf 1117015863829921888) (lf 990902974870650954) (lf 129204361715851)) (node (lf 1053955576127045770) (lf 8855446074954330406990) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117024664621465828) (lf 666609717912698892) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3547567) (lf 936839987327270950) (lf 3547567) (lf 3547567)))) (node (node (node (lf 94568470126730) (lf 107212853018652) (lf 882808885621522480) (lf 94568470126730)) (node (lf 133603213631667) (lf 963872580610506792) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076883) (lf 1004406082002976804) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641205973) (lf 1044912086612508684) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627475) (lf 981891932693938220) (lf 936846584934170674) (lf 12550627475)) (node (lf 33539064487979) (lf 7896071249239915102252) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 127556167467056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140753864720572) (lf 9002947938064399990804) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 88255274414894044227608610) (lf 963877535123947578) (lf 7453376426261984362564) (lf 88255274414894044227608610)) (node (lf 1597507) (lf 1116992771199516724) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 1004418178912763974) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 9002839860469435924516) (lf 3178789) (lf 3178789))) (node (node (lf 59927477723179) (lf 6862963500321660567580) (lf 1098993765584666706) (lf 59927477723179)) (node (lf 7315628113) (lf 1004392886252634124) (lf 7315628113) (lf 7315628113)) (node (lf 7584194661) (lf 747674511205515276) (lf 7584194661) (lf 7584194661)) (node (lf 3490127) (lf 7453331373773036159014) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1812111379) (lf 1008913529384468508) (lf 108857557303344) (lf 1812111379)) (node (lf 64324987412517) (lf 963886874261880872) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 1098983323445657636) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 801722100888240148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 927848737299611694) (lf 7748515317645549535288) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 9150548925446248644652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294557) (lf 105015306551346) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 6789149506826970382372) (lf 2056383) (lf 2056383))) (node (node (lf 100067236438178) (lf 981891934036115520) (lf 936856481880997956) (lf 100067236438178)) (node (lf 6912860231) (lf 1008922871206674484) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 1099000918181838922) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 882795694166409252) (lf 3408175) (lf 3408175))) (node (node (lf 103915460059301) (lf 7084387479601361141788) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 945860934504169484) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 6789203536828359393292) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473755) (lf 846770192460939306) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 2483200005) (lf 3408241) (lf 882798991359115306) (lf 2483200005)) (node (lf 131403384938639) (lf 819750793317302312) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206735) (lf 1004403881905946644) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 7674728317161321299980) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 116559171977256) (lf 1044956066809086000) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 8264925065921484406828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 122606687453222) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445854497302812360888) (lf 7231952420594004721684) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270351) (lf 116559171977268) (lf 1044936275599753272) (lf 270351)) (node (lf 106115557073053) (lf 9150404811357684154414) (lf 106115557073053) (lf 106115557073053)) (node (lf 778319) (lf 1004410481660166204) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 801730896981262372) (lf 17249018081) (lf 17249018081))) (node (node (lf 32438747488267) (lf 1080980471888609364) (lf 936857581392625734) (lf 32438747488267)) (node (lf 1477237858288402502) (lf 7896161332227578953792) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 16577781927) (lf 122610311331932) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 1098968476817227812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476885643) (lf 3539321) (lf 97863783039024) (lf 11476885643)) (node (lf 11216124826914795126824) (lf 131948911951912) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 133605092925651) (lf 1098983322371915796) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306159669) (lf 8560199054298754662412) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237141) (lf 837764099630121004) (lf 8117414167024857743410) (lf 1237141)) (node (lf 66524816023607) (lf 7822239236948668891180) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288983) (lf 105015306240048) (lf 6510288983) (lf 6510288983)) (node (lf 16846332125) (lf 882786898073387028) (lf 16846332125) (lf 16846332125))) (node (node (lf 6510092321) (lf 963870386754863158) (lf 909830484728037436) (lf 6510092321)) (node (lf 35737953509409) (lf 8855392014166615818286) (lf 35737953509409) (lf 35737953509409)) (node (lf 942181) (lf 107764958036036) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 7748434241857140441124) (lf 3326229) (lf 3326229))) (node (node (lf 8633859947400709554314) (lf 783712100156768284) (lf 990902975944425546) (lf 8633859947400709554314)) (node (lf 6241787979) (lf 9150548947436481200212) (lf 6241787979) (lf 6241787979)) (node (lf 136355549880550) (lf 6789140486433576091660) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490121) (lf 91266713255974) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1171595) (lf 878297595318222876) (lf 990895278289027120) (lf 1171595)) (node (lf 1089973376620322978) (lf 927847081589604392) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995625029) (lf 1004411579561197604) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 738671705970737172) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 1080971124496269356) (lf 1044932977064869938) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 9150449846254446313516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 134155384815664) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 9002956945263654748180) (lf 1007727) (lf 1007727))) (node (node (lf 11544076450) (lf 1008913531397734458) (lf 891820485607211076) (lf 11544076450)) (node (lf 1614019) (lf 1116994970222805044) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 108864469827654) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7674692301558441803812) (lf 3309861) (lf 3309861))) (node (node (lf 59926672416805) (lf 8855211860285916020764) (lf 127550597431384) (lf 59926672416805)) (node (lf 6241689613) (lf 1004396184787566604) (lf 6241689613) (lf 6241689613)) (node (lf 7584211023) (lf 7674611223571009454092) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 8560172046994641551398) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10134659219) (lf 94560953106467) (lf 990902974870536240) (lf 10134659219)) (node (lf 64325524332597) (lf 981902372551442472) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400518164) (lf 860285396503117862) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305946681) (lf 936830091722620948) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186389) (lf 963877534318641198) (lf 882806689282687032) (lf 103914386186389)) (node (lf 35738222026781) (lf 8855446056262632734764) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321693) (lf 1098983324385181746) (lf 6510321693) (lf 6510321693)) (node (lf 1958111) (lf 7674593222366639472676) (lf 1958111) (lf 1958111))) (node (node (lf 1035927981531652258) (lf 1080971125838446656) (lf 9002956971651933814852) (lf 1035927981531652258)) (node (lf 1035945575865442498) (lf 1080981565829988404) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241445) (lf 1004423677142073424) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 891802892078989348) (lf 3211569) (lf 3211569))) (node (node (lf 846771849111306380) (lf 9150548916650155622428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092566125297862) (lf 990896930777956364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 7453313345080875483148) (lf 62129722695729) (lf 62129722695729)) (node (lf 3408225) (lf 990885382684278826) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 801734199408476202) (lf 286725)) (node (lf 103365704188044) (lf 819749693805658152) (lf 103365704188044) (lf 103365704188044)) (node (lf 1712209) (lf 122604942622732) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991998988336) (lf 8560117989505461846028) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161207443) (lf 107214061027368) (lf 990906273405468720) (lf 14161207443)) (node (lf 64325524299813) (lf 1080987063388209192) (lf 64325524299813) (lf 64325524299813)) (node (lf 117112149942421) (lf 1004410480183771174) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643491687329514818043960) (lf 1098959680723877908) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914386137229) (lf 1080959579020197934) (lf 8560181064089500958776) (lf 103914386137229)) (node (lf 35738221977629) (lf 864786790262145070) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853205) (lf 891817741928415288) (lf 14832853205) (lf 14832853205)) (node (lf 8658034801) (lf 765702099828031524) (lf 8658034801) (lf 8658034801))) (node (node (lf 57727649128487) (lf 981897981551394894) (lf 990899677409542212) (lf 57727649128487)) (node (lf 5436399685) (lf 1080987063388209204) (lf 5436399685) (lf 5436399685)) (node (lf 1892455) (lf 115461539430482) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 909817290588504100) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138699) (lf 3539313) (lf 936842188229836842) (lf 1138699)) (node (lf 8781505959233624260750) (lf 963865983540641832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 891817739512496148) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 882782500026875916) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558702747794) (lf 123156241842216) (lf 6936804531906789441586) (lf 116558702747794)) (node (lf 100617327796375) (lf 864785690750517292) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 1004400584847409194) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 9002839851673342902292) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 123156241842228) (lf 1098979471933669432) (lf 1269903)) (node (lf 1564735) (lf 7822284274044454305838) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 122608163684412) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 936838887815643172) (lf 3162371) (lf 3162371))) (node (node (lf 102816082665643) (lf 1080981571400237142) (lf 936859779073704010) (lf 102816082665643)) (node (lf 58829979639883) (lf 9150548936441364922432) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032805) (lf 134153237332076) (lf 8121032805) (lf 8121032805)) (node (lf 3350935) (lf 1098968476817391652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1946263563) (lf 3383707) (lf 909828284765110320) (lf 1946263563)) (node (lf 32439150206995) (lf 954863182198259752) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605092909203) (lf 105014366699556) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724904574675183108148) (lf 936825695555420172) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3959660571) (lf 878307491996762156) (lf 7748515314347014651954) (lf 3959660571)) (node (lf 66524816023593) (lf 7084387488397454164012) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 122608700391472) (lf 8120901717) (lf 8120901717)) (node (lf 17248788669) (lf 7748542319452104507412) (lf 17248788669) (lf 17248788669))) (node (node (lf 1351843) (lf 864793393975787578) (lf 9002947960054632546364) (lf 1351843)) (node (lf 96718788228421268288176160) (lf 9150593962542034059310) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990885) (lf 1044957722250641476) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 9002812838871671652388) (lf 3473693) (lf 3473693))) (node (node (lf 33538393350187) (lf 954848888546983964) (lf 1044949469739286608) (lf 33538393350187)) (node (lf 5033730061) (lf 9150666042126304673878) (lf 5033730061) (lf 5033730061)) (node (lf 7181262891) (lf 7674584201973245181964) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 8560090982201348735014) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1171597) (lf 878304192388087836) (lf 936856480001851440) (lf 1171597)) (node (lf 31339638579237) (lf 1080969471201902632) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076869) (lf 1004418176631062564) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130775) (lf 7305649324896429572116) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129505521685) (lf 819750800632234030) (lf 846777890921480248) (lf 51129505521685)) (node (lf 103916399583387) (lf 7896161321232462676012) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 882810542271004722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 8560280123490093989908) (lf 2105591) (lf 2105591))) (node (node (lf 30239321546759) (lf 927847087293972544) (lf 8117477227315245695044) (lf 30239321546759)) (node (lf 696389) (lf 1116998268757737524) (lf 696389) (lf 696389)) (node (lf 7852597349) (lf 122609103208522) (lf 7852597349) (lf 7852597349)) (node (lf 3506473) (lf 9002857874867945439268) (lf 3506473) (lf 3506473))) (node (node (lf 59927477723173) (lf 7084333436405832597532) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285802430476) (lf 1004403881369075724) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175194319) (lf 909804095509233676) (lf 16175194319) (lf 16175194319)) (node (lf 3408215) (lf 936839987864404006) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 828755795830571050) (lf 1335435)) (node (lf 61026049810471) (lf 954857684640038952) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223439) (lf 1004392886789505044) (lf 6510223439) (lf 6510223439)) (node (lf 141303419314385) (lf 7305757406889440149516) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7748434236364146507923) (lf 100066497314856) (lf 115454627168304) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 6715398563727063498796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 1004418176765280294) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554745) (lf 7305712375291212873748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 846763051944411276) (lf 107214597963828) (lf 909828287046959160) (lf 846763051944411276)) (node (lf 11658617006051033448476) (lf 1080959575597154350) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123709890928797) (lf 105015709204536) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657969217) (lf 7231889378995314442276) (lf 8657969217) (lf 8657969217))) (node (node (lf 57728185999397) (lf 1117005970372755534) (lf 1098986069003436100) (lf 57728185999397)) (node (lf 7047094343) (lf 7822284278442500816950) (lf 7047094343) (lf 7047094343)) (node (lf 16040927463) (lf 127556167467096) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 8560226089090658467876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033517067) (lf 3342709) (lf 990885383758381098) (lf 5033517067)) (node (lf 35737416622121) (lf 100059182432296) (lf 35737416622121) (lf 35737416622121)) (node (lf 63227623530515) (lf 936853735786283028) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880275) (lf 8560181039900245147660) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 136350381572136) (lf 7748461271151486107698) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 981879282806980652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 1004411579963850794) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 846758099712180244) (lf 2056435) (lf 2056435))) (node (node (lf 1564823) (lf 136352529055796) (lf 882808886963765308) (lf 1564823)) (node (lf 516143) (lf 8855301942174068244526) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 891820491177246788) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 90167201628196) (lf 3285391) (lf 3285391))) (node (node (lf 129204227498123) (lf 1080983770423492698) (lf 8117513259410799607882) (lf 129204227498123)) (node (lf 120410416439435) (lf 7896161339924160348238) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121032745) (lf 7305577262904345001996) (lf 8121032745) (lf 8121032745)) (node (lf 3473729) (lf 801731996492890150) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10537246859) (lf 95668450910254) (lf 1044936275599491120) (lf 10537246859)) (node (lf 92487031301390908245950482) (lf 1116992771199516712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206032956583854226) (lf 860288694903832612) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 1044912086343942156) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537361547) (lf 963864889196724268) (lf 7674737345251296985138) (lf 10537361547)) (node (lf 16711688377) (lf 9150422824656682041388) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961290) (lf 122609505796144) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058959936684220) (lf 936830092259754004) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1351717) (lf 954865386523361338) (lf 990895279363031100) (lf 1351717)) (node (lf 1153027620231151800) (lf 954863182198259764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1099000917779185732) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 8117396144929766834212) (lf 3440927) (lf 3440927))) (node (node (lf 24741897609229) (lf 6420241642551826022428) (lf 990907372917162066) (lf 24741897609229)) (node (lf 6241787973) (lf 860268902083624972) (lf 6241787973) (lf 6241787973)) (node (lf 15772246187) (lf 738667311950757900) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 828753596807315494) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13959807116) (lf 954870333855924252) (lf 107759387836464) (lf 13959807116)) (node (lf 33538661834773) (lf 1008919572671741992) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 1044940127917113380) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 9002749779680795328532) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569869) (lf 864786796906020910) (lf 7305793459875714990136) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 9150539918246993887276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321755) (lf 909832140035276850) (lf 6510321755) (lf 6510321755)) (node (lf 2056439) (lf 6272640672762163413028) (lf 2056439) (lf 2056439))) (node (node (lf 88859811084653856798556166) (lf 963875884313002048) (lf 936856480538820676) (lf 88859811084653856798556166)) (node (lf 125358554259650) (lf 1117005965339246644) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315693637) (lf 1044957722653294666) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 7748515306650433257508) (lf 3391789) (lf 3391789))) (node (node (lf 90673421238059478307651620) (lf 864776894657495068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100948774286038799349235726) (lf 1004411577950584844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 1044912086343614476) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 8560280133385698639910) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 106663500726410) (lf 3342701) (lf 7748479281151949111338) (lf 106663500726410)) (node (lf 96218744414351) (lf 1080958476085461032) (lf 96218744414351) (lf 96218744414351)) (node (lf 925777) (lf 860285395295158292) (lf 925777) (lf 925777)) (node (lf 140753663541456) (lf 846753703007846412) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46732801187861) (lf 105564055535656) (lf 127550328864816) (lf 46732801187861)) (node (lf 30239992635415) (lf 7822203208151649861676) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 1044940128051331110) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641238713) (lf 8560090972305744085012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990895282651824268) (lf 107215269134388) (lf 945857082723811384) (lf 990895282651824268)) (node (lf 103916399599773) (lf 7600878309163263246382) (lf 103916399599773) (lf 103916399599773)) (node (lf 794719) (lf 1098983324787834936) (lf 794719) (lf 794719)) (node (lf 2105569) (lf 8560054952304818077732) (lf 2105569) (lf 2105569))) (node (node (lf 32438747504683) (lf 981901280086278228) (lf 9002920943954426413126) (lf 32438747504683)) (node (lf 7047159877) (lf 9150539923744552026166) (lf 7047159877) (lf 7047159877)) (node (lf 16040911047) (lf 134153237332056) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 990882084149723172) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624254603) (lf 3424633) (lf 936846584397054000) (lf 13624254603)) (node (lf 62125695672361) (lf 116553870114856) (lf 62125695672361) (lf 62125695672361)) (node (lf 102158438020455122562727954) (lf 990896931314827284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 7748542315054057996300) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 94568939159596) (lf 9002839868166017318962) (lf 12282159251)) (node (lf 31339772813353) (lf 6863008545114027376684) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 105014769844266) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315707) (lf 7748515297854340235284) (lf 16846315707) (lf 16846315707))) (node (node (lf 999903581216882830) (lf 927848737836482614) (lf 7748524327043827548220) (lf 999903581216882830)) (node (lf 1564847) (lf 8855364992568851546158) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 936856487451033668) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178773) (lf 7231925407792333471780) (lf 3178773) (lf 3178773))) (node (node (lf 129205167022219) (lf 1117015865977405536) (lf 1044946171204403274) (lf 129205167022219)) (node (lf 1053962173196812426) (lf 9150593980134220103758) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117024664621465828) (lf 6125057699778824273932) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375433) (lf 91265371078694) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1171471) (lf 774708756574732316) (lf 909830483788398640) (lf 1171471)) (node (lf 133602945163411) (lf 1008908577555300392) (lf 133602945163411) (lf 133602945163411)) (node (lf 48933972369477) (lf 882810541331480612) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547861) (lf 1098955282677858316) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698111123) (lf 1008900885470511148) (lf 9002947954557074407474) (lf 14698111123)) (node (lf 67624059232299) (lf 8043645201829859950636) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733439179) (lf 12818677808) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 945837291514511380) (lf 1056891) (lf 1056891))) (node (node (lf 88255274378863047984037892) (lf 981886984287633466) (lf 7674737355146901635140) (lf 88255274378863047984037892)) (node (lf 565315) (lf 864793387331960884) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 122608834773062) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 7231970443788607258660) (lf 3195173) (lf 3195173))) (node (node (lf 59926403964941) (lf 7084324429206577840156) (lf 9003002015344788996178) (lf 59926403964941)) (node (lf 6241787917) (lf 860278797688422412) (lf 6241787917) (lf 6241787917)) (node (lf 7584194605) (lf 765688905688498188) (lf 7584194605) (lf 7584194605)) (node (lf 3539279) (lf 8560136018197622521894) (lf 3539279) (lf 3539279)))) (node (node (node (lf 3422724115) (lf 1080953531236483100) (lf 1044943972181000240) (lf 3422724115)) (node (lf 64324987412501) (lf 1008922871206674472) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1099000915631702052) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 828743699055116308) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 954858789453594670) (lf 882806687940509752) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 8265123224305089069100) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 122607492595762) (lf 6241869853) (lf 6241869853)) (node (lf 2023663) (lf 6936723459416915230756) (lf 2023663) (lf 2023663))) (node (node (lf 1035927981531652258) (lf 1008911880586788928) (lf 945863679793578052) (lf 1035927981531652258)) (node (lf 5302181895) (lf 1080980466318344244) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 114362027802704) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 9002893903664964468772) (lf 3506479) (lf 3506479))) (node (node (lf 95119232770189) (lf 8855301932278463594524) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967755) (lf 1004418175020449804) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 7305712370893166362636) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 909820588183650346) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 4630683653) (lf 3441009) (lf 7674737340853250474026) (lf 4630683653)) (node (lf 855780147877691534) (lf 837765192095219752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948559) (lf 860290892853379092) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 7748515293456293724172) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645553156100) (lf 116561319460904) (lf 120953527566384) (lf 10182981059645553156100)) (node (lf 101717107957927) (lf 8855220876281263800364) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1098983323579875366) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 7748461254658811691028) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 221207) (lf 116561319460916) (lf 101162318233656) (lf 221207)) (node (lf 12953559213) (lf 7822257252446690033710) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 1004411581171810364) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 828752495148138532) (lf 17249018049) (lf 17249018049))) (node (node (lf 58827831894059) (lf 1117009268907638868) (lf 990900775847395398) (lf 58827831894059)) (node (lf 1477237858288402500) (lf 8265096213702441074752) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 15503777959) (lf 1098999268176199772) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 8560280132286187012132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624369291) (lf 3187075) (lf 1098976173398310960) (lf 13624369291)) (node (lf 11216124835161333678120) (lf 136347495333928) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 118211795902611) (lf 1099000914557960212) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306044981) (lf 909804097791148044) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1515671) (lf 878304193461829676) (lf 8560136024794692288562) (lf 1515671)) (node (lf 66524279136297) (lf 8043600165833586163756) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 105015708942384) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846332093) (lf 9002893894868871446548) (lf 16846332093) (lf 16846332093))) (node (node (lf 303139) (lf 963877534855512118) (lf 8117477222917199183932) (lf 303139)) (node (lf 70922862534705) (lf 9150539919346505515054) (lf 70922862534705) (lf 70922862534705)) (node (lf 942183) (lf 122608700555332) (lf 942183) (lf 942183)) (node (lf 3211543) (lf 801730899531415588) (lf 3211543) (lf 3211543))) (node (node (lf 8633913990596238000266) (lf 85765396955164) (lf 1044946171472969802) (lf 8633913990596238000266)) (node (lf 7315529803) (lf 9150593983432754987092) (lf 7315529803) (lf 7315529803)) (node (lf 136355549880548) (lf 6936714439023520940044) (lf 136355549880548) (lf 136355549880548)) (node (lf 3162443) (lf 1098969576328527910) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1433743) (lf 89620667072540) (lf 1044938474622779440) (lf 1433743)) (node (lf 1089971177395601554) (lf 954868679756480552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 909832139095752740) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 6567779561946705330196) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 1116987276527599660) (lf 97863783350322) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 7822347323339725979692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 860288695843356722) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007679) (lf 990873288056700948) (lf 1007679) (lf 1007679))) (node (node (lf 15302172834) (lf 1080966176089964602) (lf 9002902928456405270596) (lf 15302172834)) (node (lf 1630403) (lf 954868679756480564) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 122608834936902) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 846766895805202468) (lf 3326245) (lf 3326245))) (node (node (lf 33538393350157) (lf 9150359765465805717532) (lf 1099005860212703320) (lf 33538393350157)) (node (lf 7315431437) (lf 105012756086796) (lf 7315431437) (lf 7315431437)) (node (lf 7584210991) (lf 765688909715030028) (lf 7584210991) (lf 7584210991)) (node (lf 3342675) (lf 882796793678037030) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10403094675) (lf 94568939094056) (lf 1044946171204288560) (lf 10403094675)) (node (lf 31339638464533) (lf 1008923970718318632) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785989) (lf 1004400584578973734) (lf 121510330785989) (lf 121510330785989)) (node (lf 66527500640313) (lf 81369766428692) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572230805) (lf 981880387217866798) (lf 9002893914660080746552) (lf 121506572230805)) (node (lf 33539064504365) (lf 9150593961442522431532) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241820701) (lf 1099000916571226162) (lf 6241820701) (lf 6241820701)) (node (lf 1958079) (lf 747687704002871332) (lf 1958079) (lf 1958079))) (node (node (lf 26940786663461) (lf 1116999922857476160) (lf 990899676335767620) (lf 26940786663461)) (node (lf 117661570228418) (lf 1117010363385823284) (lf 117661570228418) (lf 117661570228418)) (node (lf 16443547845) (lf 1044949475577888848) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 8560181053094384680996) (lf 3244337) (lf 3244337))) (node (node (lf 103365704237220) (lf 8855419025868775440412) (lf 103365704237220) (lf 103365704237220)) (node (lf 8191291231262545068174) (lf 1004423672578670604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 7674674273965792755724) (lf 62129722499121) (lf 62129722499121)) (node (lf 3440993) (lf 1044928579018031146) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155659) (lf 3162467) (lf 7231952432688632627242) (lf 155659)) (node (lf 1433647) (lf 837764092583575592) (lf 1433647) (lf 1433647)) (node (lf 663631) (lf 1098983321835044876) (lf 663631) (lf 663631)) (node (lf 111225898279995991730552880) (lf 828739304498331660) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013756563) (lf 10939170856) (lf 1044949469739221040) (lf 12013756563)) (node (lf 64325524299797) (lf 1117015860944044072) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470319253) (lf 1004411579695415334) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445145505848) (lf 6789203541226405904404) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572181645) (lf 1080971124630487086) (lf 891813888537444408) (lf 121506572181645)) (node (lf 35738221912093) (lf 927837185984856110) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733455517) (lf 1004411580903374904) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034785) (lf 6567806592340562624548) (lf 8658034785) (lf 8658034785))) (node (node (lf 57728185999399) (lf 1008919577168183374) (lf 9003002007648207601732) (lf 57728185999399)) (node (lf 5973270597) (lf 1117015860944044084) (lf 5973270597) (lf 5973270597)) (node (lf 7047274567) (lf 1044957723190165586) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 8560199067492894195748) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2885787659) (lf 3178869) (lf 9002947950159027896362) (lf 2885787659)) (node (lf 26941189365801) (lf 1008901980485435432) (lf 26941189365801) (lf 26941189365801)) (node (lf 63227757764691) (lf 1004411578487455764) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577896691) (lf 9002893890470824935436) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 123158389325864) (lf 7231952437086679138354) (lf 1237015)) (node (lf 7010591510958326464662) (lf 927836086473228332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 1004403883382341674) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332411) (lf 7231970434992514236436) (lf 8255332411) (lf 8255332411))) (node (node (lf 1564827) (lf 123158389325876) (lf 7305793462074738245692) (lf 1564827)) (node (lf 532543) (lf 7896071250339426730030) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537232) (lf 105015977803836) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3187075) (lf 90165859450916) (lf 3187075) (lf 3187075))) (node (node (lf 96218878664843) (lf 1117010366271782998) (lf 8117504252211544850506) (lf 96218878664843)) (node (lf 50033081278475) (lf 8855446067257749012544) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121098345) (lf 134155384815724) (lf 8121098345) (lf 8121098345)) (node (lf 3375425) (lf 765703199339659302) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1946263557) (lf 3408255) (lf 936849882931986480) (lf 1946263557)) (node (lf 32439284424723) (lf 963870381587218472) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056162730178) (lf 122606552743972) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087123332661300) (lf 945832894810177548) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 6107144219) (lf 927836092177694764) (lf 882803389405626418) (lf 6107144219)) (node (lf 11511308765289750364200) (lf 7822257251347178405932) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8120967257) (lf 122608834625584) (lf 8120967257) (lf 8120967257)) (node (lf 16443482301) (lf 909808494495481876) (lf 16443482301) (lf 16443482301))) (node (node (lf 1368227) (lf 878307492936286266) (lf 1044938474623008828) (lf 1368227)) (node (lf 96718788228421268019740704) (lf 9150666020136072118318) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876163) (lf 107764958199876) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 6936804524210208047140) (lf 3490077) (lf 3490077))) (node (node (lf 26941055131661) (lf 963856087935942684) (lf 114356457766992) (lf 26941055131661)) (node (lf 7315628107) (lf 9150666047623862812768) (lf 7315628107) (lf 7315628107)) (node (lf 16040943819) (lf 7748371178268217606156) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 9002812839971183280166) (lf 3457357) (lf 3457357)))) (node (node (node (lf 14026924173) (lf 864780749122306076) (lf 107758045659184) (lf 14026924173)) (node (lf 31339638579221) (lf 1116998268757737512) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672078421) (lf 105014367027236) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130743) (lf 7674584206371291693076) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537050976269) (lf 878301994572759086) (lf 8560136028093227171896) (lf 33537050976269)) (node (lf 138001394393259) (lf 8043735273822407524396) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956382669815962) (lf 1004410480989077554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 9003001981259928535060) (lf 2105583) (lf 2105583))) (node (node (lf 56628540153895) (lf 927848738507571264) (lf 8560199085085080240196) (lf 56628540153895)) (node (lf 125358554259650) (lf 963883575726948404) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047258181) (lf 990902981514461258) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 7305793448880598712356) (lf 3162411) (lf 3162411))) (node (node (lf 59926403915789) (lf 9150368772665060474908) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 860290892316508172) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 936825693676109836) (lf 16175194287) (lf 16175194287)) (node (lf 3424599) (lf 8560226090190170095654) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 9002839863767970807850) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 963864884028997672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965263) (lf 860278798225293332) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731804368) (lf 7453331359479384997900) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1220629) (lf 100060054863912) (lf 990907372917112880) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 6862972516317008347180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 105014501244966) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 7674647256766074994708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990878240020267148) (lf 102265520603188) (lf 936849883469054008) (lf 990878240020267148)) (node (lf 106115557187757) (lf 1116988373152989230) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101304989) (lf 122607895248952) (lf 15101304989) (lf 15101304989)) (node (lf 8657838145) (lf 7305676355290286866468) (lf 8657838145) (lf 8657838145))) (node (node (lf 57728186064937) (lf 963886879429279828) (lf 7674755370644922777670) (lf 57728186064937)) (node (lf 7047159879) (lf 7896071254737473241142) (lf 7047159879) (lf 7047159879)) (node (lf 16577798375) (lf 127558314950744) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 936838889694953508) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 1044928579286925354) (lf 9597722763)) (node (lf 62125695688745) (lf 102258474123304) (lf 62125695688745) (lf 62125695688745)) (node (lf 63228026216531) (lf 1004418175557320724) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 891789699281633292) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237139) (lf 136352529055784) (lf 828760193877082162) (lf 1237139)) (node (lf 9076653868811560468630) (lf 1008900880973856812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 105014769680426) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 9002857866071852417044) (lf 2056427) (lf 2056427))) (node (node (lf 1826967) (lf 837769597188259894) (lf 8117450201319434911804) (lf 1826967)) (node (lf 1581247) (lf 9150449847353957941294) (lf 1581247) (lf 1581247)) (node (lf 106390194929471083827036192) (lf 1004411581708681284) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 1098968476816900132) (lf 3293443) (lf 3293443))) (node (node (lf 102816082649227) (lf 1117012567442522202) (lf 945866979670638666) (lf 102816082649227)) (node (lf 1053962173398212802) (lf 8265105228598277226574) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803303) (lf 7453151215494289850380) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506497) (lf 828753594659766310) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11610988683) (lf 107215269134371) (lf 101162317971504) (lf 11610988683)) (node (lf 92487031319405306755432466) (lf 927843783054671912) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 1004403882979688484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114405) (lf 76973062422540) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550643867) (lf 963877534184423468) (lf 891810588660383794) (lf 12550643867)) (node (lf 136352328261814) (lf 7600923344060025405484) (lf 136352328261814) (lf 136352328261814)) (node (lf 104575551798932480008470554) (lf 122609640030256) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140754267373756) (lf 8560226080294565445652) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 29140078370853) (lf 954870335869190202) (lf 9003002003250161090620) (lf 29140078370853)) (node (lf 140750441922748) (lf 981884780365135924) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 1004413780866187334) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 8560118002699601379364) (lf 3490079) (lf 3490079))) (node (node (lf 59926403964965) (lf 774704901304713244) (lf 1044950569250914386) (lf 59926403964965)) (node (lf 7315529797) (lf 1004384090159480844) (lf 7315529797) (lf 7315529797)) (node (lf 1126030764498567338) (lf 9002749775282748817420) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440975) (lf 8560118003799113007142) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1204243) (lf 963877533110681628) (lf 1098986069003108400) (lf 1204243)) (node (lf 64325524299827) (lf 1080977167783411752) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610133) (lf 105014367191076) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 747678905225494548) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127537679366701088780) (lf 878307492130979886) (lf 7453367412465659838520) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 8265105209906579554348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 936853737799548978) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 747687701318516772) (lf 2056431) (lf 2056431))) (node (node (lf 88859811120682653817520134) (lf 963877535526600768) (lf 8117504248913009967172) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 963886874261880884) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 111063493083210) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 882795692824231972) (lf 3457325) (lf 3457325))) (node (node (lf 90673421238059478307651596) (lf 1008892084880834588) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 909832137485139980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 76973062094860) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 1044926380263669798) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1409392645) (lf 3285391) (lf 846770195682263082) (lf 1409392645)) (node (lf 131403384971431) (lf 1116987273641295912) (lf 131403384971431) (lf 131403384971431)) (node (lf 7584096337) (lf 1004400583371014164) (lf 7584096337) (lf 7584096337)) (node (lf 1153054011731804368) (lf 7305793435686459179020) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 46732801122309) (lf 107215269134376) (lf 7248478256) (lf 46732801122309)) (node (lf 93696104730989123407855654) (lf 7895990184446622285868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 1044957720237375526) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956185273) (lf 9002812830075578630164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270363) (lf 113260637044788) (lf 9002956965054864048184) (lf 270363)) (node (lf 12685107373) (lf 7822239238048180518958) (lf 12685107373) (lf 12685107373)) (node (lf 778331) (lf 1099000916973879352) (lf 778331) (lf 778331)) (node (lf 2105537) (lf 765702103854563364) (lf 2105537) (lf 2105537))) (node (node (lf 32438613270539) (lf 1008922875703066708) (lf 936857580050448454) (lf 32438613270539)) (node (lf 7047159889) (lf 8265069192104676802624) (lf 7047159889) (lf 7047159889)) (node (lf 16040911015) (lf 134155384815704) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 1044925280483475492) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476787339) (lf 3449251) (lf 97862440861744) (lf 11476787339)) (node (lf 62126769446957) (lf 117653515960360) (lf 62126769446957) (lf 62126769446957)) (node (lf 102158438020456222074355730) (lf 105013293449236) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 909804096448970764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 107213926858796) (lf 7674692309255023198258) (lf 14429642899)) (node (lf 66524279136309) (lf 7084369473998944649260) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401685) (lf 1098983323848310826) (lf 5973401685) (lf 5973401685)) (node (lf 16846250171) (lf 882786896731209748) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346525) (lf 954863187500105782) (lf 891816087560699964) (lf 4362346525)) (node (lf 1581121) (lf 9150512897748741242926) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 945863686705791044) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277077) (lf 7305712384087305895972) (lf 3277077) (lf 3277077))) (node (node (lf 6862972516324592599178) (lf 1117024662070427760) (lf 111057922883658) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 9150666037728258162766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957033582820) (lf 6272631652368769122316) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424585) (lf 990883183661023270) (lf 3424585) (lf 3424585)))) (node (node (node (lf 3154239499) (lf 878296495806578716) (lf 936852081955274800) (lf 3154239499)) (node (lf 133603213598867) (lf 1080966172666970152) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610195) (lf 1004410480049553444) (lf 64327403610195) (lf 64327403610195)) (node (lf 1117027414004498644) (lf 6125057704176870785044) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550627467) (lf 1008913530458210348) (lf 9002956961756329164850) (lf 12550627467)) (node (lf 67623924949035) (lf 8265006130714777223212) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139091) (lf 14966161456) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 8117513229723985657876) (lf 1056887) (lf 1056887))) (node (node (lf 88255274414891845003001860) (lf 981891933633462330) (lf 891820484265033796) (lf 88255274414891845003001860)) (node (lf 614467) (lf 954865381221548084) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1004423676470984774) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 7305757420083579682852) (lf 3227941) (lf 3227941))) (node (node (lf 33538393350181) (lf 7822194192156302082076) (lf 1044950569519480914) (lf 33538393350181)) (node (lf 7315529741) (lf 1004393985764278284) (lf 7315529741) (lf 7315529741)) (node (lf 13429734148749317144620) (lf 6936741460621285212172) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162451) (lf 7674728331454972461094) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5570207763) (lf 1080971123422527516) (lf 936859778536783920) (lf 5570207763)) (node (lf 33538930286629) (lf 1080980466318344232) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 860280998456541222) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077785) (lf 846758097833033748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736230924) (lf 954870335063883822) (lf 8117450199120411656248) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 8855419034664868462636) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321749) (lf 990896933328093234) (lf 6510321749) (lf 6510321749)) (node (lf 2023647) (lf 7231871364596804927524) (lf 2023647) (lf 2023647))) (node (node (lf 126455515504802) (lf 1008913531800387648) (lf 8117513256112264724548) (lf 126455515504802)) (node (lf 6912925767) (lf 1117009263874179124) (lf 6912925767) (lf 6912925767)) (node (lf 16443580645) (lf 122609505861712) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 7453376408669798318116) (lf 3522863) (lf 3522863))) (node (node (lf 103915460059277) (lf 8265069172313467502620) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 105012756414476) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913457) (lf 7231952416195958210572) (lf 62129856913457) (lf 62129856913457)) (node (lf 3318163) (lf 936842186350526506) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 4630814725) (lf 3457393) (lf 891806190613872682) (lf 4630814725)) (node (lf 1071961176664260774) (lf 864786790262095912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16175079633) (lf 1004406080929234964) (lf 16175079633) (lf 16175079633)) (node (lf 7852679219) (lf 882782498684698636) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 117658683621416) (lf 127550597431344) (lf 10537312403)) (node (lf 135802102669491) (lf 9150368781461153497132) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 1099000915765919782) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521933496) (lf 828743701202665492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 188431) (lf 117660831105076) (lf 1098979471933505592) (lf 188431)) (node (lf 12953559197) (lf 8264979110216524578862) (lf 12953559197) (lf 12953559197)) (node (lf 1827035) (lf 909832140706365500) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 846766893926055972) (lf 17248952545) (lf 17248952545))) (node (node (lf 90068884532267570048622626) (lf 981902379597906006) (lf 1044943972181147718) (lf 90068884532267570048622626)) (node (lf 1663051) (lf 8855392024062220468288) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 127556167499880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506491) (lf 9003001990056021557284) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624500363) (lf 3219847) (lf 846777889042399280) (lf 13624500363)) (node (lf 11216124835161333661736) (lf 837769590141796392) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 120410819158163) (lf 860278799299035172) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528305913909) (lf 9002920912068589207564) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1515669) (lf 864785690750451747) (lf 9002857882564526833714) (lf 1515669)) (node (lf 35737953542185) (lf 8264961094718503436332) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901719) (lf 122607894986800) (lf 8120901719) (lf 8120901719)) (node (lf 16846135485) (lf 7453376399873705295892) (lf 16846135485) (lf 16846135485))) (node (node (lf 319523) (lf 981891933365026870) (lf 909830486070214716) (lf 319523)) (node (lf 96716463925156082222497824) (lf 8265105211006091182126) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 106994141370981130044981282) (lf 990899682979577924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 8117369123332002562084) (lf 3375389) (lf 3375389))) (node (node (lf 8633913991695749628042) (lf 819740897712603164) (lf 1098989367538319434) (lf 8633913991695749628042)) (node (lf 5436432397) (lf 9150666041026793046100) (lf 5436432397) (lf 5436432397)) (node (lf 1925227) (lf 7231862344203410636812) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 6936777503711955402790) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1695887) (lf 107212853116956) (lf 103361341259824) (lf 1695887)) (node (lf 1089973376418857106) (lf 963875879145439272) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 1004413778584485924) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 6789140490831622602772) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 1116999921515298860) (lf 1098976173398622258) (lf 1286173)) (node (lf 103916399648939) (lf 8265069181109560524844) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 1044916484390453268) (lf 974959) (lf 974959))) (node (node (lf 125355869642914) (lf 1080971125435793466) (lf 7674755369545411149892) (lf 125355869642914)) (node (lf 1663171) (lf 963875879145439284) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1099000917913403462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 8117414159328276348964) (lf 3162407) (lf 3162407))) (node (node (lf 59927477755949) (lf 783712100559470620) (lf 9003056064037875679324) (lf 59927477755949)) (node (lf 7315628045) (lf 122604942131212) (lf 7315628045) (lf 7315628045)) (node (lf 7449731119) (lf 828739301008605196) (lf 7449731119) (lf 7449731119)) (node (lf 3424597) (lf 8560181054193896308774) (lf 3424597) (lf 3424597)))) (node (node (node (lf 12013707411) (lf 94562496643112) (lf 111057922768944) (lf 12013707411)) (node (lf 64325255864357) (lf 1080981565829988392) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206611) (lf 860288695038050342) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950943320) (lf 990873288056373268) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914386186381) (lf 981891932828155950) (lf 7453376419664914595896) (lf 103914386186381)) (node (lf 33539064504349) (lf 9150666019036560490540) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890978005) (lf 1004406083345154104) (lf 123709890978005) (lf 123709890978005)) (node (lf 1827007) (lf 8560036937906308562980) (lf 1827007) (lf 1827007))) (node (node (lf 31338833174565) (lf 954876381639639118) (lf 1044942872669519940) (lf 31338833174565)) (node (lf 126457663250626) (lf 1008926169741606964) (lf 126457663250626) (lf 126457663250626)) (node (lf 16443547813) (lf 1044957723055947856) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 891802893421166628) (lf 3162419) (lf 3162419))) (node (node (lf 95119165653132) (lf 8855446047466539712540) (lf 95119165653132) (lf 95119165653132)) (node (lf 8781650092566125297806) (lf 1044940126306500620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 7748461250260765179916) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473761) (lf 93465736511530) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p32145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c91f5267853a45ca932c1f52405498e01a83b0a4c31484900925f802a032c09a525d8f4e1dc6422877081df145429680ef24b71fec3a0c8410e81483e90787caa4a31abc356855e82ef051c0bb51a9806a0eca8b9c14702f141de84483c320ed38ce719917324a2457a719ce33078a0f0c7224e33a3520f747195255865e0d42929c6b10a121b3a928c3cb0786386a925c5dd045e181a90bc52300c6485a8e5c035076945be8b7917307b639128b7c3d907be386a721ce4323960f748b752498a2a04ec91f852d248b1ebc400c8031001490e19582b9247f04ec1a3523d8d56032416d52398bc21c0291bc6510d99489e31a808b04b9443e13a847500ea026a806c56902ad1d9e01d85510a9e152c0df873781a60052396c5e70c2905560aa911b0af243d488e83cf221e055488d857921ea44741ee924a8d471acc380469f8d461b9434f47278e261b220aad11d02aa1c9c7a5858124a643d2395c5470a820dfa393c15524a216840a68583246e1684928814d0b06055491e911f0ac2442c01a8e0100321cac3b387270ea6490c9308273215d1cae0aa910b006a380400c803f201a170c2d09251029a160c91e813d004a447c2b0854703460b4491f87590e5a1cdc1ef911906d2114423e848b222a3a7c03b8289244e026a0aad251223e15842a485470a8648e47a5813d24be497487a911d002a496c74f801b24921cac7e6858902aa1d4c3ac87270e5a201c92283570b8214fa395d251223e15242a392391e96005492492550e554916922910aa493187430f9115011642ba239c4730c891cae91c8f4b24b63a7c00d9251223e497c09e856102ae1d4c39388070ece1d6439685490a8e497487a8015223a1504687872b201a170c0e7924922160d5c016853f0342161c103910302f60e041b4843d245d49262b085470a86491692283b48e5748e47a5925b1d3e006c928911f24be04f42b081570eaa1cac3bd925d249243d292cc4510131492688e9259223a15242a192490376412c103823b8bf608ea924d251223e15842a392632491496e91c8f4b24a2447c2a4854724be497487a801500fe42bc30f8561223a496c923926388a20da292dcd0d1a1e498492d8e00a4c304f400c81e702b1497e2a48547051209cc74f90af00fe005292ed25d0eb21cb439b92391e96007c928911f0a92151c00a806f24be3a7c23a8098a4bf01bc3a987270fae0d54928911f00fe020485791150c3e117c219849d24bd497691c8f4b003e04f42b0925502ad48e6928911f0a92151c88e801524ba48e40e0806f0b0243d41aa911d0ac2151c2a183dd1c0207d480685c30bae203c39387d707860f648859119076a132426a911508be187421a525f8a8e15041c48381220549762a4815aa4b7019403d525785ca04d2408c82f1021055609f9251223e15842a485430b023d2c88e818102aa055c0e081cf03ca09cc92b900ca4a3494488e525983b6412a92bc1bd21ca0b7c85752558316412a929c3c307ba442c01a8e00a4a315f487a83dd079e3804927c06b221d493603d8014a49701ac7005245a48a11cc231911909aa4452924c289003604f40e09231248f1d64396924590521912921c579223604f42b085490a8e15142a08d0d1a1e48c48f381591d3e0604142807f1f9a097c12e90e5054a05dc170801500c204d2920c67101720aaa91fc545001a002c2be8581223e3d2c00c815904e6097c857523d839e079c80680331c0148de88e92370796380291bc5811e9648dc74f8d0d1a1e48d60189234a46f44742be911f027a0d6c00d8289246e3804019900d06d2073c22892310eb21cb439b83c7223211f488a923b80ee026291cc5fb209548de1e5911ca46b00bc919c0bb02690db62ac854506d948c62b9828902b148be33880b9095d48b604d922b8eb248a640b8736a44f006409e845101d24464244847d223e4454144807702b248963ac872d0e6e0262911c68b0d221c02910c5e50c29487e2f382228a6f147429b521d86be487230cc593054205e2309c6130dce186290ec5cd007e0eca03dc07d00f604d290dc5791f4148663bf883d104d485e2f883fea42b0cd411046d38a4617c420146d18da21b8c36951ef829647ba909c52307fd48468fe8134a41f211440c47bd907a1ef20aec14502b91f1e41087c6a40b0d6c9024005907a1d9a000c0050002170c0d0520d816604d23ecc72d0fb1482e2bc920686d70d6c2c0836aa41316049014761907e1d828c4c57b0b024622903c35b06d548162be848f06d9087619a821c8ebf20f43af5203828a057a900c0b7002947fe05a8014a3fb02bc00a434f865e0d3a8fdc6b101a2138a8fcc311069d0d161938344a3ef01fc12e4b9197220b0415982bf14992e468fb8b91056a299a8fbc2b7058629026ead1f51baa079c7ff51f583b607640e18ddca3e736e479681d51e0947c67cc8f2703c237226e7cfa51e5e07846e74df183ce076c6f851ef80fe18ac12e51ed819a03441da510d8dd21b9c1ae835f080543be8f6910d07ba43ba8f6c3cb078a43ea8f5c3dd225147a60a3854f02f5479e09e8154a3cb479c8f291e91eca099485f51e7a3ce09ec13182771e8947a6134827f1e6547968f291e7a3ce09bc1428f30a3cf3d4c13590b4a3cb3d1c852827321d53b5e22a84651dad478e0e981df03ca3c128f0c13b0685) (ReplayFast.packedGroup 6 0x54609e8150868f0c9c1a3420f865a083a0cfc141033d068e0a081a2834305040d043ab86ae0eaa296c5150a590a6e195829a82df04fc0b7416d827e05b2108c32d04210a5e195829684270cb41094157827a055a0a9c13d02a5056609e8158849f050c12747b3864e47821a1c32706850d061938340867f0c9c19f443386b210ca21bc359086d10c61ac8430899f145c26744d38a2e134a1f7c51b07dd133628b84cc8e971ecc3a547b18f661ec23d0c7b30f411e563d987948eef1ecc3bb4121900604823f0c8030fc11d1e40187468f93200c3e447d390061f4a3ddc8030fe91e9640187ba80131e94004475d8f4a1d723c1c7a50f051cbe3fb872e8fb71fdc3ed48179042207a3e8c8210fa11ee641087b88edf20843b747df906e1f7a3c4c8370f111f9e41b87e68f6f20dc3db47ef90821fba3e2c8410f891e6e420879a8f0f21043c3476d90821db2403c845100d1cc642287308fdb21143f647e3908a1f8a3e5c8450f951e6642287988f1b21143c6480d902e20a23d1c8170f451e5e40b87968efb20bc3be4733905e1cca056c83f01591dee41f877a8ea320f43a84725907a1c923ebc83d0fad1b8642586e09017211c370480990921b82403c8430dc114fe404853e8ea3201c29f474f901a14fa3a6c80b0a7d04863a781208e971d44090473d8e9a0482398c74b024102b639e80ac80131cc4004472f8e5e0022394c72900111c963928008a5f3122c1b342d986520b6216dc32905b50b7619482dc89a3145c26844a58a321292253c519094d0fb628d83ec87d7146c1f543f18a360fc221ac359086914ae28a852a8a4f145429345298a2a14a276bc46d1dad4b9e09d92e6a5a30cc496852938a424a4a954c33125514ace1b092b2a4f315e493c523f8e1e48fa016c5c50059498e1af9262a4d718d493551cb86be472a91ec329247946a61af91a8a43f0cd490f521b8b02486a8fdc50923f5087e19a821e844b0cd4112415b828a056a201c523080506de0a481b6837705240dd41b9829206e226fc51f09bd0da61ad836886cf0d6c1b343b786be0eda1d8c35f07610ebe1af83aea3ef052c8fb43fd8a460ff21fdc52307f51006291840085530ccc15442ad86660ab2157c333055d111e1b0844685e70cc417942ed86620bb20bdc14702f506f60a481bc84b3052c12c425d82960972227c361089d11261b0844882e7051c0b9438186ba0e02259c521096512c629084b0895f148425742ab86660aaa8fcc33123f109860a5826084b7052c12d425f8296097a0dfc149037d0dfe1ae837e86f70d741bd437d86ba0df21d9c35f07650ed61af83b4889b0d8422644ab8a4212aa256c52109590d36197834c8a67147429944e78a3e139a271c51f09c5138628f84e089cb147c27251ed86be47b2298c51d0a6114d628e853487070d741c152b785964ba2956c36125594a7e0a4929e8abb157495b52418afe0572917c521245d489e0a592268c330ccc9204221828e18620bcc17302f2165c11052f7810202921a8c32f017e0d4239cc7f70e72026297ac19516b54afe05992be8fd7200c3f54791906e1e42979d21904994bc62f3861084371c0410d8134870716741c152ef80c20052976c54724054bae2a78176a5d30ccc33380b105554b9e28a870f0a554b962858532a0b739fc82d80e71bd54b8e971845708de11ac75a52e185f64b82971d2e308c6117c75b52e39daa11d48ba444b86c2112a970c4f925754b7e19a805d243d4b760a281790a82480a96dc13705f6031407852d981b2016c09a47e58e0e146496984250fda1fbc42288410ff21f94942811909494b5e38384c309f2475496ac1390e93201407887b30e914aee09d92baa5a70324355842509a14b4635982ec8a5f145429752cf898612e453e52cd8b2616e2965d17f1dbe11c48ec52c98bc617842af42a7866602c415352c78ffa20d641b8834a3ab145409c84f90a5538fe1e183dd1c7d461e75e918308b245ea773cee7230e11848ea52c58dca1bb4364444b8c6a112a961c36106b6125a960c7130d954afe290928902f219b425852bd987a36242308d4ca12741bc74284612125112e045844aa5771454387852b248a0d1295cc97d05f6258a95bc54f02f14ad628e87150a650bbe19882ee8ed71e943b552b381021132958d2ab02f14abe1308015035e035c17852ad8a3e148422352ab8b36165c380424d828609326dcc1df03d236e2954c6b305dd48e63899238a54f0d8422552a581620ab20bac1470b2605d2178c33105e14a8e19886b305e14a860678112a53f173401f81bca53b01440364223866a088a1a5c32f0695057e0a2857f02bd4a6e10f92998bde17ac2af52978e460d4271cce39252e38841e18e50a52f38e494b83c11c494a5e1e38e399c7a38e41ec8e18a52b1bb437186a0a52702cc257529187920f148c2402d828200b40d1528f828a07e40af528d80ee006c1448463244a48c2945c7f70e711cee3d2873aa51316748b95287812a03c2942c4c30a550ffe28e841b00be0ffa941c32f0e460d32940c723069d49fe02e806ca4fb0c7c93dc717069d49e62bd8f72a4ef3c842fe8f6aa4eb187c2378075013209343bf8734a4e749443888700a4e30d742918521070549be3918536a4db1a3c34b87008eff20f43bf526b8116113a14cc32b053149a62bd9202a47f)) (q (ReplayFast.packedGroup 6 0x4e045b285db26460bec5ad8ddb0faa1ddc9c1535780b21e9c3b8935726b94e0630181912501180e3018b8926fa4dfe5b2823914794de60d292a2a6b7034c99b5275a6f22aca301cb870c0604ec5b2813926fd180e5c48b87270227c49be8b650e164d6c55985d50c060644496892b1046209440087b10a5a48e4276927505f22e0c026806716b6147c06891fb0d620cc409a82ef23fe489a9adcb89170e4e044f8937d16ca1c2c496892b00a249d429688050f624d6c587833500ba28f44018b53016210842919387826a4e1606580cd00294d6e385852d0ffe205c9ad5275832249d29c0d37d16ca1c2c27d852d26221ffc17d8307102e2d6c5598191270a2c3c0d29380a70b1c2c9adc5dd26b6181a9c1c191041e064c9c0c06b040149d627484ed24e94dfe93e89f08c074d6c301537d832249ea9bdc0b309614de611a8a3ca6ef0644950811316b6030c0688b8326c64cf49bac7ef0f994dce06792a2a6e30644276925317054dbe8ff91eea6db1b9437686cea5eb177c9ae8ddb25e94dae6f58de3078237929b4c19109da2e0c3899252a6cf0f1483653658cd21c029b1c3a126c3177c1f7462f8c5e1c029afc721069d4d762ef820ea6b716ac51e53598f5e2004297531b819e4c6a83dd07b07b60f24831507ba0d20f1483d5275a4ea044a9abc19304014d5635885010d9d4d4e06282fb01e5089637a8224a637069498d93518dde0bc29a7c71f0a694d362be8366a41b1484906534b8b424bc29a4c7b90ffd4d1e04f8014a68b1f9c25353158e2a4c529a1c41b0eca2db29a0c4cb17054c0698086049bb71acc6ed533f843a088c2f581bc9bb70fbc1cf83a1170614046ed533d8d560e84269533b80b20fc299cc6b909cd4cde0278014a66b12ec1b8865f265b02ac25342578d6a034c12b82f2a62717741189312a63f017498dc1a524294c4e99193070c09376e06d84e483db079c6ed4191a63e2e1c51e82f5032227c418f832116ca2acc119931a83234cb40f6871303224c7c5c38a3d05ea04e427d931316ca1c3c988852d031220143d887b2a6274c7c5c384fb02724cb40f682f5063a0c4c5598b5b00920314079873f0e821e643fd852d0daa4c4a999c1bf03fd4cc6119822d15662c3c997c05d25394cb698f8413170d4c4e16e8193032a4c4a995c11705b94ca620f9326a63f4c7c0f693278e3e14da992c59302ed4c7e20f81eca613143c29a530581a2139240dc5db07dd1db62ce838083db07b437386e30e062e2451e82f50eda2e1c20b93050d8a1c5c9848b6513e204ec988831906420d142768ab30f5a2e0c2ea881701a2181427285db0bba4a7c5b68b0f00c648523b6c71503d91826051810e83df1bd425841ed971228f417a930503da27c418f931f16c907b651e8b89260a16ac20a82f503da2d9438693230f4e1eb43cc88170c06492c30385d5161e1b6c2ec85db15662db418b806316b6031416e8193242907b618e8ab300920c74559831316b60bd451e8b89260a17542d584150c06206c3b681ef032a2c3c0c988190ee207b490a85ef0b76427a301c6090db2180a991c13726414c2617a813909f614b498887fb16ca1d0498453218e1a0d12313c6270abd07b602a805d161e17740ca820e83d704ec38783450f521db40f581ed07be0f5c988419185ea064418f8b65147a0c845598233263f4c5498ecb87263704ec38783450f5e2004209852f2622130425d84ed16ee2df45c193198a4210e48fd531780ba485298ac50f0a6548e6387834483e31954364419193e206445c384fb03e11dbe92d80f283e327c40c88b8702720bd491c841326222d9418e831315662d6c02480c501e61d143b781f103d617540c9819517124c4e58792d380ba4b4a988c70f068a4c3e922852ca61b1b54296523993e206445c38413147a4c145c4930d156608cc91c822716ca2c3c92a92f105924aba986cb8702720bd418e831716ca2d6c387852d0ff620143a087b125b60d0c04782b105722d4c985c0b101814c2618e831315662d6c0249303818a03ca97ed06907a237aa948c03500a51f261e78de2832327c494881908ecb176c1b883f0832314cc29b8a3d2606142c5bb83650a022e0c202841f08362e245b685ab07424bf45b2831d24aa2acc158804903220f8c3e48764a5fb0bd409b870d25f94c1e3d88824a6074c145c4841f0e5a2c3c116822726054c1611c823526072d9418e8ab2a6034b9429752ff86e20e6a97ec3450f5a205c51e853725f7101420f841b17122db42d585db0c0d4b964008822a5b301740d292d38bce485295fc5f124294ac611c841f17114abe2c99172a1274b8c84952a583f2056a94dc57906cd4a5e1979296a52313a4299476b8ed61d3a946c57b02b94a1640387f8a4eb03445c1472f8e5e1d32924c1211011490e2f28400a473089c11a8b0f25be2e2291bc2dd0f422012918c08b0c6a097a8f0c14b255d086e19a821a82f3051c0bc5187828e4afa3f2c65b0fc945be19992a4a21f0cd494d500d828e4ac2721c14324e903be09c80ee9b734b8c8c3484b8e0e4a12239c56b08e521261939248908f45bc72148458a3a4b92421c51f25b1210628b92d2907f0f2c948483d8d5e48e241bc1e51b7120be09e928c90531c8430a4821803648c240fc13d2019200e38792428fef007488747f58e2248da125c1430495) (ReplayFast.packedGroup 6 0x4e7c06582cf0cf231fa9cfc6eb0df21a629cec6eb06661be4197939518f64e7461f9241193a09a463f815d059e15ec34c539da72a31ec9cdc26504e231fc05f8c0ea73308b463c539586620ccc9ca5397992a1a5464e539584b62d942a2862b181e057464e8289187d4e4e199833502e5490e20e9242888b15341bf8444a72305240a3821e888b1114259538f884a0e8427891ac8c5f18cc31752ef8cba090c15b82968c070054977860282a3006c0a8538d8afa481a9c5c71f083e14d29c4c0b30a661b94258467f8cb612fc33f53838dce14da9c0d2c70d114d8602c9360a6ff1b9437a8610a6fb1c44328869ca6f31c6c34e537780b600529b9c71b0a654dc633782aea34f13b41d08409234d4dbe32f80ab05354da63cd880aa6b71d743a753578e3a49529a2d345031e06247d053459e5a063484f524d8066052492653438066014a4fcc419081a27e29a0c139018e13bc998c76f0a5516f609c85bc9bbf377c0f381e11e55377e6f681db1b9536ee9988ddf03b636ea998c1e703c23c72993ce0703b23d42991cfa1213e0764729531fa53e0524273803b01aa06f42aa8014a3e347c498f81e703b637a298fd09703b2393a98ec0b909654c4632d8682a37738e441f916507ba46ea042c089010a04d28dbd1b71c9e0f148c045318a1a14c2984c331019e04d297dc0cf05e12ede5db8bc6a5eb17c40318400a57f3c7c6f081cd1fe528f60558a3ca5632d948f25239832a0be435580c924720b743cd87a8841f497410752a3837600dc019806ca5430c649b95275881a2cda83ec13b247141de20b8bb788122eda82bc0cf25514126954879f8c56195a2dec0c50d5613bc16e879f01e516ee2dd85410b79411606793789bb702ac32f81210f260a62666c0a100292e2621c84ae89c7138c06a8258956717c455944e3a44e138c12d4b878e4614ca5bec5cb0379138e31984e296ef1f443ff4b6d848648f25b2c07f04b12d6e05c84b0961f4bbc11144e186c20d7c2704ab380c6088a51ec65f053124b69a287ce92571d2c3ea480381aa04d23ddc09501ed1e7e3a3879e8c07069c90a41918f761e7a0b8c063257d032e0b88b89019610142098b7682e31054065c1710196180c0c88b65266228f20c8c0cb03224d7c40192751711140e09d93108197180c0b88191125a24ac6668ccb20ae200c559937d16ca0be45ad80cf0d660bbc95180cb009a140c0dd805d026a020c00a40cb819601b24f8c05b00d9200e0c8860300a205c494e892d1256032e02d80ca8c070644401927b16ca05c4301937f1711180e0c98603161d200e4018b7c8e6f035c39b480396da200c4f8819124f62d9417d8b5b02e2332c666892d1256013c8fe806526b604d25c1d07720c9200e4f8819124f62d9417d8b5b02e2379c0768803170e2d4e38a8536900705c4359819124f62d94496892b0e1e212451e82b916a601b4092805b10060bba5becab313e205c40c8927b20ae0c1c5b24b77a64e2e1a5b6c1710322415a412c7e70ff9206678881e520491dde3f787fa8eeb0d14313c0f30e8e1eba281c543240642240f28f2488f31c5498441938e261cb20b8c50302e206449af8b6503262acc1198a3c8327140c0c8892d1256064c0288479161e179c02e9215034e032e00a80cb013e043223cc503083e2e1c0c8935f16ca1c3c09d819326d214b43fc87cb0ffa1f7c028841d16da177c02c937726c60fbc1f88b83073e0dbc1b880d10a0e2df40868b77011e13041b284790846139c37684aa8327140c20f8b8703224d7c5b2813b0e1e10745b6892d125627c427d852d0ff21e643f68775161e0cd42f3805d25b2487c90a8b5b032606a406282fb267a0b745c186a50a3e1c4c960870125564bc42bb86268eeb140c0c8817126be2d94301c22d147905c6281841f170e06449af8b650276140c20f8b8703224d7c5b2870f083a24b449581711566180c4f8877705f22d6c06792a90d664a8c90e8775035e28f44018b53059e489c15c84e7209221249a090449007094400a477583222acc281841f170e180c4f8877705f22d6c06792a303261c4c387841d16da2c3c2ef8059041e1dd49b888010a591dde281841f2639180e27d8307262105c6281841f170e06449af8b650e1e180c4f8805126d214b43fc88050f961ec43bb8b0f00ba487c51e880316a61c4c0b892f1040a15ec2dc47778a0610745b6805926c64ddc2848b828c07140c20f8b8703224d7c5b2870f083a2db427d852d26221fe417d87710f962d6c96c8b0f00b24d8c9ae8b830326036c9514503a7022d942818603256228f2281cb8927022d9438686030eee140c3e5881925f628f2281d38116ca04dc4f8811b1712180c20d8b6d0bb64d0c1f883ef16fa0dbc1cf83a101662e0c25880d10a061bb4272477797124e045b2870d0c06106c5b685db0a3a0644496892b0eee2c3c19a805d1bb62acc2ea8605104a1c543d89321060e0be44f88b5b0a1e033c95086b3026a0bbc088804d26de1b326edc60326461ddc5878b8927022d94386860308362db40c88a3d0b564bec41287b126420bec5ad931f034a17bc95185bb01b6035c5c183b1074241f23bbd38116ca180c20d8b6d03224bd46ed877726474c544f852f580b22e2438685db15661754302882310321f4c3b892f49bb701ac9ab47778c06106c5b680591712))) (q (q (ReplayFast.packedGroup 6 0x350c34a8d0105260b1a015c01b04d62f242b781e510261d4c3ac8757000a1dfc3d18811005632a49ec85bf0a96330c2eb85fb0bea16cc6a1402b80ea2f5419282d30b86067c0d1824f06160c3412585d7041a082c01586210c461c340718295249120ee003824e90272f540ab815902fa07040e593a119411fde1048c128e770cc439d8813182a09ac5ab82d30fed204e2ba801f06620cbc1418b5716ba0be417d81590eb64a2c04e473b8e7630542368cf28e771cec3fb846d10260f0c6c84813995e4efc6b147f798221d369df8c29078630da39dc26b05a60cc41998b4917aa1ce619a8b0302c628ba2b6c7b1107511ce2648c4908e61cec6058c5104da31545ea8331066a15b462182d30e711cee2648c550e9a02fc6264739a7862c0a2b6d3bf18ba0f0c637447389923154624874d189a11cc631862517a2204c05f8c0b18de15b43fb8c7304ea1ce4322447397a21bcc37584731816041404080a5090e1204364447397a2204c239882b0fee31cc30f82750e7511ce945847318e61fde3638c6b07b231ba239c331065e09d43fb847301be0c8a39dc5710c8911ce30f8571003a0d545e88bd5027e07dc6378c430b861ce42398c6b0e761d3c2c583cf078631646308c5d07e600d426a83b08e7701d439d80988e73007403a87391055204e4098c6308a24f34635810b0d8e31cc23a92f718151d365e8874d18922c4c628826317aa0a4c199832f16960ce46224b1398922f54149833106660cd419793cd18d61b1c0858c73064609a40fb8b012786310a409c45518cd1f6e1988333065e2d245a582fb13d11d363a6856d18dd1d36624874d17a2302c3ed8bd505260cc41998335065e098c1348c5118e6041419181f7188631141048b13162e0b043288b1a8fb7302c5ea829305621bac37c881300f2318c3ed8c7318f6319a409cc0b17aa0a4c6d2881318e64e5c6c2481397aa0a4c4095397891a0f346354da597a201ac6304d8586662d32409c61f049a1dfc41386430cf6319a3edc333090e2d323a6c08f274d13266c28da5272e2f449d2833106660cd412c8b6504b601bc005854d0c36154c2a2862b037e310c9ce8c7318c6315460586f306621bac19784c90646042c36444c988c2070463785c309920d545ea813f102620ac3a685d70c8216242fa86750b6631b2264c4610fb610d426483c3239631729cec3310aa60cd40df8c4318e6318c62a8c0b08c22f546288287273a4f0e1048c44a73b0cc419a832f16122c0c582849905f614444ef4da59b4a15c42b58d469b4b0cc419993e10ada4e746d24d85848236142ba857327854f760be8bdca74f0ac49d34d85a7be007c9ee93a527ca36145f98bcd27d64edc6034d85a7ce01ac9d293b7003e04b437586f9095e125c29b93e91b2a36149f5c28927c6055a9f4c46d14e612ec53a53e780d630b41c88c30a7cb2f540be8bdd17aa05f40358ccb072233429efd3dd17d24f7c61053e388c601dc9124c0f82fe303a9efccc304824e9469b93df038220bc9f0c24127854f7e9d08ca9038620bc9e153dd86620ccc5b2419d82d606743a853db82ae05f40bf8cbca7b30cc419a93c0a7af117c32153d58cf2190a9e9c20919854f460f391e6a473076c0e78ca097df08a491c476b97b24efc5f7402d8b8a1dac0164bd5a7262f529e7c331066601fc13053cd88ca319a5cac2b917294f2e34d93c98cf2032a9e3c6290102121c95353c586660cbc64a53c386620ccc6a5939d19c94f0601981bea77f0cc419a93bd8b9a00fc0df53bb8b861d429dcc7250ea6055a9dbc33106664e729dac56504ea4ed264cc07504e232629dac61f27594ece9d993b51b2a19e46c653b58cfa19ec6d153b39a1a344433b8d14a76307f402953afa44a05629d6c67708de190a9d4c57d09120d9a9d2c33106664e8e045863504c14e86198833519394e76315825aa737203c2eb47338e661d5a9ccc5770cad4e5608380a4a69b19dc0654c9d806606da64cc0992456207a647c01b181d322e37586f90d4131fe2c8838098f71a7433d80ca98ef189403c8432987f1bac37c869c981f48940ab4bd586620ccc63f8c3f18ee31ec12d922716ca4e543158c8b181e2f5464e81c1105d320e0ac864318f320343ac4c7798fe30fc9cd8c8297ab0ccc19a8c7916020cc45a48c7f187e2a840ca8c77036e00cc64c81e717a9320e1998c79065e2d2c5168335191d31fe920939718f60dac6418c79193a31fc60793ad003a11d49a6861f049a1ce43c0539786620ccc12d854502b94d369ca827518f531fe64e833106660cbc5b293a118f60574134857b18fe32569cf82ce991f4e645804c79a7464e9461f93a9191e02fc6078c9518f215a42b99396992b1144236846f19064d3464e4c79a75202fc60793ad274a30fc00d93a30cea4e7404c922925161d644158157275e31ec63c8c9d0c3e190a63cd3a9274a30fc9d18695192a062c63c53af86620ccc12d861b0c56190c64e53ad86620ccc037807504b231ea9d4d3a30dd61be434e8c7f274a30fc9d4818918f14ea69d3939d27461bac37c86a10aee4ea451c8533091a0d9c51a836519054ace31492b2a753323c9ce93a92757130451a53a98ca24e8a9d3c12d01814e9692093a30dd61be49468698a7474e74199832f01960b3c63f82bb057a28c29d0cc9d06660cbc0ae857b192a) (ReplayFast.packedGroup 6 0x2db23abc1190a5d1d5628e85210a462ebc2078bc28c37148428f861b0c3a2fd43a6c081089d1ca6290851f0e511d2e31492ac8e730434289472981021122351c36124d5191e5f6838317ad188e290852307120df45f645bda0f64daa29dc2cd24a9137e963868288e7120c1b344658e261a8a192c2d103790c36011816c861716dc2dc85e524d90b1e2c99266849316441bf419b83c6066a0cfc6b109bd066e14180e7245a05620ccc5cd076905ae3b0872882d302cc2564167807a00fc17840e38ce24c72070c53b02b102763be87628137029402bc00b00a500ae3b08754804b11cc264802508a2059c00f85750056015c04e8be1179a2f9c0cf827100ea05643a9875b0efe4a2c04d80eb061a2fec127847f0c4a2fca04ec09d01c209ac1388c1c81c302742ba801f08a2038460e876b0615038604e8575003e1144409875b2516038403a809881c32f541988335049102762ba801f182a338414188130eb64a2c228809d01d633dc23f923b19e1015e2ba801f08a2049c163819900ae338467d88130eb61d64945880d01c21f6c288811081c303846708c1508a20cbc07180eb05f633dc323850b19e6131c5b040e3813a3052070cbd506621ce202bc575003e0d542288bd506620c9419a832f033630ec6948bcb00ea204c3a9875b0eba4a2c04d80df01d6038c07087db1b3a0a540b58b55160605a402b850b0e962d6440284130e1e14b20b5c0df0fb60b4c0b58cb683372f54198833503363074124c74d18220b4c3fb8b02833715d400f807503364894185419b8c3e15d400f9247102506661638575003e2f845f3819f180e056430f92468057059c012845108e613240cc802b04922f845e6819b180d092601582c705ea007c2288623033a13a4085850b0a0a0924232876b186d11965ea83cf08ca0a4c3b58c1888cb2f541988333066a0cbc5a48b4b13d22c045a88b4f0a0608242de42498aea188c3ac880d19f63374323867b19e5067637986eb0d9100ae2ba801f08ca00ac3638248805700ac363819c8057007c311875b25161d4c0028331065e00ac04e80df0646091c651845117aa070467c8cbb0b8608240d0800701310276228809c8c4715d400f93db17a900ae03a801f005511962288bd517c22f345f1807504e2303a0ccc473004a1144264846517c22f340cd8199180d066e30f827117aa4f740cd446588e6059c01284c9048e15d400f835517aa04fc09686f903320b1c2328c15182230dc61d81cf0b86187c0ac87530ea216142c58c25079e0f0c6168c29006a0fcc1d88b8906f511960cc82c7048e11442328575003e188c3ab876b02b11d5e12387971969188e1238575003e1dac91c815888cb0b1c00f8bd5027e328c67c8cfb039e20849f18cf107b20f3c1e18cf719de33b426a926319e60fcc1c38ce8858f1e8c60a828919f509261248c3704e233e2124c19d04e2188a0cecc3507b230da0ccc333065e19441674167804a114423984c919ca2fa4610801b04e201d40b38247195206646a381cf275d059e6728c2104e2006c68c8167102606662b78d4682cf3394610807504e2006c015c45124490096239802b004a059c69d41978ae6187c0ab824d0efe1d4a0b3cbe9099233946108271066a059c0ce8b0882cb06640cb8164833b091c65493d317a9066e00d8573248e055a0b3cc2108de11a46a586c71a7d00960158473099206745e682c709922f840cd8bd900ea09c42ba801f06aa2f541988333066a2d345ab8b090492058c0ab87530eba00920b2c13f02ca059c397419b80ea09c41638bd506620ccc19a8b4d16ae066c584419d833a1d5c23884648eaf06743ab846d1b1611d423686c71b291d5e61a86c7187611ac618446588ca30c239dc1370ee90676123819d1822091c65182710e760cd41978b5d16122aa41148ca08e77091c651807504e215d400f81c1275d091e0fb93a0833b091c0ce8c1519f60a2465d8bd5066a08245844247833a091c3d18757033a1e8c2ba801f06aa1cec0e18cd88eaf01d42ba801f06aa2f5409f8331066a187c3b5882102ae07043ab816502ce058c58e819703321cba3b5c0752449091e3d18575003e0d543b582470386304a123c75717aa0cc419a8ac7152a091c0cdc19b02d11e8e1398271187505a62ba801f06aa04fc0b1816927711d5e1988333066a2e2c58b8195157506763ab8c3719f215d400f8271033a05643cbc1c319a906761aa819c8ed7070439d47578eae0f643638c348c4301e43104757839e15d400f83550d8e188c138873b82b206760ce87528c470f6467b46218c4a10d2015c473099200ac6708d19183a2f9c00f857504e201d4185875b2516349c310809b0786037c68f93bf006a4ec2310cc1d08da348a0cecbd5027e0cc41998335169a2d5c584824903390c2e5ea815702fa3302015c4730992049c0158be1021a09ac0cf830a861b0b4c3b583c3180500965ea813f06620cd4012430b840a092a0b5cbd5027e0cc419a832f04920bec582802582d605a43a787250b7e00940df42c788da2fda125c331065e2a8c55282fb139d067e0f28c02805711cc264873b184200ac0e081cb274232a2015c4c919ca09ac5ea8331066a00ac65482d327a62c0a015c01b04d62f5437986eb27b2351c2df8543198615bc0be88130eb21d5c3cb88110d96175c01585fb0cea)) (q (ReplayFast.packedGroup 6 0x153c5e4848310220c92241c5210a3e187430f8c2d24d63072192c48318b604f46438bc90aca065c2a8854f0a9a152c23385a10a7216fc5f386230b0a191c3a6848f163a30b46a783590ea217146568033002a01bc03f8cc7064a30722dfc48318b62f24144801b0aca331c0c581570eb220345e745398aca209c29c8289179d14e64138753190e15940cb854d0a8216843118585091e055c00f8d2f017e309433c864308a20d9a247c27304fe3074612829d23ed120e0cb854102b9065e37486f70b4249c40cb8c1d090630942478c5b027e49045e4869b05024f22247c197183a120c6129271190e168429c8c3104fe09dc3118bc91a3a123c3638d2f1aae0f646ae4539832e30742418c2524e21ba437b85a10b7e34bc29c8623091e4f2c5e4448f8dd21bdc2be848f0d421e7a2dfd2710b7e191c3adc3dd1ab916fe938851f0a46498c6a783b900d6354229cc197183a204c6168483184a006c0c6856902ae1d6c9458bcd00ee116404c4197a4e2321c09786f70482065c1559172864b2c4c6a78357028600cc29c81f70efe050c3a8824f0b7e0c9229ccb131a9e0d5c68e81d702a61d4c3a885c11ab9065e9388c8722e614e40cb8c5b24822f2413a924117921594643861f0f021dfc4138bcfa75a2f320cbc53900ea0a44643856904e2006c663818b02ae065c3a9875b17921dfc94587810c4a30b492c874a975f2a142068a6e8b0b062c66345398b423052233c5a10b0a16242c3927108ce188c5d78c1d0a7202fc6124baf8b4216142c4858724e2119c3118483184a2f3c5f18bc9091e12345e88baf07b2300a241d2710905119e2c4858708ce16146438c3117f60574920854517920a041438275184a30ac60e4c3184e209f460e9267184914e623385a104ca099c29c4c2b8df604cc6438d1d053a096c16f921502f53076290852318612f8e23385870b1216845f3813f0c46191c5fd826504ee33ac5f18d1c979f119c2d0827f050214e2233c5870b12119c5e6478185220a746758075049914f663c81568a7304fc5fd4483a4ce321a233c5890b0e119c60e8bc888cf161c2c48467185a1d2c2418c3888cf30e423385390b0e162429e85850b422044643917324ce0a441b58ceb17f601e4126878125162f3c5ecc01b01312d3e05f8492962f041c28944678b0e1624228846717921d2c58b8c2d08aa2f42233c5870b12168422b846708de30b45d78c010c452c5e22885870b121d2c616845327522eba29cc5870b122f345a78c2d0a72114c22a8457175e2f449d48bc88a7316242c38b4f185a30942d08c37027e2fec0c6862317ce191c5e685390a7a147428f839517a22d445ec9205179230ac413882d0fae1d740ab8003086a132c5d78107162d2d3e2d08c370c4616242c38bcd169e30e61ca8bd0986f04bc61ac08f018130c6675838318f930b62908523191a0e0c6a94c2b8a7214f49ea4c1d8c72161c2c486e90dee168460e4c258a42148c68383831901307634c934d1799191e29085230c8d305605f862297f714842918bfa97eb00cc0dd4be380fe2f6e08280a497af2f5c132827719c52f5e67f826b19bd1ca62438728979f4814311c62306d92c7628f8523006a0eda311cbe3186504fe30d8b1d027e188c61c93a91846147c2918bce8c47186c61c861b0c462f5c6114623827e1604947862297af186c291813f0a3e2f3e93183c31855188e37886e90d95186e58e813f020e1bc4374851d0a3e144c24692a50d95158e1c783891a7904fe58e8be706da2f3c311924118120db409f8bed18022fd437485210dee1a645fc8677093e115c5dd413f980a0db460a85230a420e0c5eb856318022fd41ac861b183a04fc41386410cee2fe209fc589027e158c3a881410b822f6c5898bf0983b115c5fc4c198b821d42311c48b0c462faa0a0c1410ac64eea58ec6f10dd22c7260ad2411811304623f874a9807148429185890b0e300a5f3c6fb0dd218445f34c0f803215a40ec818b23cd2f9e28e852308422f9a605c1c102b5301e4088c5a980735741c18c9a980312043944bfb8b12161c5f9cc410706316a5f3c043026601b25f1c38f1022309a5f0cbe10cf219dc6874be19b2e19f468b4bd98a42148c2c4858719120e0c6a7492b92560fba5e8c5210a4616242c38c85070634ba5e6c5210a4632441c18d54979702fc68b4bc98a42148c64f83831abd1d36290851f0e992ec62c08366975f148429185890b0e324c1c18d5697174b943024b898c562d6603f825e96af0a748f74b518a3e148c93147a3a58e1a1a1b6c7a31ada36841b683c31a891df60fc815e86db1df46d087a31ada0db423e83c71b310db61b692ac8efb1df46c34b4f890a1ca25a4c5210a3e148c1d883af0016154c2274b1da4821b2258bc48b0a252c4e28f8523007e17341db4b038c56097a3bec77d1b1e127c4088d588db31b6429649e9906a1a1a409c5210a3e1a8a408c5210a460df23fbc12f091603023bac05926b91d563aa84190ee91df63ed877c841f01642ef820e8fb71bec37486108f47147c29183af0f46150c9038d448f47147c291926318020f746d047978d124b1c293477d8f2e147429085230f462ebc205877c8f471e5c20c851d0a461df23cbc51d0a42148c5e18bb108121df62108d7e8eeb148c2908bb10a3a10345e1476ba5ca181a3b1c6ab26d2) (q (ReplayFast.packedGroup 6 0x3da609c8d289eab04ac8fe803304393d0e085849a9dd70dc42534ec38626097a74ace95046208e45004e95941208bc5484e8f8cba1a0a72ac13b098e376a721c2c524aa2b62707c05f0be5382e97392450f65376e38793590f65368628586c89b0b2b6c11c8a169aff1aac9424d6d810a113a616c6e70dea1a620b3c167185a3682694c4c70f471e8c2974c2d8dce36142bb857f1ec2077c6bf8d290afe15dc7b0857d1ee21bbc37386cf1562355c6b6830513b630b46ed4d7f9b0a15dc2bf857d1ee2150c6bf83dd1b9535fe2fe8f8d1afe376e1e18f869b87197434349e98ffa19744f44da5a58e14ba6d0c1671b0a15dc2bf8fa09b3b19743008687106a20726c7c05d043935663ff88170c01059e0b38d8f0bf636740ef8d850afe3d1c0c78d589b3b17ec6c2857f0dce36747a38a15030a3bcc68f8d571ada2ac26cec18f1429363e3738167069a363c6c2857f1ec6353c7a8818f067229942ff806b1f1d366633c818f1b2b2a2411b8a669b1f1b9c0b3834d0b421bd46c78f631ea20ce43508f990cfa2b6a6c7c6e70afe1bbc3654d8b9c1e0f0c7054d879b0e3da41e58dbe9b0f0f741e18dc29adb1bbc37392fb13b60d3c1828ad89abb0f1470a4d579562361c5654d3ba31a46fc1e28e5482cf056c69d85fb1ab206140b381df03923bd468f8f0a82cf150c2a08d5d1b0a15f40b383cf077a0f5c77b8f691ada36fa0b3c57d0a861b9c5588d871596355c0b34d8785ee34a20b3cef71df60f0c0b38ef89b0b1bbc37386ca9abb150c2a08ef502ee17c46ae857d1eaa0f741e18dbd23523d626aec5a10dce1bd47b286991eba19dc57f4d598a861bbc3738a150d96353c0ef81c90afa3d5478583c3079e2fec7ac81671eb534ee0ad85430dde1b9c7b18d3b1aba17fc6ac8d4f038a3c5c36580330afa06ec7b985f1077248747c44d3b9ec61bbc37381851e02347c78b81c51a7535760ad8f8f1aba01ac6a74d5d82b63e3c7b185430dde1b9c365857d14063dcc6ae8a0702ce3e241e2806b1b99059e37783f502ce0eca6aec2f71ab935fe1fa91a89adb05dc2f891a89abb0d3c504424f8efe093a6accf630dde1b9c50a81851e0234ee69d864f0d95355e2a285430dde347c68382f1053a021c12e4d539a7e3dfa6a7cd4f03be07746e64d4f9b7a07847b14d458b12008c89b8d3f87f21caa68fc5411a3d34ee2a1854102ee499c10b8d071e863c5c1698acb0b522b32534c07514d134a61a78ad89a3f085c0bb4d078dde0bb4177821706af00ec0dd402d86ae00b2301d3910c05340628c8dda99f715949ea419b8032066a64cc01b193133e66ef932299ef1c3498947e5897a1f92679d393201933c613a8e429877021c61d4c37827230da5c0c4ef170133be00c93d08a7309d429c446586621192675c05926c50c5618a931a99d3032499e4765881e1d92425c515109506860ea81a099c71c8492a474b88a21d2a239c57d08e5338618b904499b31c544224821827a20823d9c70f0f65186e047861a998f121c9594cb780be490a64bc51f23f5120e2418c96996b051c0a48cada04608247f34ca3824a01b264dc397071a3dea649c407130d32466488229045a21f2648c895044e23020d0c0270b860682646c1090149322603d80a496b719c45ad4c878b1a163c3804c818cba0a6263ec033005e485263dc52d16ee0fc263cc6f50dde18dc9644445816e1112639c59506fd31ae6358e9304d639a2635c28304da3cf2631c38907263de22c4c58902d93186630827105124352630ced304e63a3a62ccc5904e609c47614c599d1a0a248684c499892438c1448e94989309cc1388eea98872f540c0817f1a2131069d58a38987704a4093862f04bd30e6291805f026930760918c1c986f13bc2954b57897a2d5a618cc3107b20f0c89e4c31a25e0f1c894428d84860a32616c5cd007e14241da4c2b863a49ea612c5e90abd3076087804d23f9212638788489807176c1f844db807a136c1da4bfb806606f25f9c6e70dde1b225f1c7110d312f46421880300292f3e06282ff0e0e04e4277852b0ffa1fe43fd88350f321d04344923d04ea03c2401c51f10052f3638e853a8e971164237846d1a9a1d2c69c4b81818e2dee09c80f296d704dc9a94b578e0e4c4258ec8050f6248fa534c61f04991e0614482751895065e9c681968e9b127c63b41978ac6065a36ec4d10dba1cc2394ca73097a29d2323c629089d190e41a86828b8b29a453a841114ed16fe2a581b88b0b1614625828319c51616138826d18a5120e2418c908a7301d430f92f32769123e14e92670a9a14e2241c38f032d0e96290852317e50c969158bd8832f20441928d51032e152c2a0851f0a4601ac32383af240e353c1e28d2e864b20442c28d1d198e17fc37484050b421bec30b8c87064a065c2a584672482316c2b484830316075c3238b1d1a9e0e943118283091d0e961ab813d0a42147c2918729185a16fc5b58b7b1702054c1d2842f26b516fe1358277183a2d5c61245859022331c2ff86e9080a168437d8617064a065c2a5851f2482316c0c5858517ce188c32387290d8e2c746168d571a9e132c541458590220c94643924118b61ba420285a10df6185c66381970a9a1bfc099848f04e209f460e8c25053a14e612d82df02f1123e2ff851d0a462dac2068b84890716845f34325832e) (ReplayFast.packedGroup 6 0x1b2c36786390caa193c2748ad11b0a130c3cb40f7881214b204dc04302ce150c3738a1501ee49545048e950be2282c08091a908164c544dc8137022e3dcc17a92f71d421b1c280850b0f762844506809b0e7e1d1406383a1012a1fb43e383e31d96117c2674ea1a5ee26e408b86ef0dce1b242bb8655258e283404d80951d413dce4dc8a090dde1b9c36592f70caa193c1828a0d0136361404a82c11d31040674a85f1141628243868043142604ec08089b9200a3dcc3fd88050e821ec492f82f501ea1ecc13e92f6a4bf282437786e70d964bdc32a8305141a025407a41019d2a01742a38541009a3c640808f8186323d568b9933e82033a542a385410dfa1bbc37d86e70d9e040409a91731ea903de2a185410dce3e041a7925f14260c4c5fd80f7043715046c792470435045e37786e709d213f493540f7a55a17ca07ac0f5022e03da92fc0431f02285493e89b90dce0d3c17a870b02720c4c50380c5200a2dec3a087fb082e14b2802c6ef0dce13a427c926a9f030ac450a80430dce282474a870d0be2282c7c0900505ea48444dc813706861ebc40087471ee6284c3dd86c70a651eee5f98da10f753dce208852d1ee613e432a8a0ca42301742a385410dfa1bec07f821b1eaa04d2802cf81142a28243868e950562010c2a386ef0dce40144dc8137060a0d0c3d787470d961b3c32a87bb89d21eec506500580ba1bf437d804d1f4b47f49c34f81a5ee28527b9c4110a5a13a45f94d458bf617fc6a291429e331bf437d91ff24bd3c2604a92d69b9f075c0ed81d91c29086e37786fb0dce1bd4150821a9b33090c8024d538f2232020f0ced102ed059e7c08d530dce059c92a86e70dea07842bb931283c33b3c37386f502b633e49d3927f1a7e07842be869b1b32373a0b3cf811aa6059c2a386fd0df61b9c92a8ecf1e1201ac0328fa50af615e476785f10a86347c9ae8f7304924d8a784c1671aa63e0495285470dfa1bec767806b00ca3c2478c8fa5a422363a77fc18f03063bfa78cc5431a3e4d749b48f190afa0e4c7b94f19a6d21b9c37a869b0b0636547d286791e313c262a386fd0df63d440e48f091a3e4846019821d24214e9e6dd8f50a6d7296c2088a62a6c70e149d84d959b2a08cc11a8baaa63702f409a5243a6c64daa7c0cf81250a490a7c0cd5324863b3c0b3931b0b75027604e823c9c1f150c2a0927f1c1e01b272cc2751cb1326e7c58c9b1f2d39967c08e6504ea3cda7b9d3a71ee54ec678781c91efd4eb691882aea5e73dcc6e683c51f1149e611582350b4e28aa0f0d27919f20e2497981e11b7d490e6a9815b248634fc035927919f20e3c8f852799b8207847bf524382ce49e42a1854124ee17cc02f806d0dfa02f4921527982ce354c767805d0be2056c2a192791a3e4d746398f1319360e2c7be53ab9f1e07846e253a783923c329d2c7071a513b3e7678237045608d450f41f18dde1b9c5328a850f661c3c09d87af100214b427484f703e229da9b4d3691f413b3e7678a65045228a29cecb99081a2e9a789cf9903923c4a9cbcf970bf63e629b5cf17038e37329b4c1c91e293c660e48f188f1f1e1c3c7536383c207246db535d9f1e4d4c0f0821717ea37129a9cf8f03923c428dfc3430ada1a1a6d0c6ef0dce368210ec125237e087299ec2e104bd48b63c487429d9f08cc1138b2c9c873b3c7214ee9a38a17ec8e34ed18be231ca767c5ff0bfa3ba2721ced10bf63b3a6a9c15b245a354c50a86e7267a2bfc7218aff142a16ec2d68f4ea67b1b9c37a933d26931b9c37a86a0a67b15dc34e4d53a45a056c0b3933d0b7648b40b3815b267a2bfc6a98a150dde1bec37382c9158233cc2d692771dfe058c54e527780ba49dc93c533d859a354a98ecf97030a3bf26a9ca1505ea2b641168a9d263a15e42f88ae115b20ac42a186f50492354c99e8afb027610346ed84bb24b22bc299ec05d0be21bf437d86e70a6e14cc0358d87243a136c10e9323844204d298ec5f115c2285437a931b15fe02f463985ad09623df41b88af0a637017437786fb0dce0b2c6799278a487491c61c522d82b6490c91685770dce1bd498950e3a1c62b0c1598adaa6271a742dd52f7940608e455252f39f423dfc1c48f72a45b48b437392550dce1bd49638239154a0b0c972c6a11b094b1e37386f51412280c1608d850c9e1a6a72bcf031cae4ace13a8ef0a55b106c9375267940608bc5455243a486499c942c2cd0b75490e0ad923b02ce499c2a18541248617ec034806b1b9649dc93c85f307ea0f2c7c352798dfa1bec6c780bd237e04d293bc6ef0df61b9c1648cf285430a848b9523ba4ee17f491d52779f4217fc7c75267a4ce056c2bc86f51d2a17c46a985fd049249dc0359259245637041ee8f66a4ef49dc7c58f79870e3de26a9d2791aa63e62935c1f11419499e0ad86f51d2a17c492185fd0bf63e3469f8f7d2456496605e84b0a49304ec6ed5247806203fc02952439f4217fc7c78d3f1efe0e3c7cc523b8bf63e3291cc37126f62b4a90dc4a70fc61ed27d2d21b0cf23e92916cf510bf63d3a915d13d04722b3c1b88ad2a27b44f45055225a5fe47ee9a4852e9b3b1c146ce4d5387220e1c6a98f8ea37f0b9401d933ea31b0b940de513d86e2283a897cab704722812871c2b705822ada83dc6fd0df6097412d82e1010604d2822c13b1a51))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5a8fac413080e2b7a83dc407154d137e26f85269fcf41ec7f35111a22208b487751e7951608b450151e1827219746944fe79f1a05f47f351119426441e2048a0aa1df2a4c2048a9aa0f7062c0c28efaa05f47d49214da18caa3682813c509260936660ca8d98a03b0b7c0dc500595da2b3427c80c50e931d242944fe989d213f45f9865515d13f7605c82ae9f57193c34c4f73a04e08247f447638832131c6ce432b86561d8a7a0d2d50a5935165448227168d31266248d451e823e8a630cc611f22399c13a8f389eab499c11a822b14312dee92d8b7a9b3b169c6ce4f4184ea0a247a048238832208a496c92d07e1318e27883a122c907760eb81dd1b9118066318f8c822f103c38285a7097e180408b92fe9e330d941d091629d83318c0e1901d07124062750c419153617c42078ade98c7318c7b54e9586ca4562735c13906024c0a732c303249137ee27d8dfa9c1f1c3c6fdd30f0f65129e32d84a69ba71c2c2974d598e16149a6a2cc491cd5316662c8e648edf04e427d83090ede14ba411c5a7104534fe18292489a3f0dc462c41f183e23b3c74a8ad9045a2a7204dc5490135307610e8134981f131c20692489047131c4114af7881e2e5a530c2e90269212e20d853690471c2c6ac852e902b021c09a480f995a17f47f78209205d1e968778e071bee0f0c6fd44ff860a382a186c0db01a611320b3c0b9055900ae015815282af007c0ab41178f4a208a000c80f102a00143ae800123cd02762c5830c8137059c04d8117109613fc0ec81db23ea347c6e9817d1c1e34fc71780230b161b9c1a783370a86027410383130371027604e816c909713fc373834f24aa053442585bb19f249dc93c484b8dce14ea40ec78d053513fe27f817d0316383c37392550a8220742f883f502ee0b342dd8fef1ba20f2c7f1481d8dce0d3c92a85430a8249dc2f9457d8c721a2227fce0f142a01a4373834f24aa15142a18541020217cc20d8a13059a285c2dd85a7098e0b2405f8a0320f6104676f827121b5086e043933c822f026c0b386ef0436076c8fa81d91b9e3b3c68f82190be208746e9921d02fa38f42088a6f07422a0c2728ecf0be2045c27f8a7706d20d94712441183b2076c8fa8ecf0be2487471e817d029a1bbc11b8a5b08160e847228a6109ca108469f84ff1c5e0da48f883871c49086e04d81670afa2b6450a822d0312062c0be8a9d0be2017457085470dce101c2088afb00da34fc10d8af106e220743da839b096e14cc2858aea903b1bf42ec878d0f964dbc1f58ac1074202c45e88af68fc7476c72683dd22fd15f674a85f10afa08e456781670316017404d86e70bb201b46398421043648ac56987e3096e14cc2858ad08fc7102c1cd87b5103a1f2c3f186d70eca194e08f84a68afb3a5402e85f10136176437a8a0914161c34205884b142601b469f857d0562086c507913d181e20741cd84b7097e28346c2865326f1303e37386f50b42169c972457d82ce026c4258a131d2a01740368d3f0be2282c2058a090e1a1b9c2ec821b141e44f42be881d073612dc299850b1419207620587b50f6e1f2c40e83eb0c020f2c1e18e2d0af2385a2bece95040e1bf437786fb0dce1bd42d085fb0b4e38bc8838d85181e02f405f82cb0ea604d48d086991d8233cc501875f072a15f410e8fdd05063512425c5251d2a17c402e87bb884201b2208c70f02762b842068c7304362bc425d922484371bd49bd41f19d9e3a5450a411794de1bf45d78e451a7e38bc1b8920d14fd026e0b3809b03b6070c0f8811702fa04042a1854117ea05dc7d5411783e2150c2a0811703e2059c04d81c303b6150c10d8a8502022fd403584132049086e0f881670136070c0ed8543045604045fa8a27082e01ac81241f19096026c767816704361eec20881f10466053c5b141f182ce026c767821b0f7610442f881d7008629945378a85139604ec38784fb081214b40f887fb0e8203d413e8a3a882317c40ed81d7008605342a186ef0bb208dc11a841114c6270c3858139235213ec29687fb0ffe1d043e28817170203cc1f2860114c2030c1b185a109ca1b1c2c147bb8386076c0eb9343202d1d160359142882308dc9b5421b81363b3c02e81670386076c0eb85470dfa1bec0268f19043603fc0858105183a04d210dc05d0a8e15142a186ef0df6405c5fd9309019e0bbc04191e0822f4ab408085f281371b9c04d834f24aa150c2a086fd0df6045c2f9805f248e4c6a08bc5430dce0d3c1898bfb04364952080c6e7069e49dc92a409b9096026a07bc06b0a6d026e3a281670136062c0c4810115b22bec116813b0e1e2a742f88ae10f760bd47aa80f68203062402182391d2a2b5c2f8870b159e104408082f51eaa275409c84fb0a5a3a843fd8741170203d408b8ad49eab01742a38541009a0c6478c8f54820308e40c5818902013a8603591108e8b1d14425c06b27051d160b3809b031606243a28ad915f608b409d870f153a17c457087bb05ea484407bc34313b61ebc40080f70dde1b9c27484f90d92195457547bb8dde1b9c36586cf0c72195432784e915d62bfc261938110951d1602185430dde08e474a8ad70be21c2c567841102020bd490889d5027246a427d852d0ff61d0407a8b7b1702030c56a84e5022f141497b809515a1040674a85f1159e104438586ef0dce) (ReplayFast.packedGroup 6 0xe7c81340ad812e0b0c38386ef0dce131c2d680ad0276395429782f50ffa20d42be86ca815b025c04d85e70bca00842d684c705861c1c5488acf03222b4431f84f70f2d025e010809b0bca02b404b8229047e103452d423f898e026c04b80ad0bca1c1c01082290bb21bd452d823f0a4e1fe43e5933b06de0dc49bd8a5e847f13a427b8bf30caa297204bc09b0bca14948fa809b015a025c26382c102761c1c2f286e7249214bc17a83050ff21f2c4dc9253179d025e04d85e5015a1c1c01085f50bb22b3c11f88bf11861de4263819115a218fc27b83650a4e1ff43fc87df0f9611dc23d9361267601dc04b83a306ea1c920c8c6ef0dce195436484e90a0a4bdc29340f58e0e18fc27b84de815b008404d85e7015a064420980f4847b1bbc37386390c7e1b2c3648b2505ea13a4288850513ca4c0c59441918bce0b0450f40f5898e399450f40ad8136179c50040a982760c146fd4021813617942f385450a861b9c5e69255069e0b243c583130372096c01080f5015a02a41138a9881eb150c52482271616211420f8b0924ee184c1b285790af6386a056c0210dce49541a7809b0bce1e2c17a82b10bca1bbc0568227029e03d42d6823d048a18e431f81910d922cc42858b32848b090c32e828b048a1e1408e87e083231b9c2f3823d069e0bd49948190848b0a2c3c287870f3220cc16d86d50d01064637786e70c7218fc3648b3909d214145a08b6d032233a211ec34f06264ca458f40f585924ca458c40ada4aa1514164834f0626096c2a181b924fa15040bd82f5056202b407a823d14aa293c422938b083e2944363863f080e3dca07ac2c913d102b65138a1d143626ec4228a230c7e025402484fd051a48b407a40218dce49542a282c9069e0c4c12d809b0bce150c0dc927d0f160bd45e685e50042032c054822716362cdc4f38b21081a04e40628243009213ec735873f0e821e643fd930d05b502a60658a2b149a08f452c40218a2a1b9c1a7831324fa1e2c17a92550592026c2f285d90e0e02a41968227004228cc51689bd145e016409c80c5032a131c206852f0ff21dc43cc873104260a5416c40218f1602a411387070dce49542a282c9069e0c4c12d809b0bce150c0dc927d05ea17942b085d9098e008411e8a4f01361b9c92a82c90f160d3c18980a9081a17642b085e505ea49f43838227098e008432e82b1138204e469485a124b6184a010c32d0a2a26fc51f8a43111e222c09c8195018a0164206852f0ff21dc43cc87cb0e62084c16e82d92676008435486a7048a0dcc1b880ad0a7d08f60ca82431b32076c0ad8f0681531c1c373834f062649f492a82c90562026c2f285e7015208f45838b0113be197409c85ad081a34a211ec78b0136179c2f286e724aa0ac4164927d069e0c4c0548707098e16b411e865d1b8620e441888010f1a1624694852b080a13a4309857717e5162608c81391902090c4f1423d962a2784588840d018a01243b740a98e0e0cdc2fa8a21143a286450d89bb0486197409c823d0ef21d7c263840d1a5214bc3fe879125de0a64054858895334ca45a24a49a65228e24f4d32914911f863c68c808f17026c5e689e9157a026c2f385e513d249f4373834f06262ab42a09255059205ec17a82b10a861f843c58a98955b1bbc3738da10caa2a6c4ec91f50d923fa42828af495332abc5458aa715424e2c20f81630a0241ec1d78aad07423f823c5c6e70136495415882c9069e0bd44f4927d0626179c3f0854504b615040bd85e5159a1e2c7e0863f15321b1c9c54fc195ba2aec5638163080e090c20f8fc28f172a5454689cd0f162a3a566ca9b157e2b2457485ad02c6090c31f8fc70aee3f123f0ca13140628144dc8a07108a28343c5c63f098a02541b284fd051a11ec3f0878a957b4ca457e4ab9a652284a54cc09b0bce15043739255059205ec2f285430b5a2a640b18ff10c1649ba54ccab9083e101c9518f7293d3026c2f385410dce4954164817b069e0ac45e685e50a8a150c37789e924fa0c4c32a825b0d9213a428283af15322a7c50b80cb15862b8c5668af902c6090c1d08fc0953314948fa87071532280c55089cf0b5a478254cc7070a4a47d454c84c70a4e1ff43fc88350f961fb45e785ad1b862ad455c8ce915792f3e5058ceb14212a6650089cd151e2a6426385ad179d4c3e059837f096127a629286e7069e0bd492a82c905622f3404d85e524fa0c4c8fa931309ee27a40658ae3159a4c3c4ee49e98e0e130c29387fd106a4c6c4f4863f0b5a280a98dc6890d0619742d68a04a627283455d8aed13ae16b432e87071ed127a638384c30c7e149c4f48aa0a60704e49814b7b96f614a2987c095018a1d2620684c1027213e43a4530580924d02981c5290ff601243a08b80a5ff00dc0dd52f795aa408e5bb8cea9d8308b47058a128c033b0430081c320454b967898bf523e14b5e8e2916d0712465a57acadf15922bd496acce926ea33aa815c1db25a93c4e8158f12a0330164496c0ab1259190e32e86429c373dac0e181d920322fd470d52d5a04a070c7c752c7880e288293bc407160d49ae93b822724d549de5958233144d49ae1148a62925b0dc432f892ca4cf499c1198227165d499e515822914cd497e5ad8a5ea4b7056c921c06b23e140ae0e181db2055489650b8adb045a2a7a908ca9b045a)) (q (ReplayFast.packedGroup 6 0x274a109c2c905620a345578a8b154e280c55085150e0e4754196805902c619743fe87f90f221dc44038313052e084c16b8aa2851b0bd416482b10c7e025418982d91536284c55f8ac902c60a343c792ee85b318fc38391d51e121ff406288351d1e2ad211fcae924fa026c54a86e724aa0b2455d8a0d02c6179456e80590042178c2f0823f05620d3c4eb84c702722aec32e809b152a0cb4383851515520bd437785d90dea0c4c56380c50656090c97782d91a022b9c3c6852b15ca20c427484410d06138c31b48398f2e026c01086e7153a2bfc57d8aeb10722b6452189db15fe2bac26186ef0dce2ac41608a3e94871b9c54e883915b2130c27c8ab109ff0b0427f483989861c1c92a82b1059228545608ab102c6197431f8683107220c4400878d23aa4bbc4ed91f91595154e2a685530be5270628d8ce90d56270204bc09714191a2634492c8947f2bac27b8e0b05ea355c36580cf209128be2208c9693c7277c4e782fb1545277e18282f713a50d5e17a82ff04a62b12176c22d140d094e12982ed06ae0bba04bc09715a126f606b81ba8e7b354c39e48d7825601b2461c5e10dde033c97d82ef029206ec129800f25911e5e04d85f503e21b9c3cb884524fa230a16cc2430ffa1fe43c8879905b1230e04d86e724aa0b341a782f50562235c4de89df0592278c7aa83130832131c09c87050a5e1c143fe87f90f2220d43cc8dc30b52280450380c504860b66977820905b11e5e04d86e724aa0b342fa802111ae26fc4618367098a169c3cb49e9818a0bfc94349e78dde1b9c288864d0d91278e546822f14090aa60a3814b055127862e48bf493bf26e411789cc93831fbc40549bf8b1a16ca4deca1311b708bc54d48d7953e08bc50b48c3952a08bc50648bf8bda3092252c13b0e1e0aec25e852f094a1ff2447d13f1aba44c2445ced908aa3aea419c00f00a51f8677085fb1dbd1e5e1b2917e8edf02ac77544a5906a129431c93108ecb0acc69f46378c7218da3b1c8c1118a157a344c43b06fe12aa340c36106ba12aa31ac14b06c218d42af465391ba237c2af458991aa235c2af423f9192232c2af409b8bce17bc2f880210dce1bd42b085b70136236c570929905360dec5788371047e2bfc34c864b06ce2bac1b284b722ad08fe2f885e701362b84010829b15e20dc42f7837b0b6e1d8a04dc5e70d0200842f785b70be21b9c11f829b06f6026c91582390b5621142c48ad0813717bc2f885e705360dec04d80210b6e1b9c37a913d141e1dbc34c86890c9612dc506458986ce3a5214dc5ef0be21bd4987423f8136179c01085ef0b6e1a042f886f50b1208e42d58ad7159e0a6c56d823f0c320dec56984bb233d0a6e2f886810b1208e45678ad70b56081c75085e7004217bc2db829b06f62b4c91586530312480c7be46538cb6131c3858d290d0e046c41c87d30ec90a6e340858904722b5c263870b0b56081c750805d0dfa1bec059920d0ca644bc15e865d1b8634a4418811902721e344ea829b261203340b0933e8ca73b445ad45898d02081c750809b0bce00842f785b70be21b9c37a8a091426282c09d85890c32283c25d8dd30ffa1f9c99a912f05964adc315869a8c331b9c37a80b30d3218a4257458994261a04504813b0e1a17c450582071d42026c2f380210bde16dc2b085d91b0a15f42638dd30ffa1fe43f388350f961fb43c5912f1da218642c4913d141e0fc432d86528c33284c09d85e70be2283430c876e8f170aec6e1409b8d0215842f585ef0042026c2af823911891a268cf85fb234118662f58ed101c61a2431a82f50c320ac46ed44a58cbe02ac37786f50fce1e4425247878582280a3c2c2871f351de613a8f3c8d131bd405c80e3084618d422082af1422341c2758a070d56032426846818dce1a0442286888edf285c507913d0ec715f425f919e8d130084373925524060b245e685e70bde16dc3448a1515fe2bec263853e8d1317c42f380210bde16dc5e686e724aa3b4490182c90562176437a868926f614fc3afc6d715fa12ec57946d7898e12fc57746899426282c50b8a05220e131c38387630afa19746e18d291072046c40087d307de0f1c293468180421b9c92a9203059217bc7688bcd0bce16dc2f886f526f61a0429f86858d0a12fc25b8aec8d0b2b942628af28d03283450b913d0afa13148cf458981c60d8421d92988afb169c2d68a148ac305240a38d8e8a7f1bbc37d86e719e6137e98e818b09bd12962528a3d0846090431b44df82fa3faa23bc43b25250a2e34486d70d09026e43e88812531025e1168a948043025c010809b0516026c04b80210bce4ca41d1d21114250e7e81593528517179c994926a812f025c010809b0bce1b9c37a839f0516499a1cfc0970042026c2f386e70dea4894145c5b11f55025e2098096847b10345674097812e008404d85e7047a0a2c119822716090a2e04d85e7047a0a2c114809714310a2e0108097146108fe1b79238847b025c3838021013617942f385d90dea2a9409d8a8b154e131c29787f90f964cec1b7837126f62aaa056c36f26f644f204bc021013617942f38097015a06441198227081a2c8a0c8c52521de10341168ace815b026c2f285e70042025c16187070dde17640568233044e2c8c26385ad047a1a2441c88010fa614bc293811b027213b41f789e51652) (ReplayFast.packedGroup 6 0x16e414d92a3240e4b1c300429b812e07c40109203083e209208bc4c724d5040604b80210dce045c901853f0be2179c14d810118e626fc6ca80f7012e33e445988238b5a299229fc6e7022e03dc0109203022e025c37e86fb0dce14fc0f89255069e02f429b8069026a40bc172828c8a7f4ca408bc0210a7e17d44df8097046a480c41c85f100ba15840808d950156296c53185a7022e076c6ef806b2475045e37e85d91046045c09c8a5f13864e1490648b3846a296c52f85a706e23df40ed91a2907300842fa89bf012e08d411586e70bb249e40f88a2b144e106492a82c9098e0ac450d8d9d0392076c6ef89e11e291dbe2e481ba8c33090c51e453f80421864901853f0be231cc08086f5012e365401089bf14ca2d8c5d385ad029e1dbc7cb453f804226fc04b88391a8a1b9c0f89255017a0b241a7802124061bf42ec8707098e14fc51488a91156292c196865d1166017c61c8bd1270a2a0c4e58313052e295a459c5d90dea31cc9bd8a2914de29fc1958a4a90732a141138b428c3300842f185b90bc2179c2f280970dce1bd4901883924ce49549af82c902f60dfc05e88b326f6186446182271fce49d45a248c3950e12ec5404619812e14fc30c8a71081a2a1a41cc0212406178c2f286e70dea20e492a88c311bb0dfc92c48c38dce4954164935f0042480c2f085e30bce17941bd80bd11664a8c04b88c3097e326c30c81c320520e3480f48c3812e230c2638a7d044e2cfa461c0970a7e1864535840d14f922ce2f085e7012e1bf437d806b00d240bc09a82e5037120e62f38097104b49ac26385e10bce4b9404b47f5807604d23f5c227164d1e5e37a8c7326f51e3e25b8ba08f1b2e942628b9a8f134aac0bd476fa6f61d8e26384bb178903d626180f48daf076c80b46898ab61132341c5c72351192e1b0835b0921190e2098407172d18de4bb840912cd18667c581d9038639045fa90208b1b0c0c06544e38a1e4e2a1d1c50b27150d5e31c828a85db029c15742978a2a35fc61b428f82ee0aba146c5c9037108fe0a78f7c847b142c5c3419183923c2a056cdbb264d02ae055897b046622aa055c235046e225a04dc5110fe9025e1ab85e30bca1784055809b00421b9c37a8bcd051a4ca41d18191015a025c23b864b09c61a7434c84bb0596182c2c6817b24061292056c09b01562f341ab85e50bc64ca41d181910bb21bd4260828f052e02b4987823e815b176437a8a091402282c056813b0e1e08f214bc5e30dea02c40bb82ac851f0084055920301360d5c2f182cb02f62f342f0828d0bca17640c884c1052e0bb411fc4e3047e0a3c116813b0e1e197c549852f104a1dba176c6190c16129214bc09b01562f341ab80210bc2178c14684c10bca064429282cb056217645048a0505da04ec27182970c1618622c6c5e30bca176437a887d110228141768689141d12967c5817d1fc90a5e2928a0914060a5c6ed82f725464a84503444182c64dba146c28d0ec50d5e055809b179a07c2129c40d06e208f61ab852e842716342db40ab813608f4912823d04261bd401088dd0f2e2bfc46f92c908ee2bcc2f28ae30bc6026c54f86e70bb2495415882c9142e2b0c0bd81630cbe02ac9b787930fd61f4c2dc837b06e23bac99d83971fbd08f604d823d04a64ca40f8423f959e103411f435796ee4cea129c4410bc617942f0823d0426026c01086f5074616e41ab81910c6e0dec27184a50cb605dc90184df141244f41468253232d18de2f185e10426026c01086f508ee1a0414688c1259106460c89106894b026c27185e30bca178401085d9047e0a34252828e84a7094c16082c51405094e09d87070bc21bbc20292491a520bd42d682531406279c4ef44e395a6283c1168a96888308f404d81f086570164206892c847b084c37388450426008437a823d0bc2178c1958357898e1b5c23b8588865708f42f185e50bc21b9c010925524060b24109809b0bb21bd42dc853f140a21f444082ed0abe11dc50742ed942628045059107203108f63cb8afb098e1e5c3738a1524aa0b2401089bf240614fa109c23d04261e5c9948afe847b084c994823c85b304dc1828342847f2a445678ad320322ada11ec2130f2e026c57581f10f2e008494b82c9137e285490184c50a7d084e04d8213244a084c04d823f047a130c1d1428f951a08b4502428d851a157c64888b0851b22cc1168880847b084c04d83a30426026c16c8839042608fc31f828f0e0e179404d828d05da08f409d91110a5e1ff441a931a847b0a3455b823d0cba03d2176c28d013608fc2f28021065604ec8888ddb05ea0bdc46182ed151d0cae146809b0e0e178c2f285e100422a4446088c5159e157c11e84f701ea149c32d87f915a61f2c5178ceb15a90a3e41c8213047e026c14782d9a3ce2a92147c707013618fc146829705b213e48ea828f09fe1ff43218ab685b3273411689d4851f18fc38385e10136008437784f9012a475427f87fd118223143c4883525920a2c1ab818b051d0a5e4dc8a09140213e41828ec0851b0b0c1608a08847f026c04b421390721794373821315fa2bb457184c1069e08fc93e89dc847f032c57682f502720254189840d2009084e93e8839047e1b9c92a809b069e17942ec84c505920ac410989d9139a26e44e889cf0e0e058c32e863f0d0620c43c692ef0626))) (q (q (ReplayFast.packedGroup 6 0x3baa73fc54d06fd374e8268dd31e391e560a580af01621e5253bca790b4e29da14cd069211e118473f411d8f561e9c3c88799023a0a6273bc6ef0dc618423b5c70508321daa735c0b916b648bc6fd93ac9ccb1b8c37686989cab1c2409d923f098e4d62725c6ef0dc61852722c5b10b5e494271ec0b1055d083e107907c832f065c1b64e398e3614da6f6c57508c201dc6474dbf8b2216da4e1c9bb139608c44e140ed81d203b473b49fd86ba36fa27cc4f909d627f258dcb1f163507366f681cd1ff938ce8fe8bd09c3728ac1188a6697df04ec5f747e589d61f925e7d02f179d2c6638a8b1893ab1c144ea4e058bbe4cea677c56f19dd37f6358902688ef19a423b41678ce2059a6fdc59d02ed377e18c90569257146c495430b8a460c2a6edd04d20820e248214dd59f7205fc79541e18b2e07821fcc3f918e5374e0c08fae9b8b3f640bf8f6e9b7f16542af4db79c6636566ca83cf07ae0ef470c4da59b4a36dc1e783d71bed36de6fe83dd21e1369688990fb07a2381a295c7070a5536868be8e4b078a46ca33ec6790cf619f48504c8180d6184a572cbc515c92f3e8f98bcf1baa07346f741ed83da320472281cd1f1d3676599846b08da3a1255dcabb02c62a526ccc06b040936164d289ad084a266a5e2cd851789171e2e383ae9b2b36541df83d122d1365671283b91c7936160f481d303ca36da5e2cbc51b7a073c6eb4bc583ce2f126bfcd7f22aa0e3c8b84d7f872a0e1c8cc4cf39fce33ca6aec08701b9355e1c38395072246626a9ce41234a0f148b64d458e1e299a69fcdb925c611b422a8eda97673c9c84a81811f69101e20a8413080e2eca683c03d09ba03725bdcb7b0396078c6ec4c9b99364172680c3d507b6419259dc22d04722cea679cf25210e06047d94c9b9e3e06047d84c8183da4092522c2bb14892e2e3858b8b1ab1309688d81851f992c7e58f822d04722d0a58dcb1b14c5292e5208a1b0462292a60ed37b118507b660e81cf03d930766e281d51e212f3e8f981cf1ba92f160ea81e91e152ed62058bb4977f298c4e4830714252e1e5c39320974f04ec09c89c2972f16b42d58bbe970f4c1c3024b7b9e1a07446df4b77829205140fe4a23944629741188a7696af15c47d14b458b2e05da5a0c61f0c892a4e2828a92967f3fe40e79096966f426423a8e7c966741bc833846f1cf12cc630e8644944308a45104b29a112073c7fb4b21897e13144c8456d8b5215b258fcba7045e2caa58dca850462289a573cae7163625ec11788ee963708e4116890695cf22ac4428231112d295617d8ae69127298c4e482fb14a9214644d88a5115a130c44d88a5112a214497088929187230c25f84c714f92c662858534962b229420c88a894a3052c5284b11a756076c72281d927552bce5798b1120ea0e1c8354b11871e0e548304af3a0e6419c1c4909495e32bcc5784b019e563ff40e7909e95ef40bc04b4af5877a0f3c8314ad795ea2b5c835838520e92bd683290710712421a579d1e31ffe072c7964af19fe6417c0e78f1e959f10545674aeb827229c2573c0c50e752b863858ae095cb385480b81cd1ec515b6384856d068d2b8e006805295c3105c2ea93008ed7374c2d3876a95bb4e7420c8af68c0b1c343024ad9878241e256bc38d0726418256ad359247d19e682590950cf24262567c413174d2b3609d8acb8e1e14bc922907c937b4b444de92a89593069c02781fe958f022c24b4ac5834a0c5c0fe4a438a8a097a3d0c707097a36945ab479584ba15648fe46e18dfa1bec2e481bf148600dc09a42db8652197415b82430dc21e543d08c81023b047416d4ac18a0a1b2241fce39237620fc1ef83db22d115b62b6828a957b05240a281fa938313c44e04ab7818e189a55ac2831da50b6616082d8955b3a6485282711e8d2a8e09d852e94a3294400a40a98e1e02a23d1c7070cb612f43d14a9d8cba0aec4e84a998e12411254bc707081a3da2548c13715212a4e227849695230c144e8479788261e5a538c0c516f52966881911b071243d2528c6fd0df6020c40a4a4f9dca3e7413890e0949b448c70283dd21f1292602f841b00d9290e01d89ce947f47ec1cd4a3d803e006c75b45f38aa2155c2f94a2f8e120d0a4fdd0d504d63e424f3cf5b216e09cc8a249df878a3aea1abc3571891276e315825c93b3017c1fe49d58e0e1c245d349d18e1246fa3f0d3970fc209c44e845ff887a12ba2fecee90bfe17f48ed49d389f613b44fe441188223e5a4e8d0db0bf643724e7c5c9037d273629984209073150441c492d829205140ff48b38f1e24b44da478f898e22ca3c6c78d097e1e3a4dfc4bb13f524b625d89a8916712fc4d1478980fe1e2241cc5430be5209604a8eb88f131e249bb4797880e2622313c137060a189c16c47898ab209723abc6fd0dde1bec37387888c03171c1d9453f86e20fc43e787cb0fce1fe43ab8eea888b00c4017813484331bf437d821704323072146c6fd0df60a3497f92568537021c17082588203025c01086e702020cdc1198237053617c42f3805d0ac231cc6ca80ab253214fc036844514fe14dc2f38233046e17c45378371097e2ebc8cb44458dfa1bd490684450062005229fc021012e179c11b82330be2480c035879714fe12fc8f8429b8042480c04b8101045208cc19b81f124ce17942f185e118e6) (ReplayFast.packedGroup 6 0x8c452f4da9887a125a3bec77d1e85366e879845721f936460f9815a9b1f393c22a8e469b1b05241ae9018973f2e7c0c2818b1e012e7e7d0817d1fdd2cee33382ae964b2cec592822f173d2cf659e822d174135ee26a84969aeb35d477b81851ee135d60c5817d1fb535a66b4818b02fa3f8a6b4cf87030a3be26b1c1851b9500e602f8038805f00bc9094d4b90763bcc0c28f4e9a8f040459bc7130c2d20ee0c58b3685a70b4c1dc83c51c810b4e8d283d11c6d068e169883b0345350e1ae856c9a83063c0c48f969a6f01741114d3580be179420e92129a6319942574d238b2633425a5c2bd169533be38992f09047169c4114cd1816245ca41bc2f5106e075c6a74837906e3cb40f18dee998f19c47ee4cafa07a09c4742414d829a3dd20ead12503aa3822633c3f306f92fde0cc8171076116ce2a685450b651dde05f92af25d216e238ec273050a0a2474445d78bae09c414190be8baf3abc1358e9689a3199c7b4434d8d421a7c3758cc701aa04d2123c71d0699068609c84ef1ff21ddc268400197aa34d46918d911a6e3504633856f03422fdc1238caf039e33bc6c68ed919a208242fd80010bad33be698920b013906866688d911a82319c5ea8331066a05f46778753000a068465793bd0796358a6a0cd3106d602720d0c209034134de19883350b86170465793bd1ac534d617a86f30dd61b3c69a8d312752027269ac2f50de61bac3654d319b220f741e78bf700d635d2696c54d0a8a16e268cc31d069d339612190a4998714849b24ca9863a4d7a61dc41d24392fa627e89e88fe7012439d47d187421aac0648ce917d21fcc08d87d107dd1eb6170826087ff00d49c183fe8f57259c44c82c51319181e38287ab0f5a20d440b86070d0d2b5611c8ad4984313b41d08be98a5a1ddc2694b57863a0d2a54ac2751e5d2a3e94681fe951b1c5c189834e943b01746c792150bde45ca0eac1d5201d1fd69078cea836f06dc01b87f4888f135c22343d587aa0f4c712424d80f20932076c22d01d9072e6e681cb1bb90d8e1e78362943701b409580c08d13022434493848e671a04257813501024dda0a6c14d1cc643241388ebc8acf159c5ab404b80320564399804a902b43d488a84611d3d16d62a885490b691dee02d83b11b6d1da62a585430b651d861be838107fe152c1da40b5866602d440a8667055515b69c2810c847708e42b6416da59218420b5c16b02d902766108cc3151e30ec1988335143a2a3c04e84c919ca330c61d8333066a286c1218a18813b2a3c5468cc317aa010c0ff809d030a2fa204eca8f1952351c6618c3b03421da43b08bd5013a34b454a8d3107ae34d41f9877b151a0704124823b1a8531561f98248952b0f2c6a34a8f9a8e0cc419a93bd1a622a545474c2199862f540be818518aa2fa69468d42952b351c19a8331277a34c41de806b1a692a366a38331151a4a7c9d08d31151f0f2c5f44a8d9a8e330c1988333066a32a461d81c9151e2a3454a8a8b16ca090c6724a959a8234641998335151a0cc45478c21152a33941218a8a952b1bcc19886eb06660cd419793a3276e34dc6a5832308c61b242888a949a830cd41988a8f0de61bac17a82d319ca4edc3654c3b97aa08246544bfd8e3218521b1c363108e0f441e68e509117322407e9232906320c4770918108c24742418c88b08da11648bc42eb81620ccc38082af05d630ea40ec4c70e0e16b415e81631b8634a44188119103903b615c81631f5d03ae0768da901d63782598cbfd16622d446b4851d0a46366c1de84211af52ff63ed8bfd241635025fecb3100d6148c598851f17fa498c6b44bfd877235ea598cbfd166235049058be696632ff41ee8d9a8a7b15cc29e8b30a0f7105c7fc50758e421842837cdfb00c62eca82ec3350bde1c0282bc0510225412609c933081b316441bd40d581b2035201cc03907650d36166834c8c5318a494940d581aa0052786cf0d0abd411602f9212a0571ac4273502981b64ce2813c05f0801409601e83b4a043017c94e501f806a005280cc0330029401604080149fff1994949424d8c4a0932224c4d9089a1124334937a9ff31c2c2964e0f82ba1cf62a0817680e704ec707407180e601c403a873c9fef0ccc3338700833300fc0cc4ff181662f42254c4a918713f3e2d885af0abd3a2e01086149cc7398c14482731d1538ae70f8e2b071239325d9c59d06fd137e26f8bb29e6b31241c78c58896319b42584b7d85ce2df2731ce6304ea3cd210fc5e7243e3f3c10f4feb8a96150c2dc4fe98c5e096a641c57319053f96991921e9fc301848b9921e8c5b18c43168700896719a4380863109653f3e03081bc9f8b01d413893ae9f8702fc7714fc18d660bca687c7190e5934366878d0d02693eae38f841f0e592b56386813b08322b527d1c6630cc2157a7b9d115223e117c87a4e6b8ce239aa7b4c2cb22dd3d5633286989e7b1c7c30b4f158ca22f8a1d6c3ad08053c4638886c88c0f1b7c3034f07863e4d7a72cce591e0d3c3600683b49dd710742f28ee98e26185276dc64917c53b665ea8c6703023632769c10f1da3010c0124dd58cca12c26e9cdd31baa06340c38eee9d8316643804ebba72200526cec5a714752cde0be81891f9d089611282ae8c8f126c32384929667367459b8b329d4315441bf4e95896e2672747c65b097e)) (q (ReplayFast.packedGroup 6 0xd9c4e241a186fe1664639837d1d420e6401783f9069a37ec408836f06ba0ffc23984a703422b7435289d50886131c2d6811b07361ed43e58703165a38145cc4703845e300c59146a5975608bc59741a18a8202cc197815d241a2f4406193850ece4a4c26f8423010a0054222806d080a30ac38b87010d4a2f3c2638af915fe06844ee44a781662c6c253832f080a17fc03644738a8211ca253c54116360cbc906876702ba3f9c0358c2b179e236c57d43ff86fe16641be8c731d420e64017834d10220dbc1ae83ff094e0cbc0599293010a005422287ba894f0cbc39192810a661afc38043ff94ca287c3608a5b1046103c70287cf0f6e0e6c26284c714ba336458d43999af20fe43898610805f0fe401783991af2107c79e4399805e0fe4408835d07fe08e41168905094e106c395920706fa0dfc2cc8398894f2d4c01743ff9bf60d3419b8e93005e0d7474f84a7016f106c52483ff266e0d748fe841b00be212c37386eb016e2f443b044a7866e3a7c01783f910220d741be837f0a821664239d20716a60e660358069252615340598399010a2f4466c844c8733027400083951b3e0f745ff4039807236da017c02f07f20e646bc861087330cdc1a6836f1636104c23986c1098e00041b7834d066e104c23986c102761c3c2638a3f0b4e14bc3fc87cb14523814537805f0ffa1edc1cc87fb0e821fb43f3881106ba1fa4381920d026a372c053c0a7094d1c0e19b8e9f018603549c280d713a62a0c38189c28fd30cdc74f8fa5002a47f471989c3026a274c54180c301a61c0e52b8b6b0d560f1426946c19c362a22239c70f027608e41168b470887131c2d68a3e805f0cdc1fc834d1bf61b9437386eb0e263a4c58d844300d6013c2098473005e05146798e9e805f0194035921310220d740178e33010a472c2a59293070111ce6fd834d1d260194408835d1d420df4239933688870cdc3898b1b02760d346fd8e930e0620441b78443080a01a421083f3167a0e042a092070d821fa459a852e8d8315343758b9f026a48cc057883f0d822a4a5cfc767107e1b141004b3d866e1c4c22186eb1bf60d34749806908420fcc372881106ba02cc9068b3d0a9212bc0428015007608040ff86c506d620fa59ec4430e2637ec1a683371d2610841f98b3c966b1ff43db839b166a2c9453b47e9866e1fa458d4b3da40e20fc362815d1b31110e389834d0dca0d74036805f00b63a841be837f002a15042a5833700da017c56e805b11ae2c6c2578443087a0edc1b38d530fd313043f44a4b80be107403647e98fd229e42638a748fd30cdc1168b3d098e2ce22ffc4450b230054239c08525250fe61a6835d0b7616441248feb1af20e042dc805f1a6a10742a486150dd60fe47f891ca87f3017c036434d8bfe01a403583f91ba20d342c88dbf070215ec2bb847326ae07c40ff869d0dd602cc6a54473979a0d341fc8dbf0af215ec2ff859107023154035806903e207fc05980bf1a96009404e83dd078a35ba1a6c711069a37449208698869b2f345cf834d0e220fe40f887e91ba217fc03480bf017a1a646148d4b000211cc58d93732752292a239c4bb1b963ffc2398a4a985301ac0ff4a4b804a0f1404e434d973e0d323f4cb9f18520d366e883f90bfe01a42028dfb10220dbc1ae84d1179a292c74f834d06fa372c20d865f163612ec99687e90f722cd49be8a22869b3ffc059834d018130a661483f90bfe01ac1ae83f31d420df41bf854b18ba01a405e8bd1241a00f41db4c5d865e4efc6b14c29973e37441fc85ff00d235a45e680bf017a352c3758c5d18521a649db8ced04e228ea6a5c1491022352c09a4dd18b3219941c04db58b960b9c0df4d6987f217fc0358bcd1ac707fc0f84d4b90220d743b3803b070200540428ffe973f37ec5cf8d631ad120ee41d8eff1a95358e1fc85ff07e60df41bf806b00d22f340f881ff277e1d9c9064b9f8bfe01ac6fd8d6307962e7a6b1cdb502fa358a6dacdd1031636d21fcc5ff07f21c6420e82490c21359e1ed83c51acd2cd61b283988b8b17146308a348bff2cd45e685fe966b1c646bc8b350c2d35e62f28c72966b1c649108248829b398c0a649c589be0e446ba45ff8bfe01b402f837f0a82152c4e24a3b947628c256ecb1b081a2b7420c8b35045a2eba4e2c039240e36da2ffce39163637ec20989c50bfe15240a28dbf19e517fe4e28e39163607c42098051009e0194408835d266e47f475e83811af217fc27b8b249d7b37ec2a0859102ba3f9a4e2c9c51c722c6c0f8841300a2013c032881106ba3a7c4e18ebd266e47f427d85951af20e024e2ce39163607c42098051009e0194408835d0a96155c1c0933723fa35e42ff84f709f62c944e24ebd8826149474f81f110220d74032804f00a24cdc8fe89c309f635e41be8dcb208a12ec8e58001100535e67ff85ff088602142898d789d3f22a44418231112928ee51d823114313a4e74981f09d2f002c006802e9d27040469b4b378bce2cda744cee31cd209cc7494a618dca4952152c2a514c13946333937c9c831c443504e139eba076470945eb859217aa6e6cb7d06921c022f5cc2b059d06ce0d985eb262d02de05b8521010a373429b402f86ba005480f802e9c13475c1e791c08bff19942ff4ddd8c92193c2af4dcd8dca12ba6c6c0851b1a01b26e5ca7f144a) (q (ReplayFast.packedGroup 6 0xcd40078555074202ac96f92d3037a225c9768ddf122a0a940a78c5e8157018c93e896706be37f44b983a1118a25ec2ea80ab20fd1dae3b5855d25bd1db612e8dde8ed71dac93e88c500c6259c4bd85d506be37f44b988c5074241fc89f835f0a8e075c9018f888ed70174007854f1f01175e38e85d685470a8c8b94761859202c453082aa8e6f1c5c92a47339286038c4d1472386b60d848ec91cf08b645fa381c703136a1c2c4db47038e0a1c1c4d846d990c2038c43746d39f3e3cfc1348f4c8d9f003c2aa86ef0d6606f490a419f86be0d840cf46c186ca454c1b8816912dd1a0632c86808be30d742f843ef8f861f1c3e587ff0db20fba352c361098e12ec4be8fff12dd07ee0d281fa8cbf13b43e8464b898e1daa2ffc6510c9517c632c865b26f625ba031c5f106ba0d7c03184028bfb199434045eb86ba0d840b445c586c2130426284b7136a3ffc4d145bf86b60d848e6917d08c23b721fcc3f91101166692082048b2313dc27889aa89c317941fd447386ca0d6c1af837118c6267a08ec11d10d9110e1188502823b047420ac35b06be20fa08ec11d01a22654067894f06b60d7c20a8999088625ac02888cb09da0be4618914c888710544cc811d01a22654067800f0aaa4d7c028899b119606f42ea84ed229a40b40e2909c882b0474067894f271601444cd88cb082a175417c823720bd1056940896a87ff018c369411d923a15642a3811d0cae1b4208ec4e1132a156400983ff127209746ef894f0d56090c1b082471ffe25ac9b9899105660bdc4cc865f023a1eca1ffc7110ab2004c95b825f0d661b3a1fcc8890606225a0b6c5410a9a16bc0b643b5818a04e438384bd186e1ff43fc87fb106a1e643a0923d01e2099c13a931087370b2c985439994120d363c38a168623361c9794235846a2a1c2628a74846b131c2608a7883c31db4559837c817302e414285d6817302e4736826f1cb902e613682871e8901065598c73044500be11a876d251202e4020802f176605c40f0906f10220d742578335026a021401d8eba846b00bc5598c731a6d04667b081851de902de316844c814f0b0450c408b898e0b0492440418b3219c41c0402f869a37ec1ae802f0732022c02083b5014e046461588ed016e2caa08cce93255a2a6c11a8b42814f37ec08c80a700820fe418841199856029c3838525076a0104045805f073200bc1fc8dfb06de0d744118b2d11da2b3c26384730736046426f89e50f72105459343b5814e0104045805f073200bc1fc834d1bf60dbc1ae822f076a3a4c411897907fe2c7c4ea84c709be2b3c221839b023204e43dc8ba313ea10563ff805120424e1429383f306d648342748bff1ace02721ffc97906ba02da1dac041044e08bc0458399255a0ed46158afa876b010405383f91bf630ac188c4c702b6137a0d0c2c9054d033632e881c814f01041cc802f069a1a940538b47044e30ac57f40a7869a00bc1cc80410d4a08d41178c2b153d01061cc834d019a10541cc80cd0116068420d83ff1bf60d34749832f00d6101402f881106de0d743838041098e0ed42c888a90622272c27d85270ffa1f9c39b920d026a029c53f4311865e0c422c8c32f10220dbc239822b11060c444dd43b5865e0dbc43e8a1508e626e4188c311019e0ed21ffca85144e08ac50940419bf60d341cc80cd1d260cbc04581a107e601ac202805f10220d74263870707fe22a452b8a15094e272c9c28fa5241a01042df8380894f031427d8301009241221ffc36f08e649f44dc822b13750d3e5e7887c819b022c0d083f3083601ac202805f073200bc1fc834d06de0d3c6158a650d82208c58d89d5098e0ffc1cd8119174e1ee46e580cd0ffe48342938d6b07922ffa239c13907ff1c2c2d384c7147d0ed69198d42869f30ac04581a1083601ac2028399005e0d341b7835d0d823a7c4118b1b13aa131c51f839b174e1ee49c29347021e1ffc27485268233196c4118a3f0736046490d41a18116017c1cc802f07f20d341ae806d03420e042ca92131d2e15442a5805f00da0ed4719832f17aa4f6450f86c11046082465941a18116017c0368399005e0fe41a68dfb06ba068437286f50df2484c74b920d07fe3a4c1a780ff252110565158a890456285a1ffc05f00da0ffc06980db002a155c8e543ff8a6e4ef420a83ff1856299a20aca650bd649521ffc5a70bfa203c2638a26834302cc045805f00da0e6401783f9069a37ec408835d07fe06842a18549082a0cbc2ff441580da3a4c50f86c1266e208c6568d7d2782034c90643ff87fe105453243ff80be0cbc059806d088a49bc58a8590834302cc045805f00da0e641fc834d10220d740d0832f088a4a4c0428015115222b444185a719690686045805f00da0e6401783f9069a37ec408835d1d26299450f86c11046481c6568d7d22e249940fb8d8d249a390c7048f8d22820a0c6f6408b873200bc1fc834d1bf60dbc1ae8ea106fa0dfc2a08599034201a49bb83ff0116299450f86c114b6103c4118e050f9e1edc1cd84c5252610f452e408b9bf60d341fc839906fa0dfc2a08599034201a41ae8ea126ee0ffc09881250a9a20440ae926f08e61c0c93780b325261ccc045843d06ce195c2e28c611882129a381c419175d129e8b691c908ea3b32239ca85144e08ac6158a1287ff05747f39293087a) (ReplayFast.packedGroup 6 0x4d6c0ac442f86b63dbc09e836122ea0d7c8b1835d22ae17c41a986c7225a4604141856f0b82248c48f8159085e0ddc9ad472380260d6c1af848d272a174a0b7c0230b1605bc148829323de431a2f8c7bb06b61c8c2f88f6e8f9f067c4ca45f186b60d7c2f883c1079a01ac8d247238f76151c2a7835d0e461f0c3e785a10b6e16e438c9329196e49542fe809b0fd21fc4453889909ce103409d870f147d1fc61af818915b11fa61ae8cb706b6455c27387df8312419a3e7c7c306b60d7c1b087cf22c645d48bf84cb031a067c45147cf8f9e0d7c1c483c123691f3e1ad835d06be1f3a391c7bb06b60d741af8361017e124c3e387230f9f46441e091568e470d741b080bd095a0d6c05f84930f9e1c8c1c4917508ba3ada3e7c89d13220dc44c0806325d6137a3e3c35d06c202f425680bf0ab2004c2a3854f0b6e16e465b869505960e7412e891d1322347c4c047c386b60d7c87a910b078644723ddc35b06ba0d7c8be919d070a470c03585f0877f028c24942d386b60d7c1698d5322c60efc70f47b9850a0a0c77147b7848e026a2e9d1b70ba6458c1e58e1e8f6b2f3404d45f19b4217c48b183c91c3d1e5605f839c8f0f42bc139911e8ed7439405f8eac8e730d6c398d0f5017e3ada385c2cb04b91b3e1af910b017e3b1a360c0bf1cd114d61a585348d4b004c646463780d63e2a2e9c3c30ba517c61e083db1c6d174e1ee8e368a6b0ce404d44e791420dc444c44ab892e1b1c249447b8a8e05721f3c3e7212d10ae2ee85db131a018c48543e786b60d7c83383c320f10e761ad836125c6460c18acee308c2474a130c5a10c2105ee41d8dd281370c544bb809b10d204e40bd84050d4a02ac477801306b613ec29487f90f960e744b98ceb12ce24541f3826112d6144c052836510490f9e1ae805f06be100c2ec8cb712f60c544bb809b10d204e4055897d15ce192a130c26107ce251c18b835d062a25dc352809b10d204e40bd840509f614a43fc87cb015623bc1ce897319d6259c02f835f08061bbc88686510d950f9e1ae831512ee1a9404d8869027205ec20284fb0a521fe43e580ab11de0e744b98ceb12ce017c1af8403122a32dc4bd870b0bb21e64196855900260b4414b82ff04be17c45b6897d256e24ca1cec31512ee1a9404d8869027205ec20284fb0a521fec3a0835f06c240a40cf8505073a251a130c09b10d202ac477800f0aaa0d6c1af83610376231413089732052067c282894712d6014c0ca836500923762130c0ab11de09844b3831512ee026c434813902f6101435284ef204614a2130c31512ee026c43481390d4a02ac477835d196e25ec2ee822b15c1026e0bd8405062a25dc35280ab11de0d741af8dfd12e609844b38cb712f61774276809b118a17541158b8a813702ac477832d06ba09844b38cb712f6177418a89770e160d7c6fe897302f613b420286a50a4e1fe428a852300be100c14a89470d56201c2f8897d0dde0c8404d826112ce148c02f835d06be100c14a89471bfa25cc18a897702f613b420286a5196e25ec38585270ff21fb437a836112d62104255896e852b003c6ef8795261109861af8dfd12e605ec202831512ee1a9405588ef001e15541f3842b128e1acc9508319019e0a5421081bb0a2209846758051258225ac3e787df08f510ae05588ef06be37f44b9817b080a0c544bb83f189da4b5214ac00f0aaa4a8418c80cf20ae06ea0bdc31512ee0d6c1ae835f13b2259c206817b10d237f44b983a1234e457c130c51106ca25aa0bdc31512ee0d741af89d912ce103405588ef00b2177c3528515065a1564009835b0a9e0d8409c84fb0a521fe43e583f119d60dc44b9896f2052067c28284cd01c609844b580c302f624cc1b287311fae0a5486143158ba225cc1ae835f062a139c20f841b12f6259c29a842b10d114d6273850f0829139e02184e700d611e2273c5d112e621a427a85d112e60d741af84e7062b276458c8967062a25aa273c5d112e61c5405588ef080a106c4b38ceb07421f343e283e306ca14d4285896a899b0d7c1b0902a88f71144274835f06c218e435d86c708f6139c047873887df13c467583a10f9a1f2c1f787ef0ff20f8c296852908aa1b5426644e186ba0d7c27043158742174a150c35b06ba0d7c8c791550786466a055c0ab00ba004c2a3800f0aaa0d6c1af8361062a49ec61592030d9e0c4c0de93170542067c28284e70d8e02949238bcf15ee424c46542a1a4f60c4c0078555185606f498b86fb00ba4cfc38b9255066a004c2a780dd054204d218ac06312ce0c5438a85d112e60e8429a850b12d6174e4b3835b06ba0d7c1b086c08a6b105403585348ba314040cf442b909e0d4c1ad835d06be0d8420a850b0a0225ac4b983650742454c8b491611c320dd41b985d10ba610a42158047008a1cba18ac35f06b6003c055831500a636dc43488c5009225dc27d80630c6e04e42aa836108421a949698529037a1fec814874112e62e049768836862b25dc055886909f604e418a894700c6259c20486a50a521fec3a087f90fda33a44b9819f0a0a0e764b589e912290c562a3815d158902ae93e80ab00ba0c544a3835f1bfa25cc031896700a210542748ce90fe21edc288896b0a1e25dc997840508421a941b2871325e216841ce40ab80ba49f41af8dfd12e61dac462806312ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c3d78747075212f41bc407980f202fc1a943a986be0d8496d837312a640a44cf437985ea13a436288450a0a21cc4d58373826e031c07843538d8e4b0a03cc1590ab2004c1a9825d00f239444d4407986ba0ea403c837307560de41e083c51bf209f46d643c186ba0d7c75f827d21fd0de61ad835d21da09f4758437386b60d7c1b0849f06e60de41ad835f06c209f46d88eb5078a3b121d4c35b06be0d841d483c1093e46c472483c522f50f061ad835d06be465471883c522b90ea61ad835d06be0ea41d5827f21fe37e41e290ec87570d6c1ae835f1ece3ddc1e28dc087530d6c1af8361093e0dcc13f83799eda3e0c1e28dc686e70d6c1af8361221237fc1e290f286a705641ae836106f20dcc133848d073a09fc1a9439d86ba0d8486b849f21a10de60ac89a9256e24f41ad835f179a026c1598377a14e37cc1e290aa86e70d741b0824d04ce09f41a9d0a9093e42b2133c35d06c23cec24f8f36849b0d741b08e91093e3a320acc6c702b206362f5891e82b31564009815904ba12fc25d80cb124e0b2c333937882df1fb428c849f09461b720acc16f06ba0d7c1c38159219505be1ad835d06c2431424f90c082b30f146fa415788a2054e009835b06c21b1c6468d3e805b3c4c59f8f26805700ac016815902ae054c1ad8361169e24720a9c0bf06b60d840a985bf08ba11c48ba415982b205bc3ca816f005a02fc961891c82df00ac3e141598d8e00640ac8f2700323d7400181df1f310566001815903ae079484b4159800641640ed9148805b00ac120802d04d609c4139876b02b21b1c7e1878682b300b4138802b02a602fc0abc35b06be43d488583c12231054e1ad835f06c23adc2498ec71daa3b74265845b0f9d00b6015824100323d2c0168f5d017e31aa016c01900563d2c01686c71f3609d4360402d80320d7c7c2835b02a63dba015c01906b60d7c015802d04c6099c1328f5d1cd23dbc7c28f9b00f2054e1e08f9480f31234352402d803200b403c80e181c206240c18efc81c33c9c0bf8fb480f300b412080190006153c1ae835f22e64bac03180ab066e08cc83c907300f20fa4921908280f34adc3d5402d80f200b400c83611e4e42342ba81570ea61dfc1268291052615747da407980f2000c2a78291052603840558237115645cc96f40e18032000c0e0800f0aaa47a40dd8efd03863ea2016c35b005a0a44149855d1fb100b60168079848222bc95b8890805b0d6c00c87df1edd00ae001835b04d200ac016855d25d60a44055823301c201e483340e186c2423203cc5710c3e01e2016c02b04d2187c00c835b06c237142b8802d052605fc7c98079849a1e0c41693d6805b006477e81891f6900ae13488888033000c0e092ec800f0ae4473400388f6000c003801906ba00b403c802b220638041c2924e80f30d6c1ae8e2b00d6007a015c0bf0a8e0d6c2a783610b721f1c34a84968033000c1af8019078a3e1200cc00300560e2400385470a9e0d7c1b08019235646d488586cf105e16e48dc86510f8d00ae001835d06be0f148c8401fa5ae0e141c9919e800f001c00f800700060f0c84b401f86be41e2003c2b1000e00ac00185f106be0d848d58f852276062400f86c72372117c13f853c8057000c1e2802a805b0d747bd8dc9070a18da015c00307860d748d08385238e01ac7274019878a000a004d2550135001e17a8534800700ac1b0835b22ea000c21480790be23dbc016813d06be458c1a9835d230202ec05f856f0b8212b487a81530ea21d4c391400380f217c41ad8f6f00561144009801906b63dbc8c080790be200ac016835306ba455c1af916306c245d400185c108a2004c004802901c1000e2e0856f000e000c21681590f761d4c1b987bd0755006600c80e1a72a387a004c13d02de0dd41b880090e4a1f743a980e082df04f41d5816f0f821efc1bc875d0fb20386070843682df00243e083aa80f317c41ad835d22ae0d7c8b1836122ea3dbc015802d147a01e41ce415386b60d748ab837306ee162c4c18fd900c64baa03cc4510ab2151c1a9835b06c2195c2fe8831123e0ddc21387ba805b11441ad802d1d6e0e7414186c7225900b61ad86a5017e44b413b90f480570d6c7b7802d00560994138873080570d6c7b7802b0ade4602015c36106b645d401680790c4a3dbc09e835f22c60d748ab8353005628f40ac87530fae1884219837706f20ea43a8402b86b610bc8c1836122ea00b431282411ede04f41af916306ba455c2a383530a9e02fc87a802b0eee45fc2c3818d02a61d4c3a885c1230100ae7b78fd91b8a00ac0b7442f86c20d6c8ba802d04823dbc1af916306ba455c2a383530a9e15cc13984351d6e02fc87a842f02a606346e2877722fd10be1b0835b22ea189412085470a9e1d4c3ac877f101a093467d829322fe1ddc7ec402d86b63dbc1b0917506be458c1ae915706a6431c2179183086a00b413f8738805b0d6c1a9835d22ae0d7c8b1836122ea3dbc863842f230610d430e8573027a1564009825d04be038c168891f06ee00b480d835b0ab2431c009825f05be44b475b873920ce02fc29a47238fbe054a21ac61d0ae604f400d882100ee1d4c3ae87d7086610d41bb83790e9e0ea61d48724885f0d6c2f887231d6e3dbc51e855900260d741af836104ba097c0719029085d1eee09e856f0b82) (ReplayFast.packedGroup 6 0x4c2aa8313137a099c1a543ed82760b043d0411f8ff21f2c3fe87e71d1e0dc408f83ec82df0d741af816e888308cc001443786520cb447544358156216a219c505033d10be1849304885b27643cb442986ba0d7c202840d13b22632213c35d0bba177c4948cb712310fae2a3854f0b71094e2ef825287830d740318cb715cd0efe1ae83610cb6197439943a78e3e107c30a439d8382000a1bcc35d06c224d4071898286ef01540014373874e1c921a9c35d06c2196c32e86d886a30064016424d933e038c49f40558bd601520acd27d013501561268379073a01541269373133205644398013033e26ac2798352849b0e741bb83bf097209344938cd9123909361df839d02b201541ad8361049a124c66c808f10e6229c0cf837301361c5c1a8437393560b0c09b8305145e1ebc3a384f506e50efe1ce8377136a336474a43a9856a11021cec4bb06ed0de602a85fe86ef01541ad836106ee2644248865106ee264466c88b286ef015426092b513450d4e052805506b60d84150ced71d7211648bb41598542056402a9373078201549b985c500aa4dcc0ac83a885430564126c24d084d056602a835b06c20efa0abc4531d6901560ac83770bd6055c1ae8353196e26241b880550f2e01ac15043778bd612ec0ab43538bd6055c25d81590bd622cc2a3854f136216dc453835b06ba2bcc5e68239013505662f5815702b2142c126c4bf1d2905661a9805482af055c0ac809b00aa0636615883282af055c02a810b02b2026c4d18511048e06320abc0550216055c0acc055008613a448f824d13461c3c1bb818d13520b04288886f02b2189a1bbc24d1346247c274855900260de412e893d06ee0bdc18289531bbe21ba1bcc2cb1ca20f021bbc37913060acc2068072849b247c02a824d06a701ac71c424d80aa010c27489a90e120b0498a85d110de2adc4cf41fb9b3611ac22a911683ab048c060418d9322130c4d4416f80be100a0acc0c70739015623d805480f317ac4d1405580f201520a9c39722b101e61ad835d06c2054c03c816f0796063470e415386ba0d840a98159078a391c24f8e2e831b127c70b416f86b60d741af836103f501e61ee83c300f1054e1ad835d06c245e424f915a80f30d741af83611c52127c71a40558bd605bc4d18055262a21ba02ac16f134601544c884c5135201e44c884c513521c6c425898302a60fac1d085d1133d054e0a9899082df0154260899080f30bd41a9405580aa01e417a84e9001e15541ad835f06c21b1c288850b0a0a125c43789a3133e023c09c80c7062236547a0870f0e0e02ac04d89a906260c7448f81bf119e0b34139826503a901e603c850b116501e61bb886f09d219d4123809b0a1614144d1899f031a260c126837880ab01e42f5805502de0ddc4374427964226a21f5c35b06be0d841f5437789d20d6c1af83610a224c546fe89911346267c26189a9048e026c1bb837913060e841f5d13908aa44a21bbc559262a268c26189a9048e026c009891f06060bdc467895319c2377c12e92eb09a105be02a816f06ee14442e283a9897626621bbc4bb10e505be2859315096e21b20acc35d06be0d848d7849f2325015602a85eb0f1e142c59040558bd601e402a8159135205bc285899082df037c0b78353849a1eda0b7c45100260d6c0b78353014a3a9a126c305123d056602a807902b20ddc126809b060a0c1c10288b6849b037c2ac801325060ea4052824d04cf0b2412e424d849a0a0c13343a9848e032a1bbc50b00a9056603c815886a7004c1b0845107d501562f5807900aa0f041d4815986a605641bb43eb82de11540528eaa8753037c1af836107d62674123809b05f60ea44a743eb81be0d7c1b084b5136a091c04d82fb0752256a1e0c5c513210ea6814851282df0d6c1b0845908da44aa02ac5eb00aa05bc1cec505133d05be02a84bb02dd07ee8b0849f22a505661e2835b06ba0d840ac416f8a0a26aa0acd12b093e449a02ac5eb00f213a41ae835f018e05640fd89b5134626240318903065a091c04d8137073a0eac4d8870d04620ea41a2840502de01541fe43ab86ba32da1d4c37706a6018c48183cb19ed0e76182892683f705642f5807909d207ec25d89a913060de417d89530ca21c4435986ca86f3018c47d835d06be34d44ec89a5080a110a1bbc35d06c2383424f8e1082df145c1ae83610f5e1e9c090816f094244d20fdc09b048e22ca0acc5eb00f213a40c689b5134619443db83a106a6031c2ac85470aaa153c09b830705f616244ad86b3258226c4205815903f6240a1a9c35d06be0d84899849f2271063609c80c70812063404d8377048e05644d4418d88120e8409c80c70e1e14b43fc87ed031a1f2c1a9418d8e1e04e41ad83611352194424b808f1e820c140c643778156026c123890a86a7134c26786db093e0faa0acc3a1065a33ac2ef80590f9a24ac3f784a1099d055e940809a80f317ac36286c702ae01e41a9899d132215640098159073a097416586670d3905660ab807906a626744c881590d4a1564009835b06be0c44144827f049a1c2c3d24353964201e61a9807902120ddc25f886e86ef0564246807906f20ea405f8559002609741ad835f075619ec1bb43ab8ab2004c12e90b5073a0adc49e43a980261564761876086f3042404782f509d2026c1608709026e)) (q (ReplayFast.packedGroup 6 0x18c436805504ce000a08ec11f0012253c130899b02361c14031836106be40a402a85250a260e74169406380aa037c18c927d052a047404d88f70a1e018c67089991302232c09d85db07c10a5618c80df023a143c4cc805509d2105c29387f90f960d841af9029132a33ac14a898085a720cc20a42d186c20d7c814899506260c5c04d8267119508ee162823a84c301541ce811b04c21c2408f836106be00244a79029132a015446582d110da031c27a83070092099c824822913323eac47b42d1823e232c130836106be00244a79029132a003c2aa8319254206ec031898107420b44119889c85a3047c1af905506062472133c0c709ea0c1c3f94261823e00244a7809b06264d7a0c6cd3b1c7e45ac1e58e26819301541694009801203240cf84e9099a030c1b08c970ba2046c02a82610086063404d8709026e0bec5b590490e821ea41a182c1124d098602a8003003247c2004c0c9033e13a4266812506c2325c2e8811b10e60984004885284c30d741af840508120ff443540098e0e0d4c02a85270ffa1ffc41a881704c221dc38985ad0d0e0ac4162800884c30d4c02a85a90d0e492c162843481930b6406441a586b60d7c1b0916522ee0e84212898281932d4c08d811f00aa03240d289951356000c3838055094e13dc43882d1001e15540e081bd06ba32dc78392d3130a026c47f840905f208a428141a58192046c08f80550ab2004c2a3835b06c2098438384ed034a026c61582671e0e144c32b80a51dce18fc45b84a710bd099e61580551196129c93e886c834b13b402a835f25ce1fe43f68ce91a6a1aac28b87130652046c08f805513021f941bc865d03490986064811f00aa0d6c1ae835f133232dc78c8988834b1c1c97387fd0ff220d4403878b0bb20982064c70305a2047c02a81a504ce0b541df80ab01920c9c4ca89ab135a21c41da92e0877f1c0c08f8055077e176c1938995135623fc43884a711a630ac04d823125c10efe4d889ad120e10241f842d585a2069413383bf05aa176c2ef890685ab146c38183290236047c02a8327132a26ac4d688ff09ee10246ac87f910021dc4126880924fa026c11892bb05aa1dd2126c35d06c2196c32e824c877f02ac16881a504ce1c0c08d80c9064e26ac4d6813b0c9626b405583b58472228a193c32709da10243e843278652046c08f83bf13822662064c6db0bb626c44d6813b0812032461042678e060ca408d811f00aa26044c4898b130a14543f2841709d61aac1bc85270cba1ff44008809106a177447980ab05761e2c2fb8848834b0154007855506ba0d7c03189d9037e000c00c806b179d046e08d832712c5046e1b0835f205226bc02a8345136a0ed44db8417023e267427b8d590ff21f2c215826725420a544c683a119d6206c485811b0156069446f83e1846e2b8214ac52300be0a52193c055068a26d41da89b7082e047c4ce84f71ab21fe43f6842b0e06099c193851506be37f44d786ab1082201c34089a8876b099c1b083b5192e26ba1dac345136a0d7465b898d0812099c08f899d09ee01541ad835f07423c1c04d92e70ff21fec3e587ed0f8a33ac674890b12c64b6418c88df06ca0f841f181e92251099e1a2811f133a0d741f58513135e0ed465b826713190ed643c83eb135e031c1da8345136a047c4ce84f7136e1c0c20b80ef012a032a1f5c3b510f20d144da811f133a13dc02a85590a8e15542a7835f06c240a4266896301860fac38184a72092194c61592b887d7258c1da8345136a21e409c811f133a13dc02a835d196e26342048a7105ea4d7c95c43b590f201540248002864f0c9c19680ab12150d1638a82d90a6d0a5e1af8361271d099e1ad835f09e20e841b29164823f047c21989af00aa33644da8429052e02ac04d890b019630ac93e88df04ce21e44b18139018e13bc18486ab032a48dc294429780aa000c02a811f19b226d4214870f154620143d8813b052e0d1411988ae852f163408fc3eb023e336414b85eb0a8e153c45085b907da0ed402a82c51caa2b5411689a519de23ea1f6c559002602ac04d8c2b0ec2099c12f43eb823e336414b85eb076a24f432e88a10b5a033415e88fb153202aa1dac35f081a10644c18d3513490d5e3eb8c7685bb2c7455142d980aa0d6c1af806b0ba50a5e03c811f99b20d741af811f080a10b20b7c40d0832262a08fc11f19b205bc16c89270582196c02a8873052e2a4216cc16f023e10cc02a85590026151c2aa835b0a9e0d74055809b0e2e30ac1f5884524061624133892710e626ac481830904be256c06386ab032a0b743ce883506ae0b6405f8a5886af0ac492a42d980aa0d5c14bc5ad114d05be1ad836101461444249411f80aa1c1c0b78aa30ffa20d408f82d910be0a5c31c867f0b5a222216cc7070276196c16083ed1a5218e42d68853052f0d6c1b080a30a22126208fc0550e0e2a8c40287b10866047c16c8922823f01543838aa309de13fc14b88e300c624641d0811e852f04ec383805506ba109c1298919196e24a4118864a82df1c1c32d843300aa02ac04d8c2b04ce10dc93e816f1246217c48888e3084e0a5a0b7c4370e0e196c28c83b510e2215c432885b01921aac17e819505ba1e6c40585d90bbe05bc43543b58e0e015421783b5094e234a1dac2ff09de0ed2217c05512ae10bc45e42678ab2) (ReplayFast.packedGroup 6 0x5641a187af0e8e2fa40b741a191c2056604888ed028e0b04159890909a22392045c9050126059442c81590d8e23840cf8901012223b40a384190116242432884d111ea23942608764833f156c2a4937319b2195a0acc165120a0244476814b028a0524968888302b2080a0b2c32101bd024e04888ed0296052417a92d1012623a2078d3151201037e0288abc81270bdc47040918296051c04881a111c902465e68093033e23a40a581450292242404888e104860adc85290011e620c7485981cf1161024648480930122067c474814b028a051c15888e11106090c06f8905195222c40a782451de2061478d40df833e23a448482431106024c048814b0bea16a42da8245217a053c18e88b081230244049c19f11d2238417f809281230244049d27d10b1024638b9255012223840cf88e902960b2447288830486024c0a788b1063a02fc38e40938296051405f8e5c8123037c48488e10c7a18ec0cf88e9109a052c0a281470292023c0488289012609d41408f331cb23bc4798831d059222c447281651105037e0a5814511c2037c144827505020b3479840df91c2037c0cf88e9029600440a2814701e2029416684d111ca090c72e827f1d0d03c611e890109f608f448081390c7223840cf88e9018a052c0a2814701e21d0c39f87910f320b34268937d11ca19945b688f911fa1864282827f0da5067e0a5814906264b42004c0db0011056611c870d0086158442c88e902b20bec062873b09fa05be66c88f482b3240442c88e909f6295208fc159023e115422c8e9a82b311440aa83671029047e88a8e9d08da43ca08ec03100d9046e0018015266e27c207ac50d021d03ce3838dc281df4b3c39440eb9d06427c7dd8f2d2076060464c40e3a102422c73d882f1e490326331859e81574b8c6dc8d3f0629015602a89a1096e265a02ac4c10976263a015c0030d6a1adc7e7401990ba24942778920802709cc641400f81d6416a004c14b02921ae417940079bca418c1ee907e8007015400180090cea015401580190382001c0078555002602ac11b80c9037a3c9c84b903703ca0b7c82c40c980aa0d42009c055003207040078555037600b2003c00704ce01542208012800f001c2a791731156224496f888506ba32dc44c85df001201541b08fff2652228419588a68187177c195409b8e3214ea03cc70f05b9018e0fb8b7c800f00240038055001e155416592b709a202c4031800303824bac969805d037a0ba4686406380120b2c1ae800700aa151c1ad854f0b6e2962003c055073a001c03180132652026a003c00700f20dda003c0130276001c02a8413159501e60098337060e0c0c17c807905720fe203cc91106c20d7c8148331000e0ac40048fff121a247c42f89230cce134405892a1019e4df49758215026a24742128cce80c7004c0318881057e22da031c3450186018c2a3854f0b6e4bb4003835b06ba01e456b40c38026026e45382bf124d01e6035883680c7004c003805506ba0d7c09d8acb080a27640b740498bba1fd4302400780121ed419e833b066e002402a8361078201245738fff2652001c4508899114e094c442400780924bac00484d1045a001a024c337078200242a3854f009217f47d585b700c5012619b8049078200241b08fff00c7017419a82b1001219d402a800f0aaa0d740018019005635049a481c109ce4c5c11181bd1aaa433c152855c809300241b08fff066e0f0419e833b00aa168400182331132229c273840d147d004e3da800984c2004c20284e10012047c007855506be0d8438980490136018c8148513254201e4028872d037501e620280c880c7256c204894a809309849c5819f00260124130840509c2018c03c8409130a030c1dc85eb0349030e0cf826100261014270807908122614024806306be0d848d684250bd6260a03cc26100261014270819f00c626ac4c4829700f1012603184e909ee13c4024819f1355004e009805506b60d7c8b1836500c5004e009809ba6520982024c26109d24e2a009c063002613a40cf85908027018c004811b06be0d84009902912b61c1c64b84cd10ca030c02483c501de0254488404986c20d7c8148009192e219409c84cd01861ac408d870700aa149c3fd87c50e8201242a38559023e098403180c3001221940e0811d013501261b0835f205221941ad88bd263e20cc0248dd907ca074c079409b8cae4b02009c01307560982009c2610012047c2ac8547052a026c4a580130a26195c38986b306321b2a009c00912960984031811b023e1564009854706b60d8435987130cae2464366863f06320294773409b823609840318009023e15642a383a112ae038c07a86b30e26026c32b86cc81370934189809a81eb00244ab811f0ab2004c3b6851281c70e84071409b81ea026a071c35d06c2038c031811b02b2047c289806300aa0d6c1ae836508e6455a0acc24d02b203d607a8922852b26ac1d0898884c30d841af800904c2257c814811f0bd63614031805506b60d948ba426184c2099e02a83e6823b002408d82f51e120472130c0550012098400140f5858203d2130c237045602ac04d8a8d11d504764888317116d018e004811b023e253c130899b0e0a018c436811d1332099c189831705a2026c11b88ca84cf4a0404d826704722272133d28101360d841af9029132a))) (q (q (ReplayFast.packedGroup 6 0x24c44b28cc706f625b41b88f0e8123003417a81ea8093003417a808b124a244c1078916801b022c0a48091009207b406f8eeb028a05240fe80f10aae00341d98dfd0122022c0a38149118e23441d090131fa6082482a40df82de03c406f88d901ee024493d88c1038e235483e87af100204ec83d84f709da232446893190221071e0b780f101be236407b81c701221524006855708f2106c1d992071862417a0b7c09102dd07b60ca814504c23c2a0e3c0f101be49ec02480910116156c00881450a92052428785110a120d9c2268121038e06545729015202211840838e70838f03c428784e901be49ec04888c111b2235407b84170a050486045899312d2265c5f788c8822303c42ad8011192e142406892a70da2121c088404981e2052c0a492d102420124202847903d90126045814b02924b44090895d24f62514118809101e215240068557038e256423c850f08360ecc4a492071bfa30c40248954838f022c0a5814925a204844ae927b128a08c42ee80f10122155c09d8503170e13a42ea820b00a222ea090c14b02924b4404880f1011600342ab84e31dd6037c78389590766083445d89451bfa08a44aa84ed0a050246078814b02924b44048840508f2071c09082f903da3bac1064121a4f603c4048840508f204844ba8eeb08122592106c959081225220e3c0f10122101423c8b7711aa105c20488d91dd6231a07bc0f1011608c493e88c081232ddc0a5814925a2024445d80f124fa071a048c091011605140a4822b15e10246078814b02924b440068557046e11e407b82111dd63c1c04883b31bfa08344a2813b12b108460458145029225740ca8818812303dc078823708f20244021814b02924b44045800d0aae3bac78383b31bfa08344ac894912aa01648d383ef042108de035809196ee052c0a492d101ee08dc93d8090846f03c40a5814925a2022c0a28549001a155c2718eeb1e0e481c1d98b7b1bfa08344a2822906ca16f4108c5111299083604582f912ea25941f8897081ef2ddc078814b02924b44045800d0aae22ec46c84e31dd6235446383b31bfa0fc407b41c7838e2302105c115022647b441f92050da107b64ae841712b104864bc841712e903de5bb88d081e303c40a5885d02924b4443181ed024203dc105808b032a2ddc42a420b829605140a4900305a63c2a0f6c14b02924b44078886302421c540f6885d05ee346443340f78022336405240f181e2048438a80f68343022c116822f12f103c655e81210a9200342ab8ae301e2292446383b303420e8c20f83671b6d06860a5814925a222ec04588d9041a102c46884f525a903c6571820b0296052496882d1128a0684078420d8e2a4d52105d2810241056683e925d042104865bb815902960524968808b028e099c14a88bb10aa23540628139046e09147d882d7041a082c12188b9024249ec4604243848622d211bc14b02924b440f641218a2a022c196814b028e1c3c83e87af0f4e048411b8806852b052c0a492d103da2b8c0784267811649ec6484159a4f605640a5814925a2022c5bb88c11922099a0acc14b02924b440ac927b052e25120acc149028a0a541808f0b03820b54571815885ab052414a83011fe50b4e1388e70852b07040a5814925a207b4045829510ea08ac0a48ff2852b07040a5814925a2022c9af829510cd0b4618080f0852f07040a5814925a2022c14ac22904cf06847f94261a02e076c578424d85ee0acc67242458116052c0a38149200640c41048fbe847b134432942378cb20bb2112c14b028e0d0483e82b1114a0ae415389408117158404541ed83da089445d830910c5089617e82ff10a907b645a890f060221720f2c0b31ba9071e17b88b4834b3f0419141a18342215417d88ba83430be418388628127052c0a3814902460494112409191b225e417c895c8117071c048808b1162024c48285d511da08dc0d2814b028a2b8c0828e831e5a40ec13888e0812706840f2808b116205140a480931202107c0f64093848a0794049809111da00342ab850309f613b411e8858848b068404588b1028a052481741a183ca0694049808b012223b4571810b2716240412281a100e509160d2808b15c6042c9c58901001a155c276823d91fa3bac1d98dfc83cb06940458405038e2b8c085934f1202102477588f0838f022c458814502922f3a0d2c093011622c40b7c14502922bc40b7819183861b5a0b7c145029205960c88f6281e305140a480f102b236f40e38f0a82b3070c0ec8dd681e305140a492be81172ddc001808b01e2240420f938b0e3e059442c855b029600440a285490aae154428586c70a02488447a80a506ce238447e8f0d089a23c404a814d07423b2c22f8ec481e303c40b28859012223b438781a511d224b447080c50086056431340f182ca216404584e909f64e2c480408b82de2164482808b034a23a419080f111c2068404888ed05ee07942878901082e01ca0f2c14b028a453c7af8273217503c60b7885901e205bc42c832109d213b447e80d120ad05be04888ed026e241438688e1060a05641a187af100205bc04a88f519b2240483d88e102de025447a8cd909f624020b7c1a502de23a20d2c14b02920c5c968416f812223b44708305026e2414386815906861ebc3a392db09f6240404888ed11c20c1409b89050e1a) (ReplayFast.packedGroup 6 0x127c629939505e231c45e981ab03d2283a063c5210a460ac437b812f086a0ab41c1827707762cc460885210d8e10ac6928d1d1a42123424f80cf14e6031c4e34435856204bc217c2630181041e08382b1025e030220bc41718ea0a04606441784fa09fc61e410785621bdc0978161055a098c21682b10dee04bc0b082ad04c609a41dd8b31020e105c63a8c4b04f601fc6298109085e315c219c48b014910be2918249070e316a20bc3bb166209fc13b8cfd1a5601fc08480a507762cc42458d4d070e105c6af410785621bdc0978161055a098c13483bb16620db45f3842f04fe302467e810700fe02943fb83951a9910be1b68be707762cc41588bd31896041c03f80a50fee0e5462b426385620eec59891ef0d8e2f5c625826318a510b66cb827f18d110ae215842d183609dc60f442d84fa0a0c67f442b989e303413c8c52885309fc625426984d2099463a4427a51a186a212ca692432102220bc5210a46036220ac5630a42148c1be8d2e8817147c29083e10d460f8c61744098ae609cc5a043f99a662c4c65543f19a9a0f0c6b943ef86da06140c08c4687db0b145ca40ef8a3a14840778a7887d712fc5dc43e784e6313a1f2ccf504e231a21f1cd89051231921f0c3c9187a30341398c1687931e0467e827118e90eee1dd851f0a460f841d743bb879201ac1dd43c79a72204c67343bb87760f4c1e38d60877735c41dd8d8087930f8c60283c91ae10f8e1ef83c717e10f862a1851f0a46498c90383e11a920f7c5f543e187b20f6c60243a9875238143e9879287830b2c33384d1264a1a820c3cc43030d0efe16c8350834737ec5ad40058c3e15ac2e18645104e00143bf81a2876b0f7c83641d58c12028c0ea43b3932e10244bf43ab9d0a39cc1398e5a87470e1c71643a1824e3b4a063c5230a3e14745358a7b14fa031c3a4437b860a043a160c03f0b9a06ea067c0cf262a29f2067c2c1146e1c4493e8a5f113e033c1598a470666134495b8b890d664a841228003036205da122c1612556164c0cb40cfa78e325c53d82c10ca229cc2758a3724fa297c12280cf0f5e200426092e6848b0b043288a7324824f1c93e8a5f0d8e0dec08393a9040a283c6a781db03b2363c12242c1a4fa297c09d8525278e325c53d92411502028c53980ef146e13ac160852b1c16201417a83030f62283c067810704090e767b282751e65033e3d982f506060bdc5078a53019e415a1bdc4e91092102420b8a6b1dd629fa1bcc2f3026a08540bb4377809a0a321b1c5510a9216e21b0c21901b90d7e35886ca86bb46a4814435b8dea1b9c34d4115864204521a9c5951d81000e0018ddc82db000c0b6435180062c3a1a2c0030d110cfe0019004867b000c80f40d58006035219dc0030ad90cde0018eba8657000c722432980063e8a193c00314a10c7e00188be8633000c5e84315800631e2182c00327090bfe001860285f7000c9bb42ed80064d1a16ec00319990b66001929885af000c99b42d580064b22169c003221d0b460019272852f000c9304295800647fa146c00323f9099e0019200802b000c00a42618006157a127c63109ae113a122c1d903b63892009c013032b05140a3817b032a02fc1304195828a051c0bd80bf1cdd004e0a2814709be0914075808b0296004c0b18195029605147958f1b0a723cba0cac01b030240e467890a08027022c0a58145028e05247778fb91f5a3e9c7de801b0c3e01d49da86770026209c0ca824e848b023c075814b028a09146248181033f2a5478d40eb828a051c0bd800d0116052436380bf033e137c0758f291e0a3bbc72d816308d2099c328828d059e0c4c18e892f032a22e2146c14b028e331c12142678ab6152432b82cb126d03ae0a2814702f6137c05f800d0d8e03ac228828d04ce0982075c145028e05ec05f814b01d615bc14a82d11f5a0a5c73742d1828a051c0bd80bf029606041309039052f006c7e24295828a051c0a48b01039e06047d342678296060481c826721350a360a58145028e3eb47778fb71cde099e13884691235098672d81811d01094e00d80138c3e004a122c14b028a051c1228f0304e23f1a122c14b028a051c14492b28487090c26384bb134d090e4d984bf134108f62548248830f2f546368187189908de3778616824304844a642318296051c59d41a183423a7a05cc2f501710896202836284331ac4560421184320442061c4bb0185083e3878aa2841b18c4223420b810e1eb20f6c5750acd07ae3308eda838f324404540638066018a0b7c40d0a7d056609c8f40829f0ac433e41118b920a3207bc14b0f1103c625d825281bf2ca479240918a92481a024c00d05ea022c18f83210092138c7758091032a230446a88c7027641f438785df00b21ebc0ac880102c622e406f84090a5d037e0a58147198e233446a855b0a92155c2a884bd0479024677584e30296377c006831f05ea022c0a3894512b2252409d85df00b205640b1892f198e25440488acb097a13444b040918296377c77584e3041901260a58ddf001a0c8418f82f50116138c775804901be0244460820f118d0246006831f0296377c2718eeb0092037c0458145028e05240a78eed02c6024206fc00d05ea022c4ac8975130e0afc3ba87730ee21e6c3d38225067e1b5499540919dd6003418f814b028a051c2a881490122)) (q (ReplayFast.packedGroup 6 0xeec37485210dee148c094837d06da34bc1c580a5251a12ec2638c5701961a7416582cd056228dc9578b5f190a05f442440238a9a15142db401b89762eea00bc3bb166204bc28e851f04c6005c5f5801b0182123458b401b87762cc460882631a72007492080bf18ae34f461180770e96006c5ec92290eb2033c1318d3d017e308c3a5924118ae00741dd8b31182234e403b8bd90e6a1f5c00d813d002e2fac5a88d3306b2148429182490aee1a54697849f0e9a10c4673879f16ce008c1b9401787762cc460882631a7205042468c2300ee005c228802906b2007409780c10132490439a922918ae1f5c3ac813d0e4a008c067c36d032e060440f4023828611441dd8b311822098c69c8523049234bc3a68023019d05065f382631a7a0eec5988c111a72148c1248d2f093e007428e852116f213045b740298052009c1fc413f86ae1cd2099c4c309722de2083cb73097a2dba077c4bd0195031e2a68656814b007428e85210a462da41b88b78803b007405280c70df604cc9468d9102ba120c90a873c803b031c052801d06d64a946628bdf07ba335a00ec0ef020e03bc0b081330df6088c052816b018e1ba428e85210dee4a346c8836d0d3200743088185041228a45158a27144a17ec25e8d9281df0dac052401d814a109c0b5801d0dd2148437b851f19623294351928d092e0db434c818501dd041e052842702d60074290851f020e33f435192bc820f02942138107003a118c23a83c6819f339c1638c84814b033c0d580a5017e30ca052c1b1035604fc0b58141081630f422b81e9092e02920f4d20b0c4506c606780bf035630cc0b585230816188c24f8249184d06ae09f816b0a46023c1f181e90356092490584970362127c6af828918b506c60b5813f07c61164052c5210a3a2ee42918bad018e0bd406780a507761034263807317760b345cd41ab82d61ba437b8699035606c40f4c16b1b2e0a2463441b18a3a148446141ab82d60f2406380cf0dfe04cc1f7848f090505ae06383bb0d8e2cc2094c3950829031e067816b0252031c1418c14818f031c0b5836d1a4a098c1ca8d1a825304a4063826318d21484291837d03d105ae09481ab02d631a20d5c0c707762cc409481b103561224291824903d20a0c68e83871a3507a662d838718ad06c606383bb166206ac244848d0a4609246198c27070e308a0d5c0c70aee033c34a8129003a1e7c2c280bf182d05ae06383bb166205ac2468d25050630ca0b5c577019e1a5400e879f19e9050e1dd8b31091234f2063c129018e31d46958283028230f2063c1430252314c14480c6828704a41428287181a050605f80ce827f0eec5988423182230042054129825204fc920836b1a9a0f746d3413f8252148c920836b02ba30242a18da723520fc2094d28d027e0a1c1b6836b02ba346c2a0838924e23472067c0a5019e345c0948cff050a0a1c0b54129814a033c68b801d19be0eec5988141189e0a2460d807f021204a42198d02825302946898129014a344c28f852324c6050a0a0d28d014a033c68b836d0aca119c28f8521003a337c3518d0b0c3a0d642918d130282340c22f81ab189e04f45f38be517c2498c3208d091832209a0d5c0a50282340c68981ab251e04a20a0c0a51a2606ac0678d1706da1594233851f0a42007466f86a31a1618741ac81b10512313c90481c103e632fc65385fb0282170c9cd41b187762cc497c8c1a8357033c0528d17003a337c1dd8b310356313c2c18289183601fc08484328357344c2a185811a06147c29183af028504a61ee8be4819f029400e8cdf07762cc409786f7019e065c0b082ad23de04a4363842a82870f0c6844129814a007466f862b0dee04bc067819702c20ab412d83bb166215fc90186c70de204a41788b1303ea342468983cb17c9033e09780c10aee029400e8cdf02960eec59886ff0de204bc37481290dee1b1c8f78b89091a0ab4178879f048a000c0d883c0803b029400e826f04da09ac0a180cf02d7313c946813e828730f463a81ab0c35033e92080bf1819007612080cf04ea00742c292411a5500760678271048207a41b6801d07ca0e3c603401d819e07a41b6846704ea01d40a186fb026649046c8836b02ba4a9490a8cb91a9a15046048cdb1c1e009c1aa801d24e2327c6af8209030a008c0b5426387764ea459841e9a51a023c12083bb03d22cc2067c24107762cc406380cf020e07a636383e0820f4a3431140cf814a033c08380bf251a313a0d5d28d18e9041e13983bb16621b1c0528bca819f0eec59886c7014a186c05f83e71a2d031e60f80a5017e33fa052c0a5251a0ac409780a50c360302052c0a5056204bc37b80c702c20ab421740c7814a0ac409781970aee030405282b107762cc437f86f1025e1ba409486f704c6123436382a905560ab4315879f1712091413083c103620bc2052c2b10dd2495415880a5057e0b0c37b86e90d3a10b428e8521174a12ec5d440a5818e105c1dd8b31014a31d408383a51802319415886e90a421bdc216869d093e19ec54040a5818e105c067807f07762cc4083827f04ee2f246958109085a029424583871a99033e134842919f9031e158812f186a041c0cb82b10dee04bc21a82ad0b260aa42bb82ab0c5609841dd8b3118221bc42908129018e31a46328c0d074a1234363807f1712) (q (ReplayFast.packedGroup 6 0xcd4146835886731d9c01442a38dd61bf43084297a012401c1dc900a842f48746db41df8b360a8a0e1c7130c22008408082d50c920d6a0b3c28d005105960698028814f0ce403580a7042e2acc1ae81c30382017496f8223004217bc63985b702ca10647b041658386070410b80a700ba088c01092df0bde0ce40b280330b6e48ec55986ef02ce31cc1ae81df07f23dfc1f48f88842f05940538217067200cc0e082970c26343c2c981c908533fac0de42978672029c0b28033042e0cdc10a8297255e16ec16580b4852f0594053821506720d7401981c3066a00340e0842903be3d841c682971ead10a619a8fa1071a3dfc14bc1e117660a5c948921686bb070c7ad81df1f1d059e2e683b706ba13742e6929f06ba18d417741658386059c0b243f994de08cc93d8b9886bb00cc2e6929f06ba0eda19cc1c31a9d076e5d9804083af008410941c38386076c0eb81d91c2a111c0359143005e0e1489b41c383b6075c0ec8e15014e07048a881c300ba088c01083390889070e0eb81db22a2070c80b81d91c2a00cc05383350382085410b806b001a450c1c691370b3a0e045d982972522484a19cc3930e890b0687582891d31072602e9173066e034c1b941c587f245120c8c32901cd029e0e481df03220b040538d4f0382071478b8bf50a96150c4f08c6f067107260c88d4f0582029c0e08c511ec607242148f0a858306446a78453038a077c78b81c117ea152c4f082c11f4201ac8228f8f06fe0e347bf44538322353c0e08f6303923c2c5fa854b13c20b047b0806b208a3d6c1bf8419871a3d5a0b3c1c502cd0a0620c8280888302f40144191814e07040eb81c303b607642208190888f482c8984441a02e349c70a842993c22fd42a585430673172c09485b8832306440358dce8323373c0ed81d70382064416089e117ea450c8a890450a960e341bf91368323076c0e181d7202d029e0e081910582029c19c8f590696110422389e117ea01ac822854b1eb60dfc2148f56888f0ce46a74445a40e44c219cc1db069607040c882c1014e110419c89e117ea01ac89f90450a96450c1bf913708530fa4140433983b2076c0538e148503288452d41dd85023d920c8c0a702ca0644053c1c503ae029c0b3c1df1e2d029e0e082c103be059c19c81d7106e31bc0ee89e117ea172c1a580a71d9e287c69a87192652296c04c81e924d6199452080c314bd07760c19345264a3c02053c0a702cf10a40eb81df1ea1029e1a58ecf055a029c0b38445083e230c03581dd1c2511161a5916f0cde1b940e081011d9e3a2c2dc8616888701fc00a40a78696070476780a702ee164c6a340a78696499c22180a7143d110e1a58ecf083e49ac6fd8cb7055a499c1148a5b0bbe016492f816f8e0e131c32d816e888310a40c48183031e3bd49928f6088533d1c0ed90e8833f10a40cf443784fa0a047974435851a0302192cf2f1be2428a15dd0e315422a9415d80ca82a30c940a84433a6f61d7a218c13100d910be9ab8ce30b7510b637286f50c2910ae0ff82e5040910a61448cae884f089c583840d1615108e0568dbb209d0f261e480ca883308cc1138b22882f412c7a5817d1f991056519840d1471103e7a4904702fa3f2a205c18303123bea06fc39f01bd0fe61448ea887e30a248a543ef955e103455343e7828209721f2d16f09a2163c2dc43e3881e27da134c4d106e616e42c7826880570cc4015809887c33c9c73e8271206d0f2626384bf16f10f1e744828904e2437a1e0c06d1946023417d43bb81ae034c00a43af955e12ec55543a59afe4b5a1a2c0d106890e765c18af520fe0ee48364383883a48821bcc3050052016c03282ed021d0dce19980b100510db632c86e526964e921acc05d00510d5e2eb839d1cc10d561aa8419081e409c5364355950a10348138a6e86a706bc06b935124290bc605980c081f306c407c802885d71acc18986cc84db01a405882cb256e00a418c80b504da0c1406ec03b01b909d62f3832f19c6017413a824120e909d69698ce326be179c390832f05ca00ec13a81bd25e21a3c7f542d1842e273a163c0b10ec20cbc02e9317005200ec0438014855b2e4451680cb057628c200bc01706f10aa600b8352854b005c7f440b7802e02da13ac0171b9909b600b82a4836f005c0db426b802e4172134c01705d5098e00b888a816b005c05a4245802e12ca120c0171fc907d600b844483d3005c7fb41b1802e32220d5c0172465065e00b900c82d7005c6434143802e11920a0c0170c5d04f600b9308810b005c0424135802e20f2097c017255504a600b926c81cf005c16840cf802e488a052c017246901ee00b807a8133005c3804029802e04d200ec0170c5a35b200bc017003a1484291838507220df46aa401d802e00746bb806b17f20f746c9401d802e0e1c00e836d072a005a00ec5230492354400b8523049201ac3ad8bec802f00a490586e9002e1bdc34c801d06da029404c80cf269a360a067c0a50052482c37480170dee1a6437d80990c1e0db428e8523019e17e46d3867720ee2ed2067c0a50052482c37480170dee1a6437d80990c1e0db4408851d0a462edc33b8d5f1b4e0ef46b98b490eaa127c6c440a5805202646c98d77077a35945a883d717f1026628e852324161f6c2104029805234f2025c0e703c6012a014c017003a) (ReplayFast.packedGroup 6 0x73c4f08f23077a037a085c111021600d40e785e50c01073e029802117f9042e0e7810b03d232dc02987190222008400b920b20da18541dc868320fd07a60858021002e42220e7cd350491042e0e780530e32070408892690042185468789e1002e070406f8af107a60ef47fd8ff502164a42029d20b03d204440e092690376005c0108363031e014c01a839c83d33fac0e0811100662fd45fd85e725be164c0e441b5851a005403d80c0805b00b41c583911ecd059e7bc8f6a822300840e088d724d22f3c09a81670e32343c088861482cf07040109269179e10c446b8ca306b23fac97f806c804301ac0f481b50042059c333871903822f3c901857f0d3107a60da80210e32070460581e900664bc43b7861083d304d40da802102ce1c640e092f10c22178480e92b6836b00842d881b500d607049018bce836b059c01087190c1607a42d885af066605242e5826102824ada0b3c06b02ce06d4110421f843e362a110c0210e3207040af8c2d0c2106d60e0926902cf2f3c0a480210e3207040b6813522e64b7c0b3861108ce04420b3c0210e3205240b6917325be070409a822103ce01a420e841f080a182c90585b1019e04a404c832919c619948f88423002e0c940f38135106e48740a4822704520b940da81668453005c0e08323258a042428884e9166608a459c8b9d01da2e4a114c4bb0a062e6a113c31104fe28dc5168a191472030c519422196fa3f8417341e7802e2f7466a81e71889087e1e591ea83af0ab406582c5169506ee00b8ca119aa073c62240218382056c0104063807606f40dd80d30bce0cda010c06900d6107c09a8bcf00420cc4172802900c61c8405e925480c700a405e8373241a47c42118b91079100860358bcf026a01a40e0802126fe0a8c677806280433fac01081b9066a087c6918028836f144424d416ba12a0e4c8334135802e20dc78f8de103ce417a080c0031859029e1cb906a80c704d40dc40218076463200bc0a700ba0cd400b8021038249a4817810100c6089c0eb82230b2645cc136806c814f005c01081c124d240bc0808063014e3b3c173832f26ae075c094410180c616ec01040638042018c96f859325a6158419a81011a1e09b48b941018042018c96f859325a6017419a80a7038233447f5835908a602d601d81bc80c7005c01081c100c616c45e6932924d6480c01781e5045212ec8f84063802e008405381c102023fac69680630c1a49a4034902f05ce06e41728331013205ac90683730ce5018e00b8021038201b493481b6802f008400b8bcd0b76070400b8bcd020201ac4144017816a070401080a7047e3b3c00b81d70465005e19a81010ed23a4c98b8bfb0b26088403182e505be005a11fc0b50042029c0e0823f066a017496985e7048200cc11982e5085108fe0e081c7016a008493480a7067e1c64994868f070649ac140840d06aa00ac64e823f06450d5601081c10c1627841cf433f83820084934810124ce0e9c9358feb17ea118a11fc1c1038e013414680a701fe0414085802124d2482c1d0821d187208fa119c335262e018c09441d9a59a4dc205ac021085e00840e081d9046601742dd81d7044631f419b8593016a45ca119c5e70e2601ac30a4229845208cc3f541d980d60762114ca250452297a0eccecf0382008493481d90e324ca430a838324d6278411fc281081a0e7a0eccecf0382008493481011fd60e9c5fa926b08260e7a0dbd2ff205d02b637a86e70d39015e19f8025010900b67b783851ef50086010805700d63204767926f004201ac01780650382015c6408ecf179a0404200832f044e302c0db80bd03ea00a400a80d3193a0e7c0168355015a0e5c1c5823e836f008464080570e6e3b3a0b2c28d02c9063e0328305009a059a056c057084e1052010c057014e0704605902f19f20084767832f23e20e5c5888069015a02f408bc3e9036d02b660591f100ae00847678bcd19f200bc0569255252e063c3728c1c8043302c02b861323e2107c01086110e3241d408b92668043302c01781c10042076223cc3290d310b9e2e582e688e700d419e8267010a12ba238c08307cd11962bf869e845707d40294227811608ac11388a885cf0b9c0dc4463898e3c4a22fc101028508de3718236858f1afc22f421d80ce00a202bc057040e022c0e09317004204040f582d880af081c04581c100ae2f3408082c70382015c5e68101066a029c02e84530446056c8b9854b17f606f467c803b06b248348f880bd252e118a02bccef040e022c05381c100ba015c229821d08ca0dcc1828322843b070402e8335014e08741118e9306b2119e05e934888cb00bc0e0917325ba15040ecd20703b1015e0e082070116029c019846500ae0052232c207011603fc1ae44639186063c0564419840e022c19a8099044611542cd9172878f330c336826087473a241e387791f35076620c835b03b20e8c70b838f1c450e8e1ca83a286b70d6c7b3838f1ee10d6e1ca83871ef90bce001835a84af095c17986b704c1118604292a688bf1b1404c445d93be3b2222ccdab1b660f0c6d7445785520dfa22ac66f0cd60982229c20701160cd40d782e502cd111e35e809884d71c44103808b0d1a09ac00144458d1a1a4c04c44199c5607641c4cf971ede0e247bd43f985ca0c8a1f4c2e50051029e60580a686bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce010892d017a01cc102820124824b043798e771c961ab435792af0af601a413092df067101ce010892d0e260e0c61582b105ea0b3c0b6917306fe4b7c0f280b7080a030c34a85b10d1e0cac30586c901ce13a45ea800100e612ec52f8b2702c62e3a061c71302da18442f08100816f008418b892d0c26046c774928d0016273c0ff40a9807606fa02ac493010a191a00dc4c1098e006a024c22d073901162ad8011028a051c95380ab006a01541d984a5113500ae04280b6804301240108ab9009200840158ce3141202a438780c3069a0ccc010802b19c60124504813b10fa1c642688045083a282c5d981e5141e03c41cf8a00808b1cb402240c3809200840158ce3141202a450282b3140502a606185a1015200ac67180490042282450b87090e260314202841d083e182c5058a13098e04ec607820f274a0bd43fe86590dbe20d40a1828b140e18e432f835f1421031638980210056338c0248a09018602a47758a0b1572285c2d0813b081a411c9d28e8b0cba4b341f28a04818702a40158ce30092008443e8a09142e184c202841f1426070c72a40a98056012401093290152284c061841d018a283c89e80d90976440a062c24903c9030e010804901524ca4509802b1dd6282c124840d03ca44f488040a9a65200ac671804900422824509870f0276184c20e8a0b19de28040788a0f0cca390204dc155240e296202cc0690051011e1e38098805700ac0238721059209d43ab81750c21011e0108049008e107c509841d080a00ac0b08bd5028e0ac4504813b01524b4c2f3805d00b2090401d8071142e3fac1b681bc80e30cac0944059804201240238405083a107c67780a8808f00ac0b08bd5008e164c957932500c60b2c96985e7194600c47f581c917f5011e0158713166e01160b08bd502ee4c9411b812e80570ac4024802125be00ac04d935f059249f4500887b10fe280c50b82f5062628144dc832d140e197406280c3080a107420f8a0b1426146c02c85df09f61c1c2638139152e2bac63d815905b6168c2d28045008e0dd403886a70d521cba061c0210092026c50b8eeb14163ba404b8ab9098e1034841402ba5be0124010802b080a107420f80a98152030a0b7c2fb2419030e1588a0114060b3c5048a0b142601642ef816e81530ac41658a051402280c5048a0b14261c3c09d80590bbe030c0548a0f137207941b78c7b09da13dc5089319141900ae0158eeb25be0ac402480211402280c1678a09141601642ef8ab902df285c607816f081a0bdc5078e55140e19c422f402b9dd61c4c96f82b10092008499482cb14262814500887d14062824387813b1416030c2068a0f03ca19941b78e050faa1ec41a1834705ee025c503802b0c2d03ae047819e80c733441ac817680931c4c0758049028e4e4c1109325255e4b4c02e83730c2a018c1368fea8093075c02480eb00424ca41b8830083af012407592690042078c671837104161bd404b860b22de075c15d82f8841703ac02481e306e209249348021074e3fac1b18713064a0b143af8433074a02cc0b486ed0aee0304240872683c703ac024920b00420dc412481e3012e182c01a41e381d601241b89329017e02f47f5836324164b7c9348713004218540358069005208a42e983631fd61c4c1248d2d0ebe10cc1d28b5b0dda15dc960820b029a0e32024d2df01d6008426880490df22f540f1937d25362aec1b2809c83c71bcc37e86f901d616bc5e693290e2600841588695000218541c186cb0e4e101446e82f509d20b920e3ced10861012607580210092025c6bc81e2809303ac2d785b1179a134499492df24d21c4c010804906820cac0c880e7019e19946e88325241610b43658069036a071c08b8029007a173a0e3c0bb08e20ebc0a6cc59070e0532024c0eb0b5e16c45e6868f0286039c00681c700920c8a075c71301d6088430843a58ebe10cc37683c686530ca45f140eb82b61c4c01080eb2652137c30886f51af210ca075c713004218442f085e3012e03aa1d0c2c3057e2b6a1cfc26d25a50e5e65e817d18990e3655783ef1516032c0668aa085c70b8c12d437186c6017c69a8cb7083a292c63f92210dca1bac23941e38c16482c01ac1e3006a41cc1c2906686ab00f41d84341811622e407688c0867f103c20581d6837b050c0de4327809a0052192c0e1082d03ae61680eb00050be6905824920820e1482142c585f213042628afc857f0afc16280ca862b1c241a04307810a1132153c37304360a9a172c3af05ca2a6c5098abf15be2bbc1b883a881df2abc0778aaa86031be4000824908650be657684c715d10b9e1b4802485cb01cc25d8ad28347068c663416582ca0052156c3c520a9044e006830502250a0618089ec848b112c055423f85f20c1c4f5423386660a5400a8029010e0aba114c0d52049054e46b83c0803f0e940a9801f22ae0e348bf41539aae0e2c0a94227848a12c413042218bce2d120f4c327002a021418a41e3a0e241941c3908283af3c947d9817f208d07461988028839f2e440eb403587220e2c8304021804200d430941cb801a000c365411180ea323a085c07b010a125a06fcae5039607440f18f1680a700f406a83b6806b00d46bc81ce806b042c0e09269002e3cb465b811100a600d430081ce80a7042c01080531a1e07040889269002e) (ReplayFast.packedGroup 6 0x55a119c26904650a161428ab4838b07147ad4225908e08941ea918507ae388214bcad110922ba206fcbc501bd09a60058269005102e605c83568207040c014429587fa409c2f484da845f005c117428f800607c404b8d3683b30764841425781a6095a145c02501fe00a20a7c14f019508be045887d045e23620dfc013110d020e04181be83170d6c1c441859892062c0c28e5685132d7451a823916e909d60688274843b0e1c0be8fde829b05341d1416b82d628ea0d6c1ad043909d6283810e84df3a8c7a78271216109b622c845d07960f747594269855e035c58141d193b618ac043c0870106074412d425384a63c7473a828920a1099e06585ad1b3908b61168de3076a41a2116c22d07b20f6c6f7422da13a0f746f5420f979e0b7c09a4007841e001a0b5c22d047208bc58240a7814e05aa132d28d08ca057212acd7b0935083604b931703e10236106808c84a710dc72d827f1d09094613782851e7108b65b1822d161909161be83810bda4112053c245014e4192122c39104830e54843407f80fe2b1a11fc14f115908de1fe83fb25ea04ac37042278136097a111c5cb0b921112075c0eb075507be0f782268443296411090f9070e4412110c38f072a43b20d6c5ad035a2eaa08cc119031605f47ea421d835a2992107c20f26ce37ba107c3c30796378a105c171253e0ffa104c54b0a8616da04cc0991a6e36d20f4d17f1dbe11d48ee41e3964a288a0ecce7b1e4a422c81a846f04a5075e17d806c839327e41f189fe834315840d0414f829e19e4826867720a1070e18f8400837b0b6411141ad8b56169c5334179a72605cc02e8178833f114412241939d023cac138903880970a0c025400584de00120c8c1050ef9060e006833a82ef005c580417593c60c0c11f416da7220d420a1c56105a504be0a1812e82cf18cc171406180c20d4a0a0c33506b1047e38b82ea820302242244097802e025a073c283050a3a92070ce791e4209c4819406787da2e3415e8ba0806f00dc01d81aa808b131c557402182ce3e2a001d3290006011495b80211902000c058804500ce00842a0806b000602c40c98045000610b41474021800602c4010804506664dfc73b82af04421c4c04c406783b216e2010c0030042019c305860d00d23fac1b980e1264a09a42bd81ff085602a2070c06706c6000c0348373060a1074058833306320d54305920b00424b4c96f81a7066e4b34044807b0aee125c289883e80cf000c46b8045085a0abc19985931946018a022c0e701c2000c199802100ce013c0a582950089038607380e10e32052c0b680030cce0ccc08092f102ee1342080c719029605b4010860b0b6202640a082610b962a3a073c0210296000c07087190c2a184c2d882d504aa046a070c14b00060ccc05880e101ce0404128805901ae0052080c0b1066601640438a4302b9039e070800301620ccc010810101c201ac070800301620ccc07380208203026c10e82e105d207f2073c1ff029601a402c831900760c146ae40e18006052c010811b0016021c128835d06e601943098021251a3fac99940d981b237bc3e48de681b3036483283dd211103661eb83d120d9026e0ff82df04090116014808705ad000e0228ce30136000c0e740c594f2291452e4003813603642d785b1023e026c06c81750b6216bc01087130706011467182490006013c035806502ba3ba421680c50dfa038407340038136036401087130706482c2d885af008a24b419580c50c1601a4001928d038607fc90e81ad036a30fc363883e81b31c4c0228ce325e218442f085e30eae0bcc0a2817b01cd026e080802101b2013c04d804500d63ba437e819e8203026c2d785b10202047e19a85610bce060c0c84101813605d406c809b008a0402001c191000630fa080d20b0b5e1c4c1c1806b018a05240de40d98136482c9468100818b1c4c774842d0bc2000c34e409b99024dfc0228e410e2618442f086131cee0a8c978838319c601a46bc80c526f6230c04d40c59c821d5c0bd80c502ba0dac2bf937b0d921e942e384db09aa08640d5811f01b1070e2cc92c0837b155c04591a90379067e1b1819e837f021c01440e181c20cfc32182b926f606d449d84bb192506f614b839d04123f2c7e883cf1f91067e03281b4830700840d492d282c702741c38d0482b305640b18f8b04ca434a0b1c02d04ca433c1c290c682b305640b3826521860e1c8664159805a0e441c582652181050e5ea817f0306311209dccd507ba2f7209cc1ad036904de1f58bbc825f0e5c5ea4101808a00840ff8da518761e92078c00d05f5039e443888d0566225206cc01b0f1a039c6ed40c5984a412a061c137153a274432d8a4680e731ac038cead1eba09c485c40499e6a0e8a022c0211856030c03980c3004230ac9948045059e1a542d88071241600840278713070630ac03580651dd20314300808b114a01244ba40718186008461582cf0e2624b418b8383255e02f405f920b04924a3496f81ff0dc201c40008025013a0e1c1ee8d5a8187008461582cf1902036406140e794ea08b459c40d9925a0082062c6fd03d102de13384ae80e70b3c006832b0d2a4b02022c71300420e0c615852500e601ac0328051009e32047748e4b2416092437e85e10bc60b3c0f280bf03961a542d88441062e07a400883610089)) (q (ReplayFast.packedGroup 6 0x4e3400c80bd2416054c032806b00a2481c09e853106d6150c2a48bfb031e0c9c37c939f000206ec05b875e82a700640518153029614441bd415382ee006405192070a920dec23e815282ef006490580bd271a481c2a48305278a016200cc0bf003101e603c81ac8287050c5438a63150a0c542d3860682872e9c924814282cb030c5df8ba700f2050e52f8a67035a1e8a079c5ad0b560772061c0f3018627546a240f381862e9c92481ad01e6299a061ca871392298c54285a7018504de05c82ef04f101de2be8a168093099c0bb8a0280330dac02480032416006423e938d08a201dc16482cd240e151466c871704b605bc36580b90dda4a4c1e440778092482c00c847d017a4e3416c82410a0a336490385410a8615141c0813f000604dc11581350ebe09741338076826f0034001820503fa366407791cb046e101c09b413f9cca072a04dc00d040a07f407793c080930dac0244091942e284c26382c280ef473c8ee8edf105e3e5a024c0032416006423e80bd271a1144024849d252648bc69881690dca1bb437c802f08ae30e414d80eb04ce4244795903900ee3a02024d38d08a2000c04d8091059633640b79207079215041c08048823f0eec1b9409181364e34228800301220b3466c831d0223074c0b740e3845e08ec0df4091803211f405e938d00060b3c1208c2d1cca02443628cd917c6065c6e892070a86038c21080d70456054a071cc3900be0a54169840281af07040018421080e31840018d3702d6038a04dc019017a000c04d8333053e0b1c90385450436050461c8838813702f4001829b0282026c197834918720c4c142409b817a0a6c0a08173003211f49c68003059e09046168029187201640328e390d8a0a94203809b041e0a3c071404582e645cc0bc81410a9602d200cd38d00321b42018c43d16b60bec00a920d01ae00ec0a18e6a80330594905836b271a1254228800319b204fc197811f05920c74918816f03a610e421e9187022208ec13380cb00320bec00a920d006233e4022416f8746099c8ee8edf1f2e436c204807510564a2c5ec413f82ca482c1b5938d092a02f41678241052204fc21d843d02de068c6638141028e005456480d7064505be0a5825f05c205ba09fccd924160dac9c6849508a2000c119817d027e099c1e491dd1dbe3e5c21290da827f08cc00183a31892090c09f81c904fd05f6905836b000603a41e488c3149e04fc2d58762822308ec1338ee51f3a3fb4870909b23be15cc0be8110847703ac0178048830b06140754215a2e6165c10a817883a70f240e9875e801300240e4423382961a8c0e4c43f108600520b2d38d240e15e47328f1081df01940fa816480e303bc3af8070827f230c2d5828080ef01dc09f8bd881d316ec134826723b1039616786390006039411d814b053a0a7c119805d00d2017c0328b1b1cfa420c6f480e9039108ee00185bb082209dc54285ad178d03962dd826701962e1451c89ef16c23b7c072823a85032f0c25f8bc684b72a3412d427f898e09fa119c333046509fe13f84ef137d09fe25d8bc084ef1f841f040f38a5e1e8c3fe8a47106a03ca0e6c1cd1e5502de005843d016d095e13b8b5d10922dca0c9c19307cd03be55280ef24922aba0e9c01701d500de01b82dc8233046464d40e7a562039a0dec561037900460088256800b074c002423d8296110a0b2c33102c9015e0088056805b08f463f4021805a00820e5c711039509f619781b084f7039c8fb91e482eb0c240ba82fd13e509e60ba8b5505022a9213bc2d505b62dca0eecbc700f22eaa073c0e704ee09e40ee8e6084f309ec13c8e6c81cf0a840738f53050e397a08ac511022909de13e827704fe3aba171c08304b1097612e87b90f0a39a2098c1310dfa484a12ecead07e23d7210ec12504520ff20cfd28907fe05ca03fc16b029a067c12e807f03c5062e0c584df043a35d20c2c3a3030a230a16fc2e3059d09061998c9483db0b7c0f68f750aca3dc210ad39302e6085404282fe83270cc412c40a7814e0902070c0e107c20e540c942f3813a00041ca8cd28483420c120906485530aa41c0414382e21cac0a142ad9bc20ab482942eb8e3611e214cc1570532423422d906685c7115417142e996ba49245b9414382e22ecc73f814285cb0b9497e908485cb34046f183cd1bcd07162409292826f04dc13383c9238904560518114826f07145ac813685c738f416742d389b60b4a09bc13713cd03f607e802885bf07b42b9856923150b6e2768b7085b33ffc91782ce85ab13dc2788b7e857b0224683428584b6154c1524251892e489c05c413784a227ea043c08704b9006e00d8136838b07141428f91050e399a157c3c507ba46f20a8c2af0731031613e815080cf019c06242b39c760f0c71142a385660a8c06582bd15410b4e1fb802885830b0416983db07ba4482169ce0707b2380a161ca09159a284a160d0fb21ee0f7c6fb41fb83f63dca099c43b092d041e0658133020d0afe2d58afe83df020c12e40478166011c0f786f50c5227f2126ca09140a280c1268a06856f02cc5ad84b122e50416082800d06ed0ad615a8a7d096e29d215ac4bb098229ca159ca17140a0adc50142af857e0e8455242a385860ad45614107820e032a150c2c11e8d09c6041825e84d3436476e82711f29055e76b82a108d2) (ReplayFast.packedGroup 6 0x12342438d31039e0b0201fc01d001a00fc0308335006e2872030c06f007e123400c800303e208b201fc01d00da01bc006800901820a3466c8405000600fc0f080610416108201fc1730ca204d43af803e80df002400e800d00de11dc059827b01820b7409a8073140604bc014406f801200740068019000604d403780bb01420b7403980290dd61bf4198812f03260932039c01d0012003400c83bb007a039c13c80f280df0304128849b092e048c0578a0315422a945589227049e04dc15c8239207d011e2dd81cf008e09bc55680a50071011e2dd826704f2439a01fce930b7604d40bd82bb02c900c61418278803b336400e402d8256054a00ec031005a002401f8373001200c401f8c2b003900fe095805b018224b416e401d8012006400e86f900024df403781cf005e058a00ec031005a002400c81ab241a000c0368421080a0bd4255803f00aa08542dd817b2482011c24d825507ea1b1400e403fa6fa194438884ab0dea086400e4031806200b401f833301620164039403f807e01ce016800900da235c02d80c105ba08f40a481a4807f00b40048019000601a401f8651015a1a7c61f810b016e008c02c81ab241a0a3424b8c7f089e0eb4210403f805a0064001842100e615840a08a1d15660a3401f819e80e7000c03481f100de48340398c67000d01ce2dd807183e22bca037c13b0139015646180c2805b33640164039807201da016c125005a05140048019000605740ad85430a8a07cc6518421045205c470782a704ca2d5c023c1cf0f4900e62be82be805b00b4018c0090e6d00b609381230012000c01685bb018200c42db8549077600dc0ff83228063198c9be402d801200b4328869e805b328c2028127024a048c17a800900321144001801307760c6419181c103fe00dc01d8199002a01bc188800704da1e940c480c4802705240d08013125a2f3c0484009817a00b400c8009248205740ad928d0a8230ac120805918720dfc00f402d8012051405f80192482125c0448015007600b4100815a805b00240ae8543251a056c920802d017a006461582410052016401c402d801205742a2815b251a006405f9241092e0514092812701aa022422780311856004600882ce80130024102802d0032002405e81ff008e050418b86c7277a20fa023c009003207fc49680bf024a049c01d8015010a12aa016ccd9001207fc0168019029601b2016c0bf0032125c004800303fe126c01680bd00d2016437e809d277e1084201802f027500b60ff842b09b2022406e4011817e006424b849b017a090401484d90d8a0042004c02d24f60022016c00300124a14228804719b200b2023c149045e004c1a7402d80120cbc1a4802d0592011c00c86c70449011e05e80bf0032000c034805906320eec02284ab0c9a195435e81bd010a0af422781170842011c18f85ce805b002493d8009059202fc00c8497244e000c942845101c6336405e8009017e0b240019285059a00642c18497244e1144001831302de01140e9823b1b5204cc0658267077e075c67c8a8b080a2abc55080cd1405002666c80088023125c1208c2d1eaa0072004c0bf0032000c00480110b760b2c34a92af04a20a3c01681e704963302016c003002216ec16580bf00321a5424b92af051e002412880bd00aa00b402c803480ab003400c83bb057a09e41564011817a00640018011066601540a0805903e2029a02ac009001a004405f80bd059601d41588003024a0eec06a8ca300aa101423f82d9026a1d7c03c828f053a01c4039827880f301e484a405586660064249803100a901d6199800d00321144001849703da00c411980b904ce0f2476f91471c9a436c7cb80750335004616780191e2a37440ef828f15e5002605e80bf0032000c00485bb06460b2c34a868f066212ac24d82c7244e084410981a50a920eea004c0bd017e0064228800300220ccc165832300121b1c049814100b207c406c409380060eec170809303460442004c0bd00220c8c00c80bf095600241998003093619340aa814100b207c417241558666006409283bb0436015404981a280130cc40044011817a02fc00c8323059e0cc42558f150e2219440f58c2d0012489c33286630b06113c00e801100d2052e02f8216823f047c15982af0796459a0a1c6e50dda4db424686ca81e7087c447407981e6050c03c8892823f46241578e52814b05d413c40498a22075200cc36b023e0064024804f240e1524146814a8093000c9c680192416047c0bb804909160b740ce80a48093000c905869f00ca03040aa812d016200cc0bc920702f6151402481ef047505de34f8147045e05ec11f415581820a340a3822f02f6094c443411fa40e152400c811f11ae01b40a9c05b02970b74060411fa40e15142a0836b0006482c00c938d023e054c34f80c1015e02cc668822702f63364228814a823f01a490385490a8a15041b58003241600649c681770142055412f811f23ed055666c8003271a0064905836b240e15042a2806902ee122c05d8155258a0aaa0aac003271a0064905836b240e15042a2806902ee122c242869f22e605ec0aa88c3258a4a4a0aad1f1054605520bbc69f018204b40588cd103de05ec11d826719f2280a0a9c48b271a07fc496819d006d030e0e780c28297230c0b740b78292052c0d2800c8033))) (q (q (ReplayFast.packedGroup 6 0x740ad8405018202bc0048003002e07440089349252a2f34038816d0e22065a008c003002e048c39b8011007d005e34f8041002e00e434282a3223501061298046803b01a400a80090006010402280b31baa483402982b726f605a4060807d02f619a4226827d007a068400e404580120da400a8069008201ac2028d99001206c40228c2b001206c406080b1015e00449a482ff02e6193c0f580c9125a07fc09c826080230bd400180110d8e45cc361853302f60152022c0c1016202bc00480030d3e011494b9255061e1b9c12c82ff02e605ec0c28235146a099c0f440458d3e030405881cf044101060348145008202cc9bd81690cd200f2020c069002a05140da8009176201ac00181b104ca057492080c10a8a02c423080ab00820d2c10081a700e901069208069001206c45d880ab002a03040588265000607cc50e8c2b00e900c635d80ce805716ec34585770d22084c223401580120da40048003002a01ac03480bf017a016401585bb24d24a14011839b0d2a021c02b80eb1666246c55483bb064604d2015c0bd00b201a40358015006249ec0ad82cd059202f405f800306920a6c015801715e60384944804104ce045c0e6402b82b60024001803900560384740906b212a11b4554402b800600e40ad8009005e025c1178319077600ac022816903161a142088a02806300540358069017a016405f815b00f200341dd813500620e6c02b82e3008a038413c8119140500c60ad80bf00d2002400182cf007200c41628685083639ac0ed8b5a80633e5c8a380311dbd01e600483f9064600dc1dd80db01a62bcc2a8855b089a0b641c04057800608bc14783bb0089014e9c4810102d10056004800300d601a405f80bd125a00a41dd80150b764a14946802304121a541cd81ff007a09c405480ab255e2acc0208053000e006e0a68288802b30ac034800300d624b405e802900f207fc01d8015010a020c6cc83bb063202fc004801b08361c541aa89cd0d7e1b1c2c180ab000e078c0d4841905d60b4416f401b80d624b403480bd005201e46cc81ff0076005404282d901060c6405f82b1080a002400d80570d861af41548af280af101405580eb04ad006e1dd82d905ea02fc00182b10012022436386bd0036088c13580a880370b6405e80bf05620024001809100ae006c20882e88123000c4188157259603a42fd84f901c902262c180ab03c606a411d8329020e0ba203cc06b125a01a405e8029063205742a2803d1856490405f80ab02ba150c2a0800300d6002416c807908360d5400380891b22047c09f805681130574004800303c628741cd8057023d01e60ae85410702490400180bf00122bcc0f18079073630b48b98d3680f3000c02b801b0fc501ce0c6800700e609b2033c5bb06660cbc02b80671a2101de00c809880eb16ec02b806703c64132039c47503c500167fe90a1207241ac84f8e8108ea0012030c5510a9216da024c1470091015e5cb8a76809305140bd887c807b002418c8306806f000c106401d80120c6406d8850803320e410940118a82031a004c0090022014408a40118012028c00882f10032000c00e804d00d6030421a80af0aa215241178036803b002402480118012028c00c80bd0022014413a8183063624b418280f500264a74810877a8027000c03480590842004c920928d0481004e37e81ff004a0664201802f19aa0f2c6644011817a0024051801900060044021806500260034182818f02820cbc01281f124d20bca009c04303220a2a008c0090022328c28886088023002405180190006004c00885bb0d2a06da009d27d00110046004840502b6006400180a303060bd42288cd90a22126c1bd865100250026001800900220ccc05881f500ca00742dd8060803b02c419982cb046206d2008c009008600640018011001a019403085bb003a013c16b82dd051a030434a928d00ae125a00ec00900d6000c03085bb1c72004412392af001a0a3c00e80a105ba02ec19e81f50262101c665401d803a004400180610b76091c01e4061801201ac00c802c8023002400c800300c20284035801100e60b5a008c061001202ec00880190e6e01ac0018323066203bc039c5510a9216dc016406180221cdc03080110012010c00c8003009e07e4012806500d603040da80af016615442a481a1006f00dc2db8ad680df0e04122854b0aa208a2030c011007b002400c80c1024602bc05b803380d6005419e803302f20a3c1ce403780d60e0412285510679004605f801d18560042016c0a7005e007a008c00900ca006402181f9004a07dc50e804f00060b3c008868f0d2a042c24d80150d7e0b1c2a88549061617ca008c009059e01943288010803b00240218019017e02f40ad802504550026004801d001a00b400e800d001200f401b833306e606d401d8200806f002400e834b007a002400e806101660304037800d2482121c10192930df200da037c143038a1b42030c00900320184946826502ba073c2a083810441018601e801d0409011e2dd814e807f4aa4023403d803a00241a5801d001a00fc00480b101820dcc19981b5007a0064030848d107d018600e800d007e00241b983bb066606d401d815b01be006400180610b7600e40a88a4c80c30ccc95b869f004609c201fc15b001200741a58009003201bc01f80b30182) (ReplayFast.packedGroup 5 0x4a1434a86751c720924203928d0156006c0ec400b801e000c2dd8bcd0016000c0f88015000e003c004929b0362017c0094015806a003c99280030b76134403080092536002c06080af002a10bc0194015806a03040958014806b003c00185bb000e0184011800b00124a6c94281f1006e017c01f8c7f006900de94d8013849200d2005c009001e4a6c00780030b762f34007928d00264c9400185bb09a2001c03080090236002c05781b50182017c03280f70102092401b802b040900de01a81e302d605640fd4013801e000c94685bb0d2a1a5c3479285017a02fc99284d1000e38e403082090046002408d809b001600dc03284410632021c01f803d0a26004c5f980d6806f000c03681ff00be01da018c05d143a01b40d981af17f500be08e81aa804f0da40164015800e01b2007c00906d2003a009c12500de08742a181c2801f00b4003c003000e0cbc19a8333025a2f54007801300d649a40f8802303ce00540608cbd025e4f3c502829319750056035800700060cd4007832f03e22f741988013041206e4650802700124a6c04e9269188a15d405f8c130646012c6604013801e001c19a832f0012000c03581f119a6004c645803903ce48241794013866a0cbc0f88cd317aa02fc609815b03ce31140c08a0d13720254501400f800e000437586f90012000c00785bb00261a542bb8dbf24824dec09782b50a661b1c6cc401380124a6c04e80030b7601ac37586f9066a0cbc34e80bf251a07fc9df8072801f001c0008333066a0cbc004800300d6003c6458075002600441b4809c802311ac0084013991600043759241030e08d429986c7040900461ca8da2801f00241b4800f017e01ac003812d0de6049c199832f040a07fc9df93c5059e1b1c9b984e50025003e003832f24820902003c009000600540358069000e4a6c2dd802300c210bc0da803f18fe11840088037005e15dc1099269036200ac01881350532003c4eb402f800e01a400185bb0046018401f8c7f002249a400a802e806f0a3c01b85930076018a017c0ad0006008c030803f18fe10bc004929b03620e6c9578d37005d00fe059803d1a6100460088007007e000c0158d98807f000c00385bb03ca0044034801500c206d4005842f0046002494d80ad05fe4c94268802f88c206c4055807f04a600765848b5d146a03b45a64011a51a001e03480150012001c059803e800f0044017806b00120df41f98369000d004603480150012007400880b31baa48345ad805326f605a406086e50cd2023c92a830d007a015c0ca8850802300241b48069002a002400880b1007f06c4060401180d200240d8801500d2)) (q (ReplayFast.packedGroup 4 0xc0098061060a16ec00480bf017a0b2c086810f0052050461c82fb0032092409481e50015005e00980070012000c03080230b764a6c0348305179a01640d5920d06e602f40868461255e4a3400b828f000616ec01580ad0156094c69b801c802f0c8400340158b664e62009c009002601ac0134013800e002400b80150176027c009811306f203ec2a8854918720dfc1b3801e802b005c00a8a1a802f001c0048069002e06ac13180fb0225005e003818300d2005400480030036056c010830506f60dcc90686c7002d00860a48bcf0091006e00d8006802b00241b480150059006e1908182802b02f405f8007001201ac0348059030604f408180d1060a0d142a48367000e0024001832124fa4c5411782990241003e04f800e8027042407880fc801f041407c8bdb01e1002e0b3808c800f0024001800700161bac5ea80010a6e003c94d85bb002630fc2bb92411b7e079415a816302fe0082009c00f0016002494d8007017e4a340e3400b8016017400382070116004c05f802f0369004e003800b001e0174103808b000616ec009839b002a00c40da4015801e000c2dd839b0016081c0458209002602f40a083bb016a2872009c00b040e022c02e800f000e002400181c124fe046c02780af010601ec042880325362fdc0da85bb242e) (q (ReplayFast.packedGroup 3 0x46458187262a08d2006c00b06620ccc0028b65065e002400180bf000230fc2dd81cf00ce4ecc66e8d150022032c04e827317623132002c00b17aa0584093832f000e0024006810d008601449d0828f198201ac1b48ccb013a0094264926902be0e4c002400d801600240068043254a0b9a006c00b025a0cbc00d8431080a03040ad81e717aa05841478007024e043c27482b106661be400482cf262a1b1c5f1829725362cca005c0070012002c007800d000e002c02680130006018421a400d800e002c00b800d031d005e005800701fe0194220400b8026000c00b8061001601b4003812b00b60bb4060400b800e) (ReplayFast.packedGroup 1 0x30012001c0058005001a490405f8001001e15dc00a8dbf03ca4c5409782b4801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32145 : (runProg 6 (evenMask 217) (s32145,get4 s32145 0) p32145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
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
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h38 h68 h72 h76 h88 h90 h102 h108 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32145 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7411,(R u1 Z4 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5193 u84 84),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2028,Z6092,Z2028,Z2028⟩,⟨Z2880,(R Z6977 u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z441 65),(R Z4192 u84 84),(R Z7546 u88 88),(R u65 Z441 65)⟩,⟨Z1304,(R Z5301 u84 84),Z1304,Z1304⟩,⟨Z2169,Z6248,Z2169,Z2169⟩,⟨Z3093,(R Z7092 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z706,Z4354,Z7653,Z706⟩,⟨Z1508,(R Z5418 u90 90),Z1508,Z1508⟩,⟨(R u126 Z2377 126),Z6454,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3263 127),(R Z7186 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z974,Z4624,(R (R Z7761 u108 108) u118 118),Z974⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5578 u90 90),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u113 Z2577 113),(R Z6648 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3560,Z7264,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R Z7469 u108 108),(R u1 Z102 1)⟩,⟨(R Z1179 u88 88),(R Z5214 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6130,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2927 49),Z6997,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4232 u84 84),(R Z7565 u88 88),(R u76 Z489 76)⟩,⟨Z1375,(R Z5327 u90 90),Z1375,Z1375⟩,⟨Z2193,(R Z6294 u88 88),Z2193,Z2193⟩,⟨(R Z3122 u108 108),Z7114,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4402 u90 90),(R Z7683 u118 118),(R u15 Z741 15)⟩,⟨(R u126 Z1546 126),Z5452,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6512,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7205 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1046,Z4678,(R (R Z7789 u108 108) u118 118),Z1046⟩,⟨(R u38 Z1873 38),Z5736,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2647,(R Z6704 u118 118),Z2647,Z2647⟩,⟨Z3596,(R Z7290 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z244,Z3875,(R Z7502 u88 88),Z244⟩,⟨Z1235,(R Z5236 u84 84),Z1235,Z1235⟩,⟨Z2121,Z6172,Z2121,Z2121⟩,⟨(R Z2986 u62 62),(R Z7017 u108 108),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4270,Z7588,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1407,Z5349,Z1407,Z1407⟩,⟨(R u36 Z2253 36),(R Z6358 u88 88),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u126 Z3215 126),(R Z7143 u118 118),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4454,Z7715,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1628,Z5499,Z1628,Z1628⟩,⟨(R u113 Z2525 113),Z6556,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z7224,Z3452,Z3452⟩⟩,⟨⟨Z1076,(R Z5061 u84 84),Z7820,Z1076⟩,⟨(R u38 Z1929 38),Z5855,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2706 49),Z6908,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3670,Z7324,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4140,(R Z7522 u88 88),(R u79 Z340 79)⟩,⟨Z1287,(R Z5263 u84 84),Z1287,Z1287⟩,⟨Z2145,Z6206,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z7042,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z677,(R Z4314 u90 90),Z7627,Z677⟩,⟨Z1479,Z5394,Z1479,Z1479⟩,⟨Z2343,Z6406,Z2343,Z2343⟩,⟨(R u63 Z3247 63),(R (R Z7165 u108 108) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z917,Z4506,Z7742,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5538 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6604,Z2541,Z2541⟩,⟨Z3500,Z7245,Z3500,Z3500⟩⟩,⟨⟨Z1092,Z5089,Z1092,Z1092⟩,⟨(R u38 Z1945 38),Z6050,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2834 127),(R Z6948 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3713,Z7370,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,Z7426,(R u1 Z18 1)⟩,⟨Z1130,(R Z5197 u84 84),Z1130,Z1130⟩,⟨(R u38 Z2032 38),Z6100,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2885,Z6981,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4200 u84 84) u90 90),(R (R Z7550 u88 88) u118 118),(R u65 Z450 65)⟩,⟨Z1308,(R Z5310 u84 84),Z1308,Z1308⟩,⟨Z2179,Z6264,Z2179,Z2179⟩,⟨Z3097,Z7096,Z3097,Z3097⟩⟩,⟨⟨Z716,Z4362,Z7661,Z716⟩,⟨Z1517,(R Z5424 u90 90),Z1517,Z1517⟩,⟨(R u126 Z2384 126),Z6464,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3271 63),Z7190,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z981,Z4636,(R Z7766 u118 118),Z981⟩,⟨(R u36 Z1821 36),(R Z5584 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2598 49),Z6672,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R Z7270 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3847,(R Z7480 u108 108),(R u1 Z201 1)⟩,⟨Z1184,(R Z5219 u84 84),Z1184,Z1184⟩,⟨Z2089,Z6138,Z2089,Z2089⟩,⟨(R u113 Z2946 113),Z7001,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4242 u84 84),Z7569,(R u15 Z529 15)⟩,⟨Z1389,(R Z5333 u90 90),Z1389,Z1389⟩,⟨Z2230,Z6310,Z2230,Z2230⟩,⟨(R u63 Z3139 63),Z7121,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4412 u90 90),Z7689,(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5459,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2476,Z6530,Z2476,Z2476⟩,⟨Z3319,(R Z7211 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z1053,Z4688,(R Z7801 u118 118),Z1053⟩,⟨Z1891,Z5748,Z1891,Z1891⟩,⟨Z2665,(R Z6887 u88 88),Z2665,Z2665⟩,⟨Z3615,(R Z7302 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z3885,(R Z7506 u88 88),(R u38 Z267 38)⟩,⟨Z1248,(R Z5243 u84 84),Z1248,Z1248⟩,⟨Z2131,Z6182,Z2131,Z2131⟩,⟨(R u126 Z2992 126),Z7026,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4286,Z7596,(R u15 Z634 15)⟩,⟨(R u76 Z1426 76),Z5359,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,(R Z6370 u88 88),Z2295,Z2295⟩,⟨(R u126 (R Z3224 u118 118) 126),(R Z7150 u118 118),(R u126 (R Z3224 u118 118) 126),(R u126 (R Z3224 u118 118) 126)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4482,(R (R Z7725 u108 108) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1645,(R Z5509 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2529 113),(R Z6564 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7231,Z3458,Z3458⟩⟩,⟨⟨Z1080,(R Z5069 u84 84),(R Z7826 u108 108),Z1080⟩,⟨(R u38 Z1933 38),Z5915,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2739 113),(R Z6912 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3677,Z7333,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z4148,(R Z7527 u88 88),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1292,(R Z5285 u84 84),Z1292,Z1292⟩,⟨Z2149,(R Z6216 u108 108),Z2149,Z2149⟩,⟨(R u127 Z3056 127),(R Z7048 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z689,Z4322,(R Z7641 u118 118),Z689⟩,⟨Z1490,Z5399,Z1490,Z1490⟩,⟨Z2348,Z6414,Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R Z7170 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z934,Z4526,(R Z7746 u118 118),Z934⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),(R Z5562 u90 90),(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,⟨(R u49 Z2545 49),Z6616,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,Z7249,Z3519,Z3519⟩⟩,⟨⟨Z1096,(R Z5102 u90 90),Z1096,Z1096⟩,⟨Z1978,Z6062,Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R (R Z6954 u88 88) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3721,Z7382,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,Z7434,(R u65 Z31 65)⟩,⟨Z1154,(R Z5203 u84 84),Z1154,Z1154⟩,⟨Z2038,Z6110,Z2038,Z2038⟩,⟨(R (R Z2907 u88 88) u118 118),Z6986,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z465,(R Z4204 u84 84),(R Z7554 u88 88),Z465⟩,⟨Z1341,Z5316,Z1341,Z1341⟩,⟨(R Z2183 u108 108),(R Z6276 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3108,Z7101,Z3108,Z3108⟩⟩,⟨⟨(R Z720 u80 80),(R Z4376 u90 90),Z7669,(R Z720 u80 80)⟩,⟨Z1529,Z5431,Z1529,Z1529⟩,⟨(R u126 Z2393 126),Z6482,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7195,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z996 u4 4),Z4652,(R Z7771 u108 108),(R Z996 u4 4)⟩,⟨(R u36 Z1829 36),Z5606,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2623 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,Z7277,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3858,(R Z7490 u88 88),(R u65 Z225 65)⟩,⟨Z1191,(R (R Z5224 u84 84) u90 90),Z1191,Z1191⟩,⟨Z2105,(R Z6150 u108 108),Z2105,Z2105⟩,⟨(R u113 Z2955 113),Z7008,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4254,Z7575,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z5337 u90 90),Z1394,Z1394⟩,⟨(R Z2240 u108 108),(R Z6332 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7128,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4426,(R Z7695 u118 118),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5481,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6538,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3327,Z7215,Z3327,Z3327⟩⟩,⟨⟨Z1064,Z4712,Z7807,Z1064⟩,⟨(R Z1919 u102 102),Z5825,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2684,Z6895,Z2684,Z2684⟩,⟨Z3619,(R Z7309 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4122 u84 84),(R Z7511 u88 88),(R u72 Z287 72)⟩,⟨Z1273,(R Z5251 u84 84),Z1273,Z1273⟩,⟨Z2136,Z6190,Z2136,Z2136⟩,⟨(R u126 Z3003 126),(R Z7032 u118 118),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4294,Z7604,(R u79 Z648 79)⟩,⟨Z1447,Z5366,Z1447,Z1447⟩,⟨Z2318,(R (R Z6382 u88 88) u108 108),Z2318,Z2318⟩,⟨(R u126 (R Z3228 u118 118) 126),(R Z7156 u118 118),(R u126 (R Z3228 u118 118) 126),(R u126 (R Z3228 u118 118) 126)⟩⟩,⟨⟨Z885,Z4490,(R Z7730 u118 118),Z885⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5517 u90 90),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2533 113),Z6576,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R Z7236 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z1084,Z5075,(R (R Z7835 u108 108) u118 118),Z1084⟩,⟨(R u38 Z1937 38),Z6034,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2756 38),Z6929,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3684,(R Z7341 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4172,(R Z7532 u88 88),(R u1 Z408 1)⟩,⟨Z1296,(R Z5290 u84 84),Z1296,Z1296⟩,⟨Z2154,(R Z6228 u118 118),Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z7071,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,Z4338,Z7645,Z694⟩,⟨Z1497,Z5405,Z1497,Z1497⟩,⟨(R u38 Z2353 38),Z6426,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3255 127),Z7175,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z961,Z4534,Z7751,Z961⟩,⟨(R u36 Z1770 36),(R Z5567 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2549 49),(R Z6624 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,Z7254,Z3536,Z3536⟩⟩,⟨⟨Z1102,(R Z5113 u90 90),Z1102,Z1102⟩,⟨Z2002,Z6072,Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R Z6958 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3737,Z7396,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3826,Z7446,(R u1 Z41 1)⟩,⟨Z1171,(R (R Z5208 u84 84) u90 90),Z1171,Z1171⟩,⟨(R u36 Z2047 36),Z6122,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6993,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4224 u84 84),(R (R Z7560 u88 88) u108 108),(R Z483 u12 12)⟩,⟨Z1364,Z5322,Z1364,Z1364⟩,⟨Z2187,(R Z6286 u118 118),Z2187,Z2187⟩,⟨(R Z3118 u108 108),Z7107,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4392 u90 90),(R Z7678 u108 108),(R u15 Z727 15)⟩,⟨(R u126 Z1536 126),Z5439,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6494,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),Z7201,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1032,Z4660,Z7779,Z1032⟩,⟨(R u36 (R Z1840 u4 4) 36),Z5729,(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u113 Z2634 113),Z6692,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R (R Z7285 u108 108) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,(R Z7498 u88 88),(R u65 Z233 65)⟩,⟨Z1200,(R (R Z5231 u84 84) u90 90),Z1200,Z1200⟩,⟨Z2110,(R Z6164 u118 118),Z2110,Z2110⟩,⟨Z2965,Z7012,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z557 79),Z4262,(R Z7583 u108 108),(R u79 Z557 79)⟩,⟨Z1399,Z5344,Z1399,Z1399⟩,⟨Z2245,Z6348,Z2245,Z2245⟩,⟨(R u127 Z3166 127),Z7133,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4444,Z7706,(R u15 Z762 15)⟩,⟨Z1617,Z5490,Z1617,Z1617⟩,⟨(R u49 Z2509 49),Z6548,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,Z7220,Z3418,Z3418⟩⟩,⟨⟨Z1071,(R Z5057 u84 84),(R Z7811 u108 108),Z1071⟩,⟨(R u38 Z1925 38),Z5839,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6903 u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3656,(R Z7317 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4130,(R (R Z7517 u88 88) u108 108),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z5256 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2140,Z6198,Z2140,Z2140⟩,⟨Z3018,Z7038,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),Z4302,(R Z7623 u108 108),(R u79 Z659 79)⟩,⟨Z1468,Z5370,Z1468,Z1468⟩,⟨Z2328,(R Z6398 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3234 63),(R Z7161 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z889,Z4498,Z7738,Z889⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5528 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6592,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,Z7240,Z3493,Z3493⟩⟩,⟨⟨Z1088,Z5084,(R Z7843 u108 108),Z1088⟩,⟨(R u38 Z1941 38),Z6042,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2806,Z6936,Z2806,Z2806⟩,⟨Z3703,(R Z7357 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4184,(R (R Z7541 u88 88) u108 108),(R u1 Z426 1)⟩,⟨Z1300,(R Z5296 u84 84),Z1300,Z1300⟩,⟨Z2158,(R Z6238 u88 88),Z2158,Z2158⟩,⟨Z3086,(R Z7085 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z702,Z4346,Z7649,Z702⟩,⟨Z1502,Z5410,Z1502,Z1502⟩,⟨Z2361,(R Z6442 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3259 127),Z7180,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4542,(R Z7757 u118 118),(R (R Z967 u67 67) u84 84)⟩,⟨(R u36 Z1774 36),(R Z5573 u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2570 113),Z6638,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3545,Z7258,Z3545,Z3545⟩⟩,⟨⟨Z1119,Z5169,Z1119,Z1119⟩,⟨Z2009,(R Z6084 u108 108),Z2009,Z2009⟩,⟨Z2871,Z6973,Z2871,Z2871⟩,⟨Z3758,(R (R Z7406 u88 88) u108 108),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7412,(R u1 Z5 1)⟩,⟨(R Z1127 u118 118),(R (R Z5194 u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2029,(R Z6094 u118 118),Z2029,Z2029⟩,⟨Z2882,Z6978,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z446 65),(R Z4194 u84 84),(R (R Z7547 u88 88) u108 108),(R u65 Z446 65)⟩,⟨Z1305,(R Z5304 u84 84),Z1305,Z1305⟩,⟨Z2170,Z6254,Z2170,Z2170⟩,⟨Z3094,(R (R Z7093 u88 88) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z707,Z4356,(R Z7655 u108 108),Z707⟩,⟨Z1511,(R Z5419 u90 90),Z1511,Z1511⟩,⟨Z2378,Z6456,Z2378,Z2378⟩,⟨Z3264,Z7187,Z3264,Z3264⟩⟩,⟨⟨Z975,Z4628,(R Z7762 u108 108),Z975⟩,⟨(R Z1817 u67 67),(R Z5579 u90 90),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2593 u118 118),Z6652,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3561,Z7266,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,Z7471,(R u1 Z104 1)⟩,⟨(R Z1180 u88 88),(R Z5215 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z6998,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4236 u84 84),(R (R Z7566 u88 88) u118 118),(R u76 Z498 76)⟩,⟨Z1376,(R Z5328 u90 90),Z1376,Z1376⟩,⟨Z2198,Z6298,Z2198,Z2198⟩,⟨(R Z3123 u108 108),Z7115,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4404 u90 90),(R Z7685 u118 118),(R u79 Z747 79)⟩,⟨(R Z1547 u90 90),Z5456,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6514 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7207 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z1048,Z4680,(R Z7794 u118 118),Z1048⟩,⟨(R u38 Z1875 38),Z5740,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u36 Z2655 36),Z6706,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3602,Z7291,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z247,Z3880,(R Z7503 u88 88),Z247⟩,⟨Z1236,(R Z5239 u84 84),Z1236,Z1236⟩,⟨Z2122,Z6174,Z2122,Z2122⟩,⟨Z2989,Z7018,Z2989,Z2989⟩⟩,⟨⟨Z618,Z4271,Z7590,Z618⟩,⟨Z1409,Z5350,Z1409,Z1409⟩,⟨Z2254,(R Z6362 u88 88),Z2254,Z2254⟩,⟨(R u126 Z3216 126),Z7144,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4456,(R Z7716 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1629,Z5503,Z1629,Z1629⟩,⟨(R u113 Z2526 113),Z6558,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,(R Z7225 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z1077,(R Z5062 u84 84),(R Z7823 u108 108),Z1077⟩,⟨(R u38 Z1930 38),Z5857,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2707 49),Z6909,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3671,Z7325,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4142,(R Z7523 u88 88),(R u79 Z346 79)⟩,⟨Z1289,(R Z5264 u84 84),Z1289,Z1289⟩,⟨Z2146,Z6210,Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z7043,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z683,(R Z4316 u90 90),Z7631,Z683⟩,⟨Z1480,Z5395,Z1480,Z1480⟩,⟨Z2344,Z6408,Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R Z7166 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z922,Z4508,(R Z7743 u108 108),Z922⟩,⟨Z1712,(R Z5539 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2542 49),(R Z6610 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3501,(R Z7246 u118 118),Z3501,Z3501⟩⟩,⟨⟨Z1093,Z5090,Z1093,Z1093⟩,⟨(R u38 Z1946 38),Z6054,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2837 127),(R Z6949 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3716,Z7374,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,Z7427,(R u65 Z28 65)⟩,⟨Z1141,(R Z5200 u84 84),Z1141,Z1141⟩,⟨(R u38 Z2033 38),Z6102,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2891,Z6982,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z452 65),(R Z4201 u84 84),(R Z7551 u88 88),(R u65 Z452 65)⟩,⟨Z1310,(R Z5313 u90 90),Z1310,Z1310⟩,⟨Z2180,Z6270,Z2180,Z2180⟩,⟨Z3099,Z7097,Z3099,Z3099⟩⟩,⟨⟨Z717,Z4364,(R Z7662 u108 108),Z717⟩,⟨(R Z1522 u62 62),(R Z5427 u90 90),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u126 Z2386 126),Z6472,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u63 Z3272 63),Z7191,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z983,Z4640,Z7767,Z983⟩,⟨(R u36 Z1823 36),Z5591,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2610 49),(R Z6674 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3569,(R Z7273 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3848,(R (R Z7481 u108 108) u118 118),(R u1 Z211 1)⟩,⟨Z1186,(R Z5220 u84 84),Z1186,Z1186⟩,⟨Z2090,Z6140,Z2090,Z2090⟩,⟨(R u113 Z2947 113),(R Z7004 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4244 u84 84),Z7570,(R u15 Z531 15)⟩,⟨Z1390,(R Z5334 u90 90),Z1390,Z1390⟩,⟨(R Z2236 u108 108),Z6312,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),Z7122,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4414 u90 90),Z7691,(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5460,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,Z6532,Z2477,Z2477⟩,⟨Z3320,(R Z7212 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z1058,Z4696,(R Z7803 u108 108),Z1058⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨(R u36 Z2666 36),Z6891,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3616,(R Z7305 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3886,(R (R Z7507 u88 88) u108 108),(R Z268 u8 8)⟩,⟨Z1256,(R Z5244 u84 84),Z1256,Z1256⟩,⟨Z2133,Z6184,Z2133,Z2133⟩,⟨Z2994,(R Z7027 u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z645 79),Z4288,Z7597,(R u79 Z645 79)⟩,⟨(R u76 Z1430 76),Z5360,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2300,(R Z6374 u88 88),Z2300,Z2300⟩,⟨(R u126 (R Z3225 u118 118) 126),Z7151,(R u126 (R Z3225 u118 118) 126),(R u126 (R Z3225 u118 118) 126)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4484,(R Z7726 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5510 u90 90),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2530 113),Z6566,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7233 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z1081,(R Z5070 u84 84),(R Z7828 u118 118),Z1081⟩,⟨(R u38 Z1934 38),Z5951,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2744 113),Z6914,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3680,Z7336,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z4160,(R Z7528 u88 88),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1293,(R Z5286 u84 84),Z1293,Z1293⟩,⟨Z2150,Z6218,Z2150,Z2150⟩,⟨(R u127 Z3057 127),Z7050,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z690,Z4324,Z7642,Z690⟩,⟨Z1492,Z5400,Z1492,Z1492⟩,⟨Z2349,Z6416,Z2349,Z2349⟩,⟨(R u127 Z3252 127),Z7171,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z935,Z4528,Z7747,Z935⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),(R Z5563 u90 90),(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u49 Z2546 49),Z6618,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3525,Z7250,Z3525,Z3525⟩⟩,⟨⟨Z1097,(R Z5103 u90 90),Z1097,Z1097⟩,⟨Z1998,Z6064,Z1998,Z1998⟩,⟨(R u127 Z2847 127),(R Z6955 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3722,(R Z7389 u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,Z7436,(R u65 Z32 65)⟩,⟨Z1155,(R Z5204 u84 84),Z1155,Z1155⟩,⟨(R u38 (R u36 Z2041 36) 38),(R Z6114 u88 88),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6987 u108 108),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z476,(R Z4206 u84 84),(R Z7556 u88 88),Z476⟩,⟨Z1343,Z5319,Z1343,Z1343⟩,⟨(R Z2184 u108 108),Z6280,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3110,(R Z7102 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R Z721 u80 80),(R Z4378 u90 90),(R Z7671 u118 118),(R Z721 u80 80)⟩,⟨(R u126 Z1530 126),Z5432,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2396 u102 102),(R Z6488 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7197 u108 108),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z1023,Z4654,(R Z7774 u118 118),Z1023⟩,⟨(R u36 Z1830 36),Z5634,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2624 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,(R Z7278 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3859,(R Z7491 u88 88),(R u65 Z226 65)⟩,⟨Z1193,(R (R Z5227 u84 84) u90 90),Z1193,Z1193⟩,⟨Z2107,(R Z6152 u108 108),Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z7009,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4256,(R Z7576 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1395,(R Z5338 u90 90),Z1395,Z1395⟩,⟨Z2241,Z6338,Z2241,Z2241⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7129,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4428,Z7697,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5484,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6540,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3375,Z7216,Z3375,Z3375⟩⟩,⟨⟨Z1065,Z4714,(R Z7808 u108 108),Z1065⟩,⟨(R Z1920 u102 102),Z5832,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2694 u100 100),(R Z6899 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3620,(R Z7313 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R Z4124 u84 84),(R Z7512 u88 88),(R (R Z298 u66 66) u102 102)⟩,⟨Z1274,(R Z5252 u84 84),Z1274,Z1274⟩,⟨Z2137,Z6192,Z2137,Z2137⟩,⟨Z3005,(R Z7034 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z656 79),Z4296,(R Z7613 u108 108),(R u79 Z656 79)⟩,⟨Z1452,Z5367,Z1452,Z1452⟩,⟨Z2319,(R Z6390 u88 88),Z2319,Z2319⟩,⟨(R u126 (R Z3229 u118 118) 126),Z7157,(R u126 (R Z3229 u118 118) 126),(R u126 (R Z3229 u118 118) 126)⟩⟩,⟨⟨Z886,Z4492,Z7733,Z886⟩,⟨Z1659,(R Z5519 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6580,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,Z7237,Z3488,Z3488⟩⟩,⟨⟨Z1085,Z5076,(R Z7836 u108 108),Z1085⟩,⟨(R u38 Z1938 38),Z6036,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2765 38),(R Z6930 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3686,Z7345,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4176,(R (R Z7534 u88 88) u108 108),(R u1 Z411 1)⟩,⟨Z1297,(R Z5292 u84 84),Z1297,Z1297⟩,⟨Z2155,Z6230,Z2155,Z2155⟩,⟨Z3068,(R Z7082 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z695,Z4340,Z7646,Z695⟩,⟨Z1499,Z5406,Z1499,Z1499⟩,⟨Z2355,(R Z6430 u108 108),Z2355,Z2355⟩,⟨(R u127 Z3256 127),Z7176,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4536,(R Z7752 u118 118),(R (R Z964 u67 67) u84 84)⟩,⟨(R u36 Z1771 36),(R Z5568 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2550 49),Z6628,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,(R Z7255 u118 118),Z3538,Z3538⟩⟩,⟨⟨Z1107,Z5127,Z1107,Z1107⟩,⟨Z2004,Z6078,Z2004,Z2004⟩,⟨Z2855,Z6959,Z2855,Z2855⟩,⟨Z3738,(R Z7400 u88 88),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3827,(R Z7448 u108 108),(R u1 Z43 1)⟩,⟨Z1174,(R Z5209 u84 84),Z1174,Z1174⟩,⟨(R u72 Z2065 72),Z6124,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2912,Z6994,Z2912,Z2912⟩⟩,⟨⟨Z484,(R Z4226 u84 84),(R Z7561 u88 88),Z484⟩,⟨Z1366,Z5323,Z1366,Z1366⟩,⟨(R Z2188 u108 108),(R Z6288 u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3119,Z7108,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z728 15),(R Z4394 u90 90),(R Z7679 u108 108),(R u15 Z728 15)⟩,⟨Z1540,Z5441,Z1540,Z1540⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6496,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7202 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1037,Z4664,(R Z7780 u118 118),Z1037⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5732,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u113 Z2635 113),(R Z6696 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z7286 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3864,(R (R Z7499 u88 88) u118 118),(R u65 Z237 65)⟩,⟨(R Z1205 u8 8),(R (R Z5232 u84 84) u90 90),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2112,Z6166,Z2112,Z2112⟩,⟨Z2969,Z7013,Z2969,Z2969⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4266,Z7584,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1401,Z5345,Z1401,Z1401⟩,⟨(R u36 Z2247 36),(R Z6350 u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u126 Z3209 126),(R Z7135 u118 118),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u15 Z768 15),Z4446,(R Z7707 u108 108),(R u15 Z768 15)⟩,⟨Z1623,Z5491,Z1623,Z1623⟩,⟨(R u49 Z2511 49),(R Z6550 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,Z7221,Z3420,Z3420⟩⟩,⟨⟨Z1072,(R Z5058 u84 84),(R Z7813 u118 118),Z1072⟩,⟨(R u38 Z1926 38),Z5841,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6905,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3658,(R (R Z7318 u88 88) u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z4132,(R Z7518 u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨(R Z1283 u90 90),(R Z5260 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2141,Z6200,Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R Z7039 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4304,(R Z7624 u108 108),(R u79 Z660 79)⟩,⟨Z1470,Z5371,Z1470,Z1470⟩,⟨Z2330,(R Z6400 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3238 63),Z7162,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z4500,(R Z7739 u118 118),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5530 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6594 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7241,Z3495,Z3495⟩⟩,⟨⟨Z1089,Z5085,(R (R Z7846 u108 108) u118 118),Z1089⟩,⟨(R u38 Z1942 38),Z6044,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2814 63),Z6939,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,Z7359,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4189 u84 84),(R Z7542 u88 88),(R u65 Z434 65)⟩,⟨Z1301,(R Z5298 u84 84),Z1301,Z1301⟩,⟨Z2162,Z6242,Z2162,Z2162⟩,⟨Z3087,(R Z7088 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z703,Z4348,(R Z7650 u118 118),Z703⟩,⟨Z1503,Z5412,Z1503,Z1503⟩,⟨(R u38 Z2363 38),Z6446,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3260 127),Z7181,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z969 u67 67),Z4544,Z7758,(R Z969 u67 67)⟩,⟨(R Z1812 u100 100),(R Z5574 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2571 113),Z6640,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3546,(R Z7260 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R Z1123 u88 88),Z5181,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2024,Z6086,Z2024,Z2024⟩,⟨Z2872,Z6974,Z2872,Z2872⟩,⟨Z3759,(R Z7407 u88 88),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R Z7421 u118 118),(R u1 Z6 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5195 u84 84),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2030,(R Z6096 u118 118),Z2030,Z2030⟩,⟨Z2883,Z6979,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),(R Z4196 u84 84),(R Z7548 u88 88),(R u65 Z447 65)⟩,⟨Z1306,(R Z5307 u84 84),Z1306,Z1306⟩,⟨Z2171,Z6256,Z2171,Z2171⟩,⟨Z3095,(R Z7094 u88 88),Z3095,Z3095⟩⟩,⟨⟨Z714,Z4358,Z7657,Z714⟩,⟨Z1512,(R Z5420 u90 90),Z1512,Z1512⟩,⟨(R u126 Z2380 126),Z6458,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u63 Z3269 63),(R Z7188 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z977,Z4632,(R Z7764 u118 118),Z977⟩,⟨(R u36 Z1819 36),(R Z5581 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2594,(R Z6654 u108 108),Z2594,Z2594⟩,⟨Z3563,(R Z7267 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z194,Z3832,(R Z7472 u118 118),Z194⟩,⟨Z1181,(R Z5216 u84 84),Z1181,Z1181⟩,⟨Z2084,Z6134,Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z6999 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4238 u84 84),Z7567,(R (R Z510 u66 66) u90 90)⟩,⟨Z1381,(R Z5329 u90 90),Z1381,Z1381⟩,⟨Z2212,Z6300,Z2212,Z2212⟩,⟨Z3124,Z7117,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z748 79),(R Z4406 u90 90),(R Z7687 u118 118),(R u79 Z748 79)⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨Z2454,(R Z6516 u108 108),Z2454,Z2454⟩,⟨Z3317,(R Z7208 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z1051,Z4684,(R Z7798 u108 108),Z1051⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨(R u36 Z2661 36),(R Z6710 u118 118),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3613,(R Z7292 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),Z3881,(R Z7504 u88 88),(R u38 Z256 38)⟩,⟨Z1241,(R Z5240 u84 84),Z1241,Z1241⟩,⟨Z2125,(R Z6178 u88 88),Z2125,Z2125⟩,⟨(R Z2990 u62 62),(R Z7020 u118 118),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u15 Z621 15),Z4272,Z7591,(R u15 Z621 15)⟩,⟨Z1412,Z5352,Z1412,Z1412⟩,⟨(R u36 Z2256 36),(R Z6364 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3219 126),Z7146,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4470,Z7717,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1630,Z5504,Z1630,Z1630⟩,⟨(R u113 Z2527 113),Z6560,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,Z7226,Z3455,Z3455⟩⟩,⟨⟨Z1078,(R Z5066 u84 84),(R Z7824 u108 108),Z1078⟩,⟨(R u38 Z1931 38),Z5860,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2719 49),Z6910,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,Z7329,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z4144,(R Z7524 u88 88),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1290,(R Z5265 u84 84),Z1290,Z1290⟩,⟨Z2147,Z6212,Z2147,Z2147⟩,⟨(R u127 Z3050 127),Z7044,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z684,Z4318,(R Z7638 u108 108),Z684⟩,⟨Z1481,Z5397,Z1481,Z1481⟩,⟨Z2345,Z6410,Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z7167,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z925,Z4522,Z7744,Z925⟩,⟨(R u38 (R u36 Z1723 36) 38),(R Z5540 u90 90),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u49 Z2543 49),(R Z6612 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3514,Z7247,Z3514,Z3514⟩⟩,⟨⟨Z1094,Z5091,Z1094,Z1094⟩,⟨(R u38 Z1950 38),Z6056,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 Z2840 127),(R Z6951 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3718,(R Z7378 u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7429 u108 108),(R u65 Z29 65)⟩,⟨Z1142,(R Z5201 u84 84),Z1142,Z1142⟩,⟨(R u36 Z2035 36),Z6104,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2902,Z6983,Z2902,Z2902⟩⟩,⟨⟨Z455,(R Z4202 u84 84),(R (R Z7552 u88 88) u108 108),Z455⟩,⟨Z1311,Z5314,Z1311,Z1311⟩,⟨Z2181,Z6272,Z2181,Z2181⟩,⟨Z3101,Z7098,Z3101,Z3101⟩⟩,⟨⟨(R Z718 u80 80),(R Z4372 u90 90),(R Z7665 u118 118),(R Z718 u80 80)⟩,⟨(R Z1525 u62 62),(R Z5428 u90 90),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨Z2387,(R Z6474 u108 108),Z2387,Z2387⟩,⟨(R u63 Z3273 63),Z7192,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z985,Z4644,(R Z7768 u118 118),Z985⟩,⟨(R u36 Z1824 36),Z5601,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2621 113),(R Z6678 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,Z7275,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3849,(R Z7484 u118 118),(R u1 Z213 1)⟩,⟨Z1187,(R (R Z5222 u84 84) u90 90),Z1187,Z1187⟩,⟨Z2093,Z6142,Z2093,Z2093⟩,⟨(R u113 Z2952 113),Z7006,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4246 u84 84),Z7572,(R Z536 u12 12)⟩,⟨Z1392,(R Z5335 u90 90),Z1392,Z1392⟩,⟨(R Z2237 u108 108),Z6316,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7123 u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4416 u90 90),(R Z7692 u108 108),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5461,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,Z6534,Z2478,Z2478⟩,⟨Z3324,(R (R Z7213 u88 88) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z1059,Z4700,Z7804,Z1059⟩,⟨Z1912,Z5817,Z1912,Z1912⟩,⟨(R u36 Z2667 36),Z6892,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3617,(R Z7307 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3915,(R Z7509 u88 88),(R u72 Z275 72)⟩,⟨Z1259,(R Z5245 u84 84),Z1259,Z1259⟩,⟨Z2134,Z6186,Z2134,Z2134⟩,⟨(R u126 Z2997 126),(R Z7028 u108 108),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4290,Z7598,(R u79 Z646 79)⟩,⟨(R u76 Z1439 76),Z5361,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2316,(R Z6376 u88 88),Z2316,Z2316⟩,⟨(R u126 Z3226 126),(R Z7153 u108 108),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z864,Z4486,(R Z7728 u118 118),Z864⟩,⟨(R Z1655 u80 80),(R Z5514 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2531 113),Z6568,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,Z7234,Z3463,Z3463⟩⟩,⟨⟨Z1082,Z5073,(R Z7833 u108 108),Z1082⟩,⟨(R u38 Z1935 38),Z6030,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2745 113),(R Z6915 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3682,(R Z7338 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4164,(R (R Z7529 u88 88) u118 118),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1294,(R Z5288 u84 84),Z1294,Z1294⟩,⟨Z2151,Z6222,Z2151,Z2151⟩,⟨(R u127 Z3061 127),Z7052,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z691,Z4326,Z7643,Z691⟩,⟨Z1495,Z5401,Z1495,Z1495⟩,⟨(R u38 Z2350 38),Z6418,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3253 127),Z7173,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z940,Z4530,(R Z7749 u108 108),Z940⟩,⟨(R (R Z1763 u66 66) u102 102),(R Z5564 u90 90),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u49 Z2547 49),Z6620,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,Z7251,Z3528,Z3528⟩⟩,⟨⟨Z1098,(R Z5104 u90 90),Z1098,Z1098⟩,⟨Z1999,Z6068,Z1999,Z1999⟩,⟨(R u127 Z2849 127),(R Z6956 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,Z7392,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3817,Z7438,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1167,(R Z5205 u84 84),Z1167,Z1167⟩,⟨(R u38 (R u36 Z2042 36) 38),Z6118,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6990 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z478,(R Z4210 u84 84),(R (R Z7558 u88 88) u108 108),Z478⟩,⟨Z1355,Z5320,Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6282,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3112,Z7104,Z3112,Z3112⟩⟩,⟨⟨(R Z723 u80 80),(R Z4380 u90 90),(R Z7673 u108 108),(R Z723 u80 80)⟩,⟨Z1534,Z5435,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6490,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7199,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z1025,Z4656,Z7775,Z1025⟩,⟨(R u36 Z1832 36),Z5636,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2632 113),(R Z6686 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,(R Z7283 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3860,(R Z7494 u88 88),(R u65 Z227 65)⟩,⟨Z1195,(R (R Z5228 u84 84) u90 90),Z1195,Z1195⟩,⟨Z2108,Z6154,Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z7010,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4258 u90 90),Z7577,(R u79 Z550 79)⟩,⟨Z1396,Z5340,Z1396,Z1396⟩,⟨Z2243,(R Z6342 u118 118),Z2243,Z2243⟩,⟨(R u127 Z3163 127),Z7131,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4440,Z7699,(R (R u79 Z757 79) u80 80)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5485,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2504 u80 80),Z6542,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3412,Z7217,Z3412,Z3412⟩⟩,⟨⟨Z1069,Z4716,(R Z7809 u108 108),Z1069⟩,⟨(R Z1922 u102 102),Z5833,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2695 u84 84),Z6901,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3652,(R (R Z7315 u88 88) u108 108),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z300,Z4126,(R Z7514 u88 88),Z300⟩,⟨Z1277,(R Z5254 u84 84),Z1277,Z1277⟩,⟨Z2138,Z6194,Z2138,Z2138⟩,⟨(R u126 Z3008 126),(R Z7036 u118 118),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4298,Z7617,(R u79 Z657 79)⟩,⟨Z1456,Z5368,Z1456,Z1456⟩,⟨Z2326,(R (R Z6394 u88 88) u118 118),Z2326,Z2326⟩,⟨(R u63 Z3232 63),(R Z7158 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z887,Z4494,Z7734,Z887⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5521 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6584 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,Z7238,Z3489,Z3489⟩⟩,⟨⟨Z1086,Z5077,Z7839,Z1086⟩,⟨(R u38 Z1939 38),Z6038,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2769 38),(R Z6932 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3688,Z7350,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4178,(R Z7536 u88 88),(R u1 Z414 1)⟩,⟨Z1298,(R Z5294 u84 84),Z1298,Z1298⟩,⟨Z2156,Z6232,Z2156,Z2156⟩,⟨Z3071,(R Z7083 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z696,Z4342,(R Z7647 u108 108),Z696⟩,⟨Z1500,Z5408,Z1500,Z1500⟩,⟨(R u38 Z2357 38),(R Z6432 u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3257 127),Z7177,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z965 u84 84),Z4538,(R Z7754 u108 108),(R Z965 u84 84)⟩,⟨(R u36 Z1772 36),(R Z5569 u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2551 49),(R Z6634 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,Z7256,Z3542,Z3542⟩⟩,⟨⟨Z1108,Z5145,Z1108,Z1108⟩,⟨Z2006,Z6080,Z2006,Z2006⟩,⟨Z2859,Z6962,Z2859,Z2859⟩,⟨Z3739,(R Z7403 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3828,Z7454,(R u1 Z44 1)⟩,⟨(R Z1176 u88 88),(R Z5210 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u72 Z2066 72),Z6126,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u49 Z2920 49),Z6995,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4228 u84 84),(R (R Z7562 u88 88) u118 118),(R Z485 u12 12)⟩,⟨Z1369,Z5324,Z1369,Z1369⟩,⟨Z2189,Z6290,Z2189,Z2189⟩,⟨(R Z3120 u108 108),Z7112,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4396 u90 90),(R (R Z7680 u108 108) u118 118),(R u15 Z731 15)⟩,⟨(R u126 Z1541 126),Z5447,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6500,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7203 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1038,Z4668,(R Z7787 u108 108),Z1038⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5734,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u113 Z2636 113),Z6698,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,Z7287,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3866,(R Z7500 u88 88),(R u65 Z238 65)⟩,⟨(R Z1207 u8 8),(R (R Z5233 u84 84) u90 90),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2113,Z6168,Z2113,Z2113⟩,⟨Z2980,(R Z7014 u118 118),Z2980,Z2980⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4268,Z7585,(R u76 (R u68 Z599 68) 76)⟩,⟨Z1403,Z5347,Z1403,Z1403⟩,⟨Z2248,(R Z6354 u88 88),Z2248,Z2248⟩,⟨(R u126 Z3210 126),Z7136,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4448,Z7708,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1624,Z5492,Z1624,Z1624⟩,⟨(R u49 Z2515 49),(R Z6552 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3424,(R Z7222 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z1074,(R (R Z5059 u84 84) u90 90),(R Z7815 u118 118),Z1074⟩,⟨(R u38 Z1927 38),Z5848,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6906,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3661,(R Z7319 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4134 u90 90),(R Z7519 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1285 u90 90),(R Z5261 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,Z6202,Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z7040,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,Z4306,(R (R Z7625 u108 108) u118 118),Z669⟩,⟨Z1471,Z5390,Z1471,Z1471⟩,⟨Z2339,Z6402,Z2339,Z2339⟩,⟨(R u63 Z3240 63),(R Z7163 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4502,Z7740,(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5535 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),(R Z6596 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3496,(R Z7243 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z1090,Z5086,(R Z7847 u108 108),Z1090⟩,⟨(R u38 Z1943 38),(R Z6046 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2815 63),(R Z6944 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3706,(R Z7360 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z4190 u84 84),(R Z7543 u88 88),(R u65 Z437 65)⟩,⟨Z1302,(R Z5299 u84 84),Z1302,Z1302⟩,⟨Z2167,Z6244,Z2167,Z2167⟩,⟨Z3091,(R (R Z7090 u88 88) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z704,Z4350,Z7651,Z704⟩,⟨Z1505,Z5413,Z1505,Z1505⟩,⟨(R u38 Z2366 38),Z6448,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3261 127),(R Z7183 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z971,Z4548,(R Z7759 u108 108),Z971⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5575 u90 90),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u113 Z2575 113),Z6642,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3547,Z7262,Z3547,Z3547⟩⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z5184,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2025,Z6088,Z2025,Z2025⟩,⟨Z2875,Z6975,Z2875,Z2875⟩,⟨Z3760,(R Z7408 u88 88),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3765,Z7424,(R u1 Z12 1)⟩,⟨Z1129,(R Z5196 u84 84),Z1129,Z1129⟩,⟨(R u38 (R u36 Z2031 36) 38),Z6098,(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨Z2884,(R Z6980 u118 118),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4198 u84 84) u90 90),(R Z7549 u88 88),(R u65 Z449 65)⟩,⟨Z1307,(R Z5308 u84 84),Z1307,Z1307⟩,⟨Z2172,Z6260,Z2172,Z2172⟩,⟨Z3096,Z7095,Z3096,Z3096⟩⟩,⟨⟨Z715,Z4360,(R Z7658 u118 118),Z715⟩,⟨Z1514,(R Z5423 u90 90),Z1514,Z1514⟩,⟨Z2381,Z6460,Z2381,Z2381⟩,⟨(R u63 Z3270 63),Z7189,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z979,Z4634,Z7765,Z979⟩,⟨(R u36 Z1820 36),(R Z5582 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2597 49),Z6664,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3564,Z7269,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3842,Z7473,(R u1 Z200 1)⟩,⟨Z1183,(R Z5218 u84 84),Z1183,Z1183⟩,⟨Z2086,Z6136,Z2086,Z2086⟩,⟨(R u113 Z2940 113),Z7000,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,(R Z4240 u84 84),Z7568,Z512⟩,⟨Z1388,(R Z5332 u90 90),Z1388,Z1388⟩,⟨Z2214,Z6304,Z2214,Z2214⟩,⟨(R u63 Z3137 63),Z7118,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4408 u90 90),Z7688,(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5458,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2475,(R Z6526 u118 118),Z2475,Z2475⟩,⟨Z3318,(R (R Z7210 u88 88) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z1052,Z4686,Z7799,Z1052⟩,⟨Z1886,Z5747,Z1886,Z1886⟩,⟨(R u36 Z2664 36),(R Z6712 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3614,(R Z7293 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u38 Z265 38),Z3882,(R Z7505 u88 88),(R u38 Z265 38)⟩,⟨Z1247,(R Z5241 u84 84),Z1247,Z1247⟩,⟨Z2130,(R Z6180 u88 88),Z2130,Z2130⟩,⟨(R Z2991 u62 62),(R Z7025 u118 118),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u15 Z622 15),Z4282,(R Z7592 u108 108),(R u15 Z622 15)⟩,⟨(R Z1418 u12 12),Z5356,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u36 Z2259 36),(R Z6368 u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 Z3222 126),(R Z7147 u108 108),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4472,(R Z7724 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1631,Z5506,Z1631,Z1631⟩,⟨(R u113 Z2528 113),(R Z6562 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z7227,Z3456,Z3456⟩⟩,⟨⟨Z1079,(R Z5067 u84 84),(R (R Z7825 u108 108) u118 118),Z1079⟩,⟨(R u38 Z1932 38),Z5869,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2738 113),Z6911,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3675,Z7331,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),Z4146,(R (R Z7526 u88 88) u108 108),(R u72 Z383 72)⟩,⟨Z1291,(R Z5266 u84 84),Z1291,Z1291⟩,⟨Z2148,(R Z6214 u108 108),Z2148,Z2148⟩,⟨(R u127 Z3051 127),Z7046,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z688,Z4320,Z7640,Z688⟩,⟨Z1482,Z5398,Z1482,Z1482⟩,⟨Z2347,Z6412,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z7169,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z926,Z4524,Z7745,Z926⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5560 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2544 49),Z6614,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,Z7248,Z3517,Z3517⟩⟩,⟨⟨Z1095,Z5100,Z1095,Z1095⟩,⟨Z1977,Z6058,Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6952 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3719,Z7380,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,Z7433,(R u65 Z30 65)⟩,⟨Z1153,(R Z5202 u84 84),Z1153,Z1153⟩,⟨(R u36 Z2036 36),Z6106,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2906 u118 118),Z6984,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z459,(R Z4203 u84 84),(R Z7553 u88 88),Z459⟩,⟨Z1314,Z5315,Z1314,Z1314⟩,⟨Z2182,(R Z6274 u108 108),Z2182,Z2182⟩,⟨Z3106,Z7100,Z3106,Z3106⟩⟩,⟨⟨(R Z719 u80 80),(R Z4374 u90 90),(R Z7668 u108 108),(R Z719 u80 80)⟩,⟨Z1528,(R Z5429 u90 90),Z1528,Z1528⟩,⟨(R u126 Z2390 126),(R Z6476 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u63 Z3274 63),Z7193,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z988,Z4650,Z7769,Z988⟩,⟨(R u36 Z1826 36),Z5602,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2622 113),(R Z6680 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3574,(R Z7276 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R Z7486 u118 118),(R u65 Z221 65)⟩,⟨Z1189,(R (R Z5223 u84 84) u90 90),Z1189,Z1189⟩,⟨Z2095,Z6148,Z2095,Z2095⟩,⟨(R u113 Z2953 113),(R Z7007 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4248 u84 84),(R Z7573 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1393,(R Z5336 u90 90),Z1393,Z1393⟩,⟨(R Z2238 u108 108),(R Z6330 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7127,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4422,Z7693,(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5462,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2479,Z6536,Z2479,Z2479⟩,⟨Z3325,(R Z7214 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1063,Z4704,(R Z7806 u118 118),Z1063⟩,⟨(R Z1918 u102 102),Z5824,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2678,Z6893,Z2678,Z2678⟩,⟨Z3618,(R Z7308 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z3930,(R (R Z7510 u88 88) u118 118),(R u72 Z276 72)⟩,⟨Z1260,(R Z5250 u84 84),Z1260,Z1260⟩,⟨Z2135,Z6188,Z2135,Z2135⟩,⟨(R u126 Z3002 126),(R (R Z7029 u108 108) u118 118),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4292,(R Z7600 u108 108),(R u79 Z647 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5365,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2317,(R Z6380 u88 88),Z2317,Z2317⟩,⟨(R u126 (R Z3227 u118 118) 126),Z7155,(R u126 (R Z3227 u118 118) 126),(R u126 (R Z3227 u118 118) 126)⟩⟩,⟨⟨Z875,Z4488,Z7729,Z875⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5516 u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2532 113),Z6572,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7235,Z3465,Z3465⟩⟩,⟨⟨Z1083,(R Z5074 u90 90),(R Z7834 u108 108),Z1083⟩,⟨(R u38 Z1936 38),Z6032,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2750 u118 118),Z6916,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3683,Z7340,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z406,Z4168,(R Z7530 u88 88),Z406⟩,⟨Z1295,(R Z5289 u84 84),Z1295,Z1295⟩,⟨Z2152,(R Z6226 u118 118),Z2152,Z2152⟩,⟨(R u127 Z3062 127),(R Z7054 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z693,Z4328,Z7644,Z693⟩,⟨Z1496,Z5404,Z1496,Z1496⟩,⟨Z2352,Z6422,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z7174 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z941,Z4532,Z7750,Z941⟩,⟨Z1765,(R Z5566 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z6622 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3531,(R Z7252 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z1100,(R Z5111 u90 90),Z1100,Z1100⟩,⟨Z2001,Z6070,Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R (R Z6957 u88 88) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R Z7395 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7442 u118 118),(R u1 Z40 1)⟩,⟨Z1168,(R Z5206 u84 84),Z1168,Z1168⟩,⟨(R u38 Z2044 38),Z6120,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2910 u88 88),Z6992,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z479,(R Z4212 u84 84),(R (R (R Z7559 u88 88) u108 108) u118 118),Z479⟩,⟨Z1363,Z5321,Z1363,Z1363⟩,⟨(R Z2186 u108 108),Z6284,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3115,Z7106,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z726 15),(R Z4390 u90 90),Z7677,(R u15 Z726 15)⟩,⟨(R u126 Z1535 126),Z5436,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6492,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7200 u118 118),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z1031,Z4658,(R Z7777 u108 108),Z1031⟩,⟨(R u36 Z1835 36),Z5728,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2633 113),(R Z6688 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3585,(R Z7284 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3861,(R (R Z7496 u88 88) u108 108),(R u65 Z232 65)⟩,⟨Z1197,(R (R Z5229 u84 84) u90 90),Z1197,Z1197⟩,⟨Z2109,(R Z6162 u118 118),Z2109,Z2109⟩,⟨Z2961,(R Z7011 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z551 79),(R Z4260 u90 90),Z7581,(R u79 Z551 79)⟩,⟨Z1398,Z5341,Z1398,Z1398⟩,⟨(R u36 Z2244 36),Z6346,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3165 127),(R Z7132 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4442,(R Z7703 u118 118),(R u15 Z761 15)⟩,⟨Z1606,Z5486,Z1606,Z1606⟩,⟨(R (R Z2505 u80 80) u108 108),Z6546,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3417,Z7218,Z3417,Z3417⟩⟩,⟨⟨Z1070,Z4724,(R (R Z7810 u108 108) u118 118),Z1070⟩,⟨Z1923,Z5835,Z1923,Z1923⟩,⟨(R (R Z2696 u84 84) u100 100),Z6902,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3654,(R Z7316 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4128,(R Z7515 u88 88),(R u15 Z314 15)⟩,⟨Z1280,(R Z5255 u84 84),Z1280,Z1280⟩,⟨Z2139,Z6196,Z2139,Z2139⟩,⟨(R Z3015 u90 90),Z7037,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z658 79),Z4300,Z7622,(R u79 Z658 79)⟩,⟨Z1465,Z5369,Z1465,Z1465⟩,⟨Z2327,(R (R Z6396 u88 88) u118 118),Z2327,Z2327⟩,⟨(R u63 Z3233 63),Z7159,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z888,Z4496,(R Z7736 u108 108),Z888⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5525 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6588,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,Z7239,Z3491,Z3491⟩⟩,⟨⟨Z1087,Z5081,(R Z7840 u118 118),Z1087⟩,⟨(R u38 Z1940 38),Z6040,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2775 u62 62),Z6935,(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3697,Z7355,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4180,(R Z7539 u88 88),(R u1 Z415 1)⟩,⟨Z1299,(R Z5295 u84 84),Z1299,Z1299⟩,⟨Z2157,Z6234,Z2157,Z2157⟩,⟨Z3085,(R Z7084 u88 88),Z3085,Z3085⟩⟩,⟨⟨Z697,Z4344,Z7648,Z697⟩,⟨Z1501,Z5409,Z1501,Z1501⟩,⟨(R u38 Z2359 38),Z6434,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3258 127),Z7178,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4540,Z7755,(R (R Z966 u67 67) u84 84)⟩,⟨(R u36 Z1773 36),(R Z5570 u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2569 113),(R Z6636 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3543,Z7257,Z3543,Z3543⟩⟩,⟨⟨Z1110,Z5168,Z1110,Z1110⟩,⟨Z2007,(R Z6082 u108 108),Z2007,Z2007⟩,⟨Z2866,Z6972,Z2866,Z2866⟩,⟨Z3756,(R Z7404 u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3829,(R Z7456 u108 108),(R u1 Z45 1)⟩,⟨(R Z1177 u88 88),(R Z5211 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u72 Z2076 72),Z6128,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u49 Z2921 49),(R Z6996 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4230 u84 84),(R (R Z7564 u88 88) u118 118),(R u76 Z486 76)⟩,⟨Z1371,Z5325,Z1371,Z1371⟩,⟨Z2191,Z6292,Z2191,Z2191⟩,⟨(R Z3121 u108 108),(R Z7113 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4400 u90 90),(R Z7681 u108 108),(R u15 Z735 15)⟩,⟨(R u126 Z1542 126),Z5450,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6502,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7204 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z1045,Z4676,(R Z7788 u108 108),Z1045⟩,⟨Z1871,Z5735,Z1871,Z1871⟩,⟨Z2645,(R Z6702 u118 118),Z2645,Z2645⟩,⟨Z3595,Z7289,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3868,(R Z7501 u88 88),(R u65 Z239 65)⟩,⟨(R Z1208 u8 8),(R Z5235 u84 84),(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨Z2116,Z6170,Z2116,Z2116⟩,⟨Z2981,Z7015,Z2981,Z2981⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4269,Z7587,(R u76 (R u68 Z605 68) 76)⟩,⟨Z1405,Z5348,Z1405,Z1405⟩,⟨(R u36 Z2250 36),(R Z6356 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u126 Z3213 126),Z7137,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4452,(R Z7710 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1627,Z5495,Z1627,Z1627⟩,⟨(R u49 Z2524 49),Z6554,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z7223,Z3451,Z3451⟩⟩,⟨⟨Z1075,(R Z5060 u84 84),(R Z7817 u118 118),Z1075⟩,⟨(R u38 Z1928 38),Z5850,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2700,Z6907,Z2700,Z2700⟩,⟨Z3666,Z7321,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4136 u90 90),(R (R Z7520 u88 88) u118 118),(R u79 (R u72 Z335 72) 79)⟩,⟨(R Z1286 u90 90),(R Z5262 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,Z6204,Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z7041,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,Z4308,(R Z7626 u108 108),Z671⟩,⟨Z1478,Z5393,Z1478,Z1478⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨(R u63 Z3241 63),(R Z7164 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z4504,Z7741,(R (R Z915 u66 66) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5536 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6600,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z7244,Z3498,Z3498⟩⟩,⟨⟨Z1091,(R Z5088 u90 90),Z7850,Z1091⟩,⟨(R u38 Z1944 38),(R Z6048 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2826 63),(R Z6947 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3710,Z7367,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4191 u84 84),(R (R Z7544 u88 88) u118 118),(R u65 Z440 65)⟩,⟨Z1303,(R Z5300 u84 84),Z1303,Z1303⟩,⟨Z2168,Z6246,Z2168,Z2168⟩,⟨Z3092,(R Z7091 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z705,Z4352,Z7652,Z705⟩,⟨Z1506,Z5415,Z1506,Z1506⟩,⟨Z2375,Z6452,Z2375,Z2375⟩,⟨(R u127 Z3262 127),Z7185,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z972,Z4622,(R Z7760 u108 108),Z972⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5577 u90 90),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u113 Z2576 113),Z6644,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3553,(R Z7263 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1125 u88 88) u118 118),Z5187,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2027,Z6090,Z2027,Z2027⟩,⟨Z2878,Z6976,Z2878,Z2878⟩,⟨Z3761,(R (R Z7409 u88 88) u118 118),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32145 ok32145)
