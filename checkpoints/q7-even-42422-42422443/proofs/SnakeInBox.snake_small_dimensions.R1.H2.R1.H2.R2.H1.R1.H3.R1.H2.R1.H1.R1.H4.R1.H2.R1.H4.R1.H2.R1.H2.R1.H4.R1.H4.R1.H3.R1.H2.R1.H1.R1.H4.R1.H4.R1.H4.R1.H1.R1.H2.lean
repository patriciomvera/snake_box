import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s34441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 738671709728833556) (lf 57349)) (node (lf 22542605918217) (lf 7822203192758487072784) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953375891) (lf 954868686601748538) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 134153237332016) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 107215269789712) (lf 9002776810074652622884) (lf 13624270987)) (node (lf 1071961176664227982) (lf 7600842268271616311320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139083) (lf 9298276037806919712880) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 122610311200838) (lf 8255135803) (lf 8255135803))) (node (node (lf 954846693886673028) (lf 1134999476013858856) (lf 8707773023381373927466) (lf 954846693886673028)) (node (lf 31339772715033) (lf 1080966172666970140) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 76972189859852) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 1098959680723648520) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 1117005970372755534) (lf 990902974870536260) (lf 1564833)) (node (lf 12027736550504854511682) (lf 8855446054063609479208) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 105014366879780) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 738667309400621068) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3285391) (lf 8707628896098669903892) (lf 1597579)) (node (lf 57727649128457) (lf 9297996761853464100880) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045589) (lf 954876383585796174) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662549) (lf 1099000916571226162) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171471) (lf 878301993096364056) (lf 990882084149559332) (lf 1171471)) (node (lf 12550856883) (lf 981890282084319256) (lf 12550856883) (lf 12550856883)) (node (lf 6241869909) (lf 12818186248) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227619420) (lf 1062960569982378058) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1253401) (lf 1080971124630487086) (lf 945857082320945200) (lf 1253401)) (node (lf 12953526441) (lf 1135026961187029020) (lf 12953526441) (lf 12953526441)) (node (lf 7852597349) (lf 1099000914021089292) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 91266444738568) (lf 3318163) (lf 3318163))) (node (node (lf 2214797329) (lf 1008926176385433690) (lf 8707809069770579001418) (lf 2214797329)) (node (lf 1053962173196812426) (lf 8855274920576303972398) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 1062939679261450276) (lf 1957999) (lf 1957999)) (node (lf 3326265) (lf 765688907164893196) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 828743702276407316) (lf 11074117765)) (node (lf 837765199679471754) (lf 9298113855443775946768) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 65426781003847) (lf 1117012567241195610) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986798647) (lf 1062954527768805432) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 12886237212) (lf 6567806593440074252326) (lf 1187857)) (node (lf 1515685) (lf 8855446045267516456984) (lf 1515685) (lf 1515685)) (node (lf 139103322218715) (lf 115461539381256) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 1062970471157170268) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946378259) (lf 107215270133818) (lf 990902974870536240) (lf 1946378259)) (node (lf 12550758555) (lf 6863008542915004121128) (lf 12550758555) (lf 12550758555)) (node (lf 7047274567) (lf 122605479165972) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 101159633616904) (lf 3195157) (lf 3195157))) (node (node (lf 1400995) (lf 6862873421732043227152) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 8265096203806836424750) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 860285396771553322) (lf 16040911023) (lf 16040911023)) (node (lf 3227975) (lf 828739301813977100) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061023700435124228) (lf 138551552344099) (lf 9003001981259928535060) (lf 9740061023700435124228)) (node (lf 1351139264657915916) (lf 1008889885857382424) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1745049) (lf 8855401042256591503444) (lf 1745049) (lf 1745049)) (node (lf 66528306077753) (lf 12818645060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 819747502097350696) (lf 9002956955159259398182) (lf 12013707411)) (node (lf 65424633258023) (lf 1134999473395925020) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 1004384090159480844) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 76969035268104) (lf 2056439) (lf 2056439))) (node (node (lf 85837127537679366701088780) (lf 119859653664858) (lf 909828284765208632) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 1008911880922333224) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 1062954525352886292) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 6051198665889813790732) (lf 3408159) (lf 3408159))) (node (node (lf 100617059377319) (lf 1080943082922541072) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 9298276001523035996206) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 12818350128) (lf 1990771) (lf 1990771)) (node (lf 3293523) (lf 8707773006888699510796) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155655) (lf 3539297) (lf 6789149498030877360148) (lf 155655)) (node (lf 57727649128487) (lf 9297942718657935556624) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929188018558074372242) (lf 1116998273187381306) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 122607492431922) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1155085) (lf 981891930814890000) (lf 90164651491364) (lf 1155085)) (node (lf 7583703087) (lf 8855220865286147522584) (lf 7583703087) (lf 7583703087)) (node (lf 120410684874907) (lf 14966128703) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 129755190755398) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659603) (lf 837765199141748782) (lf 9003074050948594499626) (lf 5838659603)) (node (lf 1405154423445192728) (lf 117660629778460) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1876131) (lf 945860934504169484) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 828752495148040200) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 1008922871206674467) (lf 115455700910148) (lf 1564827)) (node (lf 1663051) (lf 9298239969427482083368) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 909817291058266148) (lf 8389533805) (lf 8389533805)) (node (lf 3506479) (lf 8707601870102859120652) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3457393) (lf 81368558469140) (lf 1089541)) (node (lf 101166412513444) (lf 981890281547448336) (lf 101166412513444) (lf 101166412513444)) (node (lf 14832804051) (lf 1135020368680943694) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 105015709057080) (lf 16712114389) (lf 16712114389))) (node (node (lf 3154239499) (lf 954870333587488792) (lf 1062939679261245476) (lf 3154239499)) (node (lf 102816619585683) (lf 1135012669415194648) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 105015708942344) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 990907373118521426) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759285257) (lf 1135014320159031342) (lf 1098979471933243440) (lf 31337759285257)) (node (lf 16711622825) (lf 1117024657037197340) (lf 16711622825) (lf 16711622825)) (node (lf 7315693637) (lf 860278798225293332) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 990885382684229640) (lf 3211529) (lf 3211529))) (node (node (lf 12953329817) (lf 1135026965952036954) (lf 9003074068540780544074) (lf 12953329817)) (node (lf 5033730061) (lf 954868685796442158) (lf 5033730061) (lf 5033730061)) (node (lf 7584210991) (lf 860280998456541222) (lf 7584210991) (lf 7584210991)) (node (lf 3473723) (lf 9002776796880513089548) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 990873288056537108) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 8855446040869469945872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16577650899) (lf 1135030264285593696) (lf 16577650899) (lf 16577650899)) (node (lf 16712130775) (lf 12818366532) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035244966473436872716) (lf 116561319460892) (lf 828753594659766310) (lf 10035244966473436872716)) (node (lf 16443187365) (lf 9298275989428408090648) (lf 16443187365) (lf 16443187365)) (node (lf 123160135155924) (lf 120952655151112) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056863) (lf 1099000919389798492) (lf 1056863) (lf 1056863))) (node (node (lf 3959644171) (lf 1008908582051905594) (lf 990907372917112880) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 9297978760649094119464) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 909832138022010900) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 120952453627912) (lf 3375385) (lf 3375385))) (node (node (lf 11342749829) (lf 8264825971336519286800) (lf 11342749829) (lf 11342749829)) (node (lf 1071978770998050958) (lf 8043744282121173909550) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 122606955561002) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375437) (lf 828739304229896204) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1138699) (lf 756694357259911184) (lf 747687701318516772) (lf 1138699)) (node (lf 61026049777679) (lf 6715371531134182948888) (lf 61026049777679) (lf 61026049777679)) (node (lf 2039961) (lf 8855446078252865290324) (lf 2039961) (lf 2039961)) (node (lf 13872528070710125199416) (lf 129749620613188) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013756563) (lf 105564390883363) (lf 828755793683021866) (lf 12013756563)) (node (lf 101717107859607) (lf 954858784151683100) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 860278797688422412) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023647) (lf 990868890009567240) (lf 2023647) (lf 2023647))) (node (node (lf 10478164982626875768844) (lf 131954281570416) (lf 1062950674377506872) (lf 10478164982626875768844)) (node (lf 1153027620231119008) (lf 7822347321140702724136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960491) (lf 1099000914557960212) (lf 7449960491) (lf 7449960491)) (node (lf 3178789) (lf 666609715228344332) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 6715371526736136437776) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618214931) (lf 927847088569040950) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896979) (lf 14965850160) (lf 7986896979) (lf 7986896979)) (node (lf 3424599) (lf 990868890815528972) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 8707610881700160389140) (lf 1204357)) (node (lf 31339370061861) (lf 8264961079325340647440) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132995625029) (lf 9298122885732774887482) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681444) (lf 990896933328093234) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 106501) (lf 1116999919636250640) (lf 1062939679261065252) (lf 106501)) (node (lf 3288670225) (lf 8855256894083166552088) (lf 3288670225) (lf 3288670225)) (node (lf 8191345281055680184474) (lf 105013292728328) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 134155384815686) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 927848737299611694) (lf 945853783786012720) (lf 12282175639)) (node (lf 12416639145) (lf 138551351017500) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 1004423672578670604) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 90166933094408) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826967) (lf 1117009268907638868) (lf 1098999263142838340) (lf 1826967)) (node (lf 58829979639883) (lf 7822239238048180518958) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 1004418176631062564) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309875) (lf 6789149493632830849036) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 81370840170516) (lf 4630585349)) (node (lf 12349415588) (lf 1135012668878323728) (lf 12349415588) (lf 12349415588)) (node (lf 121510330785941) (lf 1080980471687282772) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547861) (lf 945860937456959544) (lf 16443547861) (lf 16443547861))) (node (node (lf 5301985295) (lf 1135014318682636312) (lf 8117513238520078680100) (lf 5301985295)) (node (lf 12416606373) (lf 8265096191712208519192) (lf 12416606373) (lf 12416606373)) (node (lf 8389402717) (lf 6375899144) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 122609640210514) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598984) (lf 963877534855512118) (lf 120952453627952) (lf 10330428900450345598984)) (node (lf 9150449853405433495704) (lf 6862972514117985091624) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 6778560549) (lf 81370236190740) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 4563795976) (lf 3326217) (lf 3326217))) (node (node (lf 15101075617) (lf 1135030264486920288) (lf 1062970465587101788) (lf 15101075617)) (node (lf 7315628101) (lf 1080969475363045422) (lf 7315628101) (lf 7315628101)) (node (lf 110620845065368920025317422) (lf 122606687125542) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3547567) (lf 76970511958028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 1062930883168223252) (lf 4764917767)) (node (lf 2885984269) (lf 9298239956233342550032) (lf 2885984269) (lf 2885984269)) (node (lf 1761493) (lf 8043735292514105196622) (lf 1761493) (lf 1761493)) (node (lf 16577781975) (lf 111057050353732) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170764) (lf 123156241842204) (lf 1062940778772693030) (lf 87970662170764)) (node (lf 2007189) (lf 105564390883356) (lf 2007189) (lf 2007189)) (node (lf 138553499295956) (lf 14966128648) (lf 138553499295956) (lf 138553499295956)) (node (lf 974959) (lf 134153237332072) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 1062970465587003440) (lf 12550627467)) (node (lf 2072769) (lf 8264979106917989695528) (lf 2072769) (lf 2072769)) (node (lf 66528037642341) (lf 945837291984273428) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490073) (lf 990907372917112840) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 756683904920027152) (lf 1368103) (lf 1368103)) (node (lf 16175079631) (lf 8855419035764380090414) (lf 16175079631) (lf 16175079631)) (node (lf 111225898279995991999184944) (lf 1004423674591936554) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3359055) (lf 909804095509397516) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5033287691) (lf 878301992559493136) (lf 8707610890496253411364) (lf 5033287691)) (node (lf 91277957943850287122137102) (lf 7822176175558769311768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626072694811) (lf 9298276022413756923988) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114361) (lf 111063492804678) (lf 16712114361) (lf 16712114361))) (node (node (lf 1220629) (lf 954855490918711336) (lf 93465468076074) (lf 1220629)) (node (lf 135801968418983) (lf 1116988373152940060) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843421) (lf 122604942131212) (lf 1843421) (lf 1843421)) (node (lf 9445859000902036996286) (lf 738671705165299720) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 136352529645688) (lf 8707773031077955321912) (lf 221199)) (node (lf 614467) (lf 9298086847040151207976) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 122606552743972) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 666609717644263436) (lf 3326245) (lf 3326245))) (node (node (lf 6715398561535624495238) (lf 7822176171160722800656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020455122562727954) (lf 1008911881861857334) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 115455096930352) (lf 16577896691) (lf 16577896691)) (node (lf 3359067) (lf 1098955282677825548) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 765693305077186580) (lf 1204359)) (node (lf 57728185999397) (lf 7600896307069098344464) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734814781461) (lf 9298167921729048674362) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 122607492726834) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 79174300680324) (lf 756694357796782104) (lf 9002839860469435924516) (lf 79174300680324)) (node (lf 11216124826914795094032) (lf 8264979098121896673304) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 90166329114632) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 1004423676739420234) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159239) (lf 981891932828155950) (lf 1098976173398310960) (lf 12282159239)) (node (lf 106115288719513) (lf 1080980466318344220) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990819) (lf 1062926485121654796) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 801731996492808200) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1080981571400237142) (lf 1062970465587003462) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 864793394713935918) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957302051044) (lf 105014367158308) (lf 131957302051044) (lf 131957302051044)) (node (lf 3424567) (lf 765688905688498188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3342709) (lf 828743699994705940) (lf 2483200005)) (node (lf 7181131819) (lf 8043735258429244735504) (lf 7181131819) (lf 7181131819)) (node (lf 16443416725) (lf 1080981571198910550) (lf 16443416725) (lf 16443416725)) (node (lf 8121147495) (lf 1004423675531460664) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 107214061027356) (lf 1062939679261524004) (lf 13892722831)) (node (lf 2007219) (lf 8855401009271242670104) (lf 2007219) (lf 2007219)) (node (lf 6241820701) (lf 14965850120) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527069) (lf 1098993770618060882) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416393365) (lf 1080971125167358006) (lf 120952453644336) (lf 12416393365)) (node (lf 11584834533905444192282) (lf 8264925063722461151272) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 134156258156708) (lf 860288693830090772) (lf 134156258156708) (lf 134156258156708)) (node (lf 3457297) (lf 6979715080) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 1135043458626453624) (lf 352291) (lf 352291)) (node (lf 1495254456089526284) (lf 8265069182209072152622) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175194287) (lf 1062954526560845862) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 76972793659404) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 8707809040083765051412) (lf 13745036271623)) (node (lf 7315267621) (lf 837753097467166744) (lf 7315267621) (lf 7315267621)) (node (lf 1761433) (lf 8855446074954330406990) (lf 1761433) (lf 1761433)) (node (lf 2039929) (lf 122609640030276) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 138549404860444) (lf 9002839861568947552294) (lf 5570207763)) (node (lf 31339772796967) (lf 981877083783626780) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 134153237331976) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 666609712007053320) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069845) (lf 116561118134307) (lf 1099008059235991600) (lf 51129237069845)) (node (lf 516151) (lf 927847087629516840) (lf 516151) (lf 516151)) (node (lf 13282160193960349040680) (lf 1004423673115541524) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473693) (lf 1098999263142838280) (lf 3473693) (lf 3473693))) (node (node (lf 56628540203047) (lf 105562780172304) (lf 56628540203047) (lf 56628540203047)) (node (lf 1843345) (lf 9150593962542034059310) (lf 1843345) (lf 1843345)) (node (lf 13577380161132188991536) (lf 1098983323848310826) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3539279) (lf 1098955282677530636) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10403029131) (lf 878304191582781456) (lf 765702101304426532) (lf 10403029131)) (node (lf 131403384938639) (lf 9297915701458217795608) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825607806998102042) (lf 9150666044325327929434) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615731) (lf 115455096930374) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182981046450943836164) (lf 981877088682983464) (lf 8117396148228301717546) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 1080963973643681820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 105012756250636) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 81368424022024) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 981897981551394894) (lf 1062950674377801784) (lf 86441664369572614215221262)) (node (lf 5704818693) (lf 9298113868637915480104) (lf 5704818693) (lf 5704818693)) (node (lf 16846250187) (lf 1004403882979688484) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 6272631652368769122316) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 9297915697060171284496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361361107) (lf 8855401025763917086774) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 12818645040) (lf 16577880275) (lf 16577880275)) (node (lf 3539291) (lf 6789140490831622602772) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 8707601874500905631764) (lf 155653)) (node (lf 57727112241189) (lf 8264925050528321617936) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605092909203) (lf 963875885856505914) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 134148203995184) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 927831143100301328) (lf 801730896981262372) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 7822203197156533583896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733373595) (lf 105012756471820) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 12818645062) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 990885383489945642) (lf 1237015)) (node (lf 66524279136297) (lf 1135009369000722460) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 122604942311436) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 747687700647411720) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 1135020368882270286) (lf 1062960569982206020) (lf 1826977)) (node (lf 12027664488512300269574) (lf 9150593959243499175976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194667) (lf 90166329393188) (lf 7584194667) (lf 7584194667)) (node (lf 3408175) (lf 7453223273088327909388) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3375473) (lf 9002776801278559600660) (lf 1335443)) (node (lf 57728185999369) (lf 927847086018904080) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135043605) (lf 1008919579114340430) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 105015709040696) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 107215269855256) (lf 90166933356580) (lf 1140973575)) (node (lf 12282388627) (lf 1008911879848591384) (lf 12282388627) (lf 12282388627)) (node (lf 51133398294557) (lf 14965669896) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227553884) (lf 1062972121162809418) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13745439023113) (lf 1116988376039227438) (lf 990893079265738800) (lf 13745439023113)) (node (lf 12953526425) (lf 1080987063388209180) (lf 12953526425) (lf 12953526425)) (node (lf 7047258181) (lf 860277698713649172) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 1062940778772611080) (lf 3326211) (lf 3326211))) (node (node (lf 6509830169) (lf 1080983770423492698) (lf 8707854105766852788298) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 9150422825756193669166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 1062972118612672548) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 8117333081340843999244) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 8707691946493453205524) (lf 11074183301)) (node (lf 1053944579064422562) (lf 8855401004873196158992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834326425623) (lf 1135026965750710362) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 1062950674377728056) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175837705) (lf 13087801372) (lf 6789167522324991524902) (lf 26939175837705)) (node (lf 1515669) (lf 9298167903037351002136) (lf 1515669) (lf 1515669)) (node (lf 139103053766869) (lf 115455096930312) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 1062970465587028060) (lf 1056891) (lf 1056891))) (node (node (lf 1946378251) (lf 927848738104918074) (lf 111057654333488) (lf 1946378251)) (node (lf 16845856939) (lf 864791195287994408) (lf 16845856939) (lf 16845856939)) (node (lf 7047274535) (lf 105013293137940) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 101162049536008) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 864774701002719248) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 8855392014166615818286) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 860288695306485802) (lf 16040714415) (lf 16040714415)) (node (lf 3293511) (lf 828739301948194828) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061028098481635332) (lf 878285499884830736) (lf 1062930883168501780) (lf 9740061028098481635332)) (node (lf 1351139265060569100) (lf 1080947480969052184) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 2040033) (lf 9298122900026426048596) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515448) (lf 6980100164) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161191059) (lf 878301994170105896) (lf 990883184466690086) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 819750793317302300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 860277698176778252) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 801717702841434120) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875818004) (lf 119859855229018) (lf 945857082321043512) (lf 10478164982626875818004)) (node (lf 1564847) (lf 1080969474960392232) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 1062930883168428052) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 6272559594774731063308) (lf 3440927) (lf 3440927))) (node (node (lf 96218610196615) (lf 1116971880478375952) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 864793395250806838) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255348851) (lf 6375899184) (lf 8255348851) (lf 8255348851)) (node (lf 3424597) (lf 9002920912068589207564) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 747678906567671828) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 6863008529720864587792) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206032956583854226) (lf 8855392020763685584954) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867109) (lf 105015306403890) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946296333) (lf 1008895936393117712) (lf 909817289648767012) (lf 1946296333)) (node (lf 26941189333009) (lf 9297942723055982067736) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407855771) (lf 105012755791880) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 129749620613190) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 878304193596047406) (lf 828760191729549360) (lf 5838921751)) (node (lf 11511308765289750265880) (lf 123158187999260) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925351) (lf 945832893937762316) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 90164517175304) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 1008922877850550356) (lf 1098993765584617540) (lf 1826971)) (node (lf 6107553867) (lf 9298275998224501112872) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 1004413778584485924) (lf 8389533805) (lf 8389533805)) (node (lf 3244337) (lf 9002749775282748817420) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3482023) (lf 909808493555744788) (lf 872488965)) (node (lf 11342758052) (lf 1008911879311720464) (lf 11342758052) (lf 11342758052)) (node (lf 16443416787) (lf 963886881375436884) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 101161445670968) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301723147) (lf 1008913529116033048) (lf 1098968476817080356) (lf 5301723147)) (node (lf 133603213598867) (lf 7822347312344609701912) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321749) (lf 101161445556232) (lf 6510321749) (lf 6510321749)) (node (lf 139105067180253) (lf 1004423677276291154) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 84626873552489231146975240) (lf 105565331415094) (lf 4698177584) (lf 84626873552489231146975240)) (node (lf 106115288604825) (lf 1135039055815114780) (lf 106115288604825) (lf 106115288604825)) (node (lf 7315693605) (lf 860280997248581652) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 1062942977795899400) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 1080987068958376032) (lf 8707854110164899299410) (lf 15100813465)) (node (lf 7315628107) (lf 963875885051199534) (lf 7315628107) (lf 7315628107)) (node (lf 7449960527) (lf 105014500917286) (lf 7449960527) (lf 7449960527)) (node (lf 3506491) (lf 801717702841729036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 81370840334356) (lf 2617319431)) (node (lf 3288686629) (lf 9150593946049359642640) (lf 3288686629) (lf 3288686629)) (node (lf 14430134423) (lf 1117024661869101168) (lf 14430134423) (lf 14430134423)) (node (lf 16712130743) (lf 6375915588) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035244966473436872712) (lf 117660831105052) (lf 91264028901414) (lf 10035244966473436872712)) (node (lf 16443187349) (lf 783718697226534940) (lf 16443187349) (lf 16443187349)) (node (lf 1135030266232520916) (lf 122610311200776) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007735) (lf 129755190755432) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 1008913531397734458) (lf 1062964968028782640) (lf 6107389979)) (node (lf 1581243) (lf 864793394311282728) (lf 1581243) (lf 1581243)) (node (lf 135255904018598) (lf 909808494965243924) (lf 135255904018598) (lf 135255904018598)) (node (lf 3408153) (lf 6979878920) (lf 3408153) (lf 3408153))) (node (node (lf 15369314469) (lf 8855121781696298680336) (lf 15369314469) (lf 15369314469)) (node (lf 1843407) (lf 8265105211006091182126) (lf 1843407) (lf 1843407)) (node (lf 62129856913457) (lf 105014769532970) (lf 62129856913457) (lf 62129856913457)) (node (lf 3391821) (lf 8707691942095406694412) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1812045835) (lf 878294295977984016) (lf 6789149506826970382372) (lf 1812045835)) (node (lf 91276186993368266130636814) (lf 6862945483724127797272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1117015867253227672) (lf 9298167936022699835476) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130805) (lf 129757338239044) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161240211) (lf 105564391890984) (lf 93463052156970) (lf 14161240211)) (node (lf 135802102669479) (lf 963865983540641820) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 765688908842614796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 76972793364488) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 131954483134576) (lf 1098979471933341752) (lf 270363)) (node (lf 1597507) (lf 8265069178910537269288) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 860278799299035172) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 7453151215494289850380) (lf 3195173) (lf 3195173))) (node (node (lf 127004935774343) (lf 6862945479326081286160) (lf 127004935774343) (lf 127004935774343)) (node (lf 102158438020456222141603906) (lf 954868686333313078) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332435) (lf 111057050353712) (lf 8255332435) (lf 8255332435)) (node (lf 3473751) (lf 8707854071681992327180) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 9002758786880050085908) (lf 1335429)) (node (lf 26940786647049) (lf 8855256889685120040976) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045651) (lf 9150566947541339553850) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724918087124272316500) (lf 990889780932476978) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 237581) (lf 1134996725959720976) (lf 1098968476816900132) (lf 237581)) (node (lf 7583703081) (lf 9150404799263056248856) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956933029675162) (lf 81370235961352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 945866978798223434) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 954858789453594670) (lf 990889780730806320) (lf 14429659287)) (node (lf 12416639129) (lf 1008919572671741980) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 105012756545548) (lf 1925315) (lf 1925315)) (node (lf 9482761497348356702400) (lf 1062939679260966920) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564815) (lf 1135023667417153620) (lf 129749620686916) (lf 1564815)) (node (lf 50033081278475) (lf 8264961095818015064110) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 990896932388569124) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326259) (lf 747674510937079820) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 1062930883168043028) (lf 1409392645)) (node (lf 1400875) (lf 8265069165716397735952) (lf 1400875) (lf 1400875)) (node (lf 134704470319253) (lf 1117009268706312276) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513108) (lf 1004418177973239864) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956875) (lf 92369915805724) (lf 9002956954059747770404) (lf 9731956875)) (node (lf 16443187379) (lf 8855392002071987912728) (lf 16443187379) (lf 16443187379)) (node (lf 6510321693) (lf 14965833736) (lf 6510321693) (lf 6510321693)) (node (lf 141304224653533) (lf 1062964973599031378) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268893333) (lf 981891933365026870) (lf 6979878960) (lf 10268893333)) (node (lf 1531963) (lf 864786797241417768) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 122605479002132) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 4698013704) (lf 3375377) (lf 3375377))) (node (node (lf 1008911880453030032) (lf 1117024662070427760) (lf 1098999263142936668) (lf 1008911880453030032)) (node (lf 6241689613) (lf 1116998272382074926) (lf 6241689613) (lf 6241689613)) (node (lf 16175194347) (lf 122606687141926) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 909804095509233676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 8117477200926966628372) (lf 4765048839)) (node (lf 7315218469) (lf 9298275985030361579536) (lf 7315218469) (lf 7315218469)) (node (lf 1843415) (lf 8265096221399022469198) (lf 1843415) (lf 1843415)) (node (lf 16577781943) (lf 122609103093828) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 123158389325852) (lf 1098969576328527910) (lf 1204243)) (node (lf 16443023509) (lf 927833887449874460) (lf 16443023509) (lf 16443023509)) (node (lf 1826911) (lf 129755190755336) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 134155384815720) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 1098999263142838320) (lf 14698111115)) (node (lf 16913006778) (lf 8855274917277769089064) (lf 16913006778) (lf 16913006778)) (node (lf 66527500738601) (lf 1004418175557320724) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375389) (lf 1098993765584617480) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 783705503086903312) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101190289) (lf 9150566940944269787182) (lf 15101190289) (lf 15101190289)) (node (lf 13577312605488510992432) (lf 105014769811498) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408207) (lf 990868890010025996) (lf 3408207) (lf 3408207)))) (node (node (node (lf 5033385995) (lf 837748699420712976) (lf 765702099828031524) (lf 5033385995)) (node (lf 91277957943849737030778894) (lf 8264898033328603856920) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104575551798932480008470554) (lf 8265123247394833252438) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249018041) (lf 111057050353734) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944596496403) (lf 954870334661230632) (lf 1062942977795948586) (lf 15944596496403)) (node (lf 135801968320663) (lf 1135002771930857500) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304993) (lf 860285394758287372) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 747678904554258440) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 138551351337084) (lf 9002956965054864048184) (lf 188431)) (node (lf 680003) (lf 8265096200508301541416) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 860285396368900132) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 8707529812508821061644) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707362447522) (lf 8264898028930557345808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222074355730) (lf 1080969475899916342) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 122609640030256) (lf 16846332147) (lf 16846332147)) (node (lf 3391835) (lf 9003074034455920082956) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 7453250299084138692628) (lf 1597575)) (node (lf 57727112224777) (lf 8264979093723850162192) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158293) (lf 9150666026733141884986) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114419) (lf 1062954527366152242) (lf 16712114419) (lf 16712114419))) (node (node (lf 9664831626) (lf 878294296514854936) (lf 90164651655204) (lf 9664831626)) (node (lf 1466419) (lf 8855274908481676066840) (lf 1466419) (lf 1466419)) (node (lf 6510321755) (lf 122606552645640) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366109) (lf 111063493050442) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 1008901984982138926) (lf 101159633616944) (lf 14429642887)) (node (lf 136902151184567) (lf 1135023662652096540) (lf 136902151184567) (lf 136902151184567)) (node (lf 8929278100447367282850) (lf 1062926485121916940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 828753594659684360) (lf 3219847) (lf 3219847))) (node (node (lf 2214830105) (lf 1117010368419266646) (lf 1098999263142838342) (lf 2214830105)) (node (lf 1053962173398212802) (lf 7822257252446690033710) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168874) (lf 90166933577764) (lf 138554573168874) (lf 138554573168874)) (node (lf 3506487) (lf 6567806579146423091212) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 7453313349478921994260) (lf 4630683653)) (node (lf 102816082649227) (lf 8265096187314162008080) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206549) (lf 1117010368217940054) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 105015709335608) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 107214597963804) (lf 1098968476817358884) (lf 11745222795)) (node (lf 12013838485) (lf 8265123213309972791320) (lf 12013838485) (lf 12013838485)) (node (lf 68725718556701) (lf 111063492804616) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549869) (lf 1099000918718709842) (lf 16980549869) (lf 16980549869))) (node (node (lf 12416458905) (lf 1135007172595253302) (lf 6979895344) (lf 12416458905)) (node (lf 11585104751532957909018) (lf 8855220874082240544808) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892455) (lf 1004403881905946644) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 129749620228104) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 684626310076760080) (lf 417827) (lf 417827)) (node (lf 1495254456089477132) (lf 9150512897748741242926) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16040943823) (lf 1098983323579875366) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 1062926485121531916) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 9002956945263654748180) (lf 22541666230281)) (node (lf 7315267597) (lf 105563317043224) (lf 7315267597) (lf 7315267597)) (node (lf 1843413) (lf 9150666037728258162766) (lf 1843413) (lf 1843413)) (node (lf 66528440393833) (lf 120959097602116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570453523) (lf 138551552344092) (lf 945847186716393510) (lf 5570453523)) (node (lf 31339772796951) (lf 1008898681950502940) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 134155384815624) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 738667307118723080) (lf 2105583) (lf 2105583))) (node (node (lf 51129505521685) (lf 116561118134339) (lf 97861233049650) (lf 51129505521685)) (node (lf 516143) (lf 954868685393788968) (lf 516143) (lf 516143)) (node (lf 13282196222757368004648) (lf 105013293416468) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490077) (lf 129749620686856) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120685952419553314) (lf 954842291477118992) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1974417) (lf 9298167915131978907694) (lf 1974417) (lf 1974417)) (node (lf 16175194349) (lf 105015306240048) (lf 16175194349) (lf 16175194349)) (node (lf 3162451) (lf 1062926485121712140) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11476770955) (lf 105562780229648) (lf 8117333094534983532580) (lf 11476770955)) (node (lf 855780147877691534) (lf 6715398552731947221016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439179) (lf 9150666047623862812768) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 122609640030278) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268876947) (lf 1008913530189774888) (lf 8707691958588081111082) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 1135007169977434140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 76972189843468) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 945837291111350280) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 1008919577168183374) (lf 9003074058645175894072) (lf 1319067)) (node (lf 11953940565910645915652) (lf 8855401018067335692328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 105014366863396) (lf 16846250155) (lf 16846250155)) (node (lf 3375405) (lf 738667307924226060) (lf 3375405) (lf 3375405))) (node (node (lf 1384489) (lf 6715398548333900709904) (lf 1384489) (lf 1384489)) (node (lf 120410819158163) (lf 8855446061760190873654) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 6980100144) (lf 16577880243) (lf 16577880243)) (node (lf 3318163) (lf 738671707312914452) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 9002749779680795328532) (lf 286725)) (node (lf 31339370061863) (lf 8855220860888101011472) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929206034056162730178) (lf 1008911882130292794) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 105015306387506) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 954870333050617872) (lf 828752495148138532) (lf 13624369291)) (node (lf 3288719401) (lf 8043564126041450856472) (lf 3288719401) (lf 3288719401)) (node (lf 138003542139035) (lf 122606552866852) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 6980100166) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 819750800632234030) (lf 9003001993354556440618) (lf 3691192343)) (node (lf 66524279136281) (lf 113262583201820) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 909804096918732812) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 765702099425329160) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269911) (lf 981901273039798307) (lf 1098989367538040900) (lf 1269911)) (node (lf 12027736546106338197510) (lf 9298167911833444024360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584194667) (lf 122606552924196) (lf 7584194667) (lf 7584194667)) (node (lf 3440943) (lf 8117306059743079727116) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3408241) (lf 828743699055116308) (lf 1597587)) (node (lf 101716168335525) (lf 954868683783176208) (lf 101716168335525) (lf 101716168335525)) (node (lf 12544200348022960848916) (lf 1080977173152399438) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980582645) (lf 101161445654584) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154255887) (lf 927848735823216664) (lf 1062939679261229092) (lf 3154255887)) (node (lf 16308953267) (lf 1080969473886650392) (lf 16308953267) (lf 16308953267)) (node (lf 8389369947) (lf 105015306240008) (lf 8389369947) (lf 8389369947)) (node (lf 14020088513050675347548) (lf 1098989372571549770) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31337759301641) (lf 1116999921649516590) (lf 101162049536048) (lf 31337759301641)) (node (lf 16711688377) (lf 1117015860944044060) (lf 16711688377) (lf 16711688377)) (node (lf 7047258149) (lf 738671709124853780) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 1098969576328445960) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 1117012567442522202) (lf 9003002010946742485066) (lf 6509830161)) (node (lf 6241738821) (lf 9297996778346138517550) (lf 6241738821) (lf 6241738821)) (node (lf 7584211047) (lf 1098983323445657636) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 765688909446594572) (lf 3391803) (lf 3391803)))) (node (node (node (lf 90169886736517) (lf 3539321) (lf 9002839851673342902292) (lf 90169886736517)) (node (lf 1053937981793255562) (lf 8265123208911926280208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672278) (lf 1080987068757049440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 1098983324787834936) (lf 16712130803) (lf 16712130803))) (node (node (lf 82208726765350394861289480) (lf 113260637044764) (lf 765703200681836582) (lf 82208726765350394861289480)) (node (lf 2007225) (lf 9150666008041444212760) (lf 2007225) (lf 2007225)) (node (lf 139103322218709) (lf 122609640030216) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056887) (lf 1062972122370768988) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 954870335869190202) (lf 1062960569982206000) (lf 3959660571)) (node (lf 16845856923) (lf 8264961092519480180776) (lf 16845856923) (lf 16845856923)) (node (lf 6912794663) (lf 81370236370964) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 1062950674377408520) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 7822104113566684741648) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 9150539919346505515054) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 105014769516586) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342663) (lf 7453313345080875483148) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061028098951421958) (lf 89619861569552) (lf 1098959680724336660) (lf 9740061028098951421958)) (node (lf 1433647) (lf 1134990677302804504) (lf 1433647) (lf 1433647)) (node (lf 1843353) (lf 8265123246295321624660) (lf 1843353) (lf 1843353)) (node (lf 13872496543863466164280) (lf 14966128708) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013723795) (lf 837761900606865448) (lf 9003074048749571244070) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 837765192095219740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 738667311078342668) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 828739301008310280) (lf 2056383) (lf 2056383))) (node (node (lf 10478164982626875817996) (lf 123158188548192) (lf 990893079265837112) (lf 10478164982626875817996)) (node (lf 12953526433) (lf 1116998271979421736) (lf 12953526433) (lf 12953526433)) (node (lf 7315742795) (lf 1062972117538930708) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 666609713886167052) (lf 3490079) (lf 3490079))) (node (node (lf 127005338443943) (lf 1134986279256293392) (lf 127005338443943) (lf 127005338443943)) (node (lf 63227757764691) (lf 7822257256844736544822) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 14965833776) (lf 7852679251) (lf 7852679251)) (node (lf 3359063) (lf 8117513225325939146764) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 7453232284685629177876) (lf 1106053)) (node (lf 57728185999399) (lf 864791193677381648) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 9150539925943575281722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 122607492448306) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946296333) (lf 1008913528579162128) (lf 990882084149395492) (lf 1946296333)) (node (lf 62125695688745) (lf 864791194214252568) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003407790235) (lf 76972189384712) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 129757338239046) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 105564794544174) (lf 97861098684464) (lf 10268893331)) (node (lf 1405189058262794264) (lf 131954281152540) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1990887) (lf 1004418175020449804) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 909817289648668680) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 1080980466318344227) (lf 120953259130948) (lf 1237135)) (node (lf 7181295691) (lf 6863008546213539004462) (lf 7181295691) (lf 7181295691)) (node (lf 925805) (lf 945860936114782244) (lf 925805) (lf 925805)) (node (lf 3162419) (lf 6272640659568023879692) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 945837291111579668) (lf 1409359877)) (node (lf 101166412513444) (lf 1080969473349779472) (lf 101166412513444) (lf 101166412513444)) (node (lf 14295916693) (lf 981901279884951636) (lf 14295916693) (lf 14295916693)) (node (lf 16980549861) (lf 122607895101496) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154239495) (lf 1080971123154092056) (lf 8117477209723059650596) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 8855364980474223640600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057749) (lf 122607894986760) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599021) (lf 115461539561554) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330320810210796666888) (lf 107215270101046) (lf 111055641018416) (lf 10330320810210796666888)) (node (lf 136902151184553) (lf 1135043453861691420) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852564549) (lf 1004396185324437524) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 97859890708488) (lf 3260681) (lf 3260681))) (node (node (lf 12953329809) (lf 1117015865977405536) (lf 9003002015344788996178) (lf 12953329809)) (node (lf 6241738765) (lf 981890283560714286) (lf 6241738765) (lf 6241738765)) (node (lf 7449960495) (lf 860288695038050342) (lf 7449960495) (lf 7449960495)) (node (lf 3522875) (lf 828739301008605196) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 1062930883168206868) (lf 4764803079)) (node (lf 3288686605) (lf 9298167898639304491024) (lf 3288686605) (lf 3288686605)) (node (lf 16577650839) (lf 1135039060378615920) (lf 16577650839) (lf 16577650839)) (node (lf 16577880279) (lf 14965850180) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 119857706909724) (lf 91264163119142) (lf 9731956877)) (node (lf 1351829) (lf 819747494782369820) (lf 1351829) (lf 1351829)) (node (lf 138553499295962) (lf 12818645000) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007727) (lf 129749620686943) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 1080971125435793466) (lf 1098993765584617520) (lf 12550627475)) (node (lf 16980123835) (lf 7822257249148155150376) (lf 16980123835) (lf 16980123835)) (node (lf 66528037642343) (lf 1004413777510744084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 129749620391944) (lf 3424537) (lf 3424537))) (node (node (lf 15369281669) (lf 9150269686876188377104) (lf 15369281669) (lf 15369281669)) (node (lf 1974479) (lf 9298122879135705120814) (lf 1974479) (lf 1974479)) (node (lf 62129722695729) (lf 1004413778987139114) (lf 62129722695729) (lf 62129722695729)) (node (lf 3457357) (lf 9002839847275296391180) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033271307) (lf 783715955024183312) (lf 747687702660694052) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 864783497632743448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133398278219) (lf 9150666041026793046100) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130745) (lf 134153237332036) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161436819) (lf 105564391104552) (lf 945849385739485226) (lf 14161436819)) (node (lf 135802102669463) (lf 1008901980485435420) (lf 135802102669463) (lf 135802102669463)) (node (lf 12987084341976450695200) (lf 105012756086796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 1062926485121237000) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 136352327729187) (lf 1062950674377523256) (lf 778273)) (node (lf 565315) (lf 8855364989270316662824) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 860280998322323492) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 7748299120674179547148) (lf 3260709) (lf 3260709))) (node (node (lf 100617059360903) (lf 864783497095872528) (lf 100617059360903) (lf 100617059360903)) (node (lf 102157552558725185994768402) (lf 963875885588070454) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332403) (lf 122609103093808) (lf 8255332403) (lf 8255332403)) (node (lf 3490135) (lf 9003001976861882023948) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 765693303735009300) (lf 1597573)) (node (lf 57727649128485) (lf 9297978747454954586128) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995624981) (lf 8855446063959214129210) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936101522781798484) (lf 1004423675128807474) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79174300680324) (lf 1135014318145765392) (lf 828752498369429540) (lf 79174300680324)) (node (lf 7583703057) (lf 864793393237540888) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956933029609626) (lf 122605478772744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1004418179181199434) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 954870335063883822) (lf 97863514603568) (lf 12282159251)) (node (lf 16711622839) (lf 981901273039798300) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 76972794044428) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 1098968476816801800) (lf 3162371) (lf 3162371))) (node (node (lf 1826959) (lf 981902379597906006) (lf 134148204068932) (lf 1826959)) (node (lf 58829174300683) (lf 8855256906177794457646) (lf 58829174300683) (lf 58829174300683)) (node (lf 1135039063399416036) (lf 990882084351082532) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 8707610877302113878028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 1098959680723877908) (lf 2483134469)) (node (lf 3959808043) (lf 8855364976076177129488) (lf 3959808043) (lf 3959808043)) (node (lf 16443482325) (lf 1135023667215827028) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 990896933730746424) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 107213658325020) (lf 990882084955062308) (lf 9731956871)) (node (lf 1466533) (lf 9150539907251877609496) (lf 1466533) (lf 1466533)) (node (lf 68725987057693) (lf 12818366472) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050861) (lf 1062964968028889170) (lf 17249050861) (lf 17249050861))) (node (node (lf 12416393367) (lf 1008913531129298998) (lf 129749620391984) (lf 12416393367)) (node (lf 32439015923739) (lf 7600842277067709333544) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676901) (lf 860285395295158292) (lf 15906676901) (lf 15906676901)) (node (lf 3408145) (lf 111055640854536) (lf 3408145) (lf 3408145))) (node (node (lf 303139) (lf 1135039058432458864) (lf 9003074078436385194076) (lf 303139)) (node (lf 7315431437) (lf 1135012670891589678) (lf 7315431437) (lf 7315431437)) (node (lf 16175194343) (lf 1004423674323501094) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 945832893065068556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 8707773011286746021908) (lf 11208351879)) (node (lf 7315218445) (lf 756688302966538264) (lf 7315218445) (lf 7315218445)) (node (lf 15101255833) (lf 8855392031758801862734) (lf 15101255833) (lf 15101255833)) (node (lf 16577650871) (lf 115461539381316) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 131954482479132) (lf 828753597881057318) (lf 1812111379)) (node (lf 1098979476094877844) (lf 954855485616750620) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 794719) (lf 129749620613128) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 1099008064269221996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 113262583898190) (lf 129749620686896) (lf 14698373275)) (node (lf 1564735) (lf 9150422822457658785832) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 990896931314827284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 120953259130888) (lf 3391773) (lf 3391773))) (node (node (lf 30239321546759) (lf 819734300642738192) (lf 30239321546759) (lf 30239321546759)) (node (lf 16174932113) (lf 9298140893534214635566) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242032) (lf 122606955855914) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3457359) (lf 76972793823244) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5033517067) (lf 837759150552727568) (lf 6789167521225479897124) (lf 5033517067)) (node (lf 96218744414351) (lf 8855193843688383250456) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 8855446081551400173658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284664) (lf 122609103093830) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190542357) (lf 963862690173468712) (lf 1098971775351783466) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 837769590141796380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2105569) (lf 860288693293219852) (lf 2105569) (lf 2105569)) (node (lf 8658067577) (lf 81367081844744) (lf 8658067577) (lf 8658067577))) (node (node (lf 516111) (lf 138551552901244) (lf 8707854095871248138296) (lf 516111)) (node (lf 1663171) (lf 8855392010868080934952) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1004400584444756004) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 9002677717688710758412) (lf 3211559) (lf 3211559))) (node (node (lf 8486285992611741450374) (lf 8855193839290336739344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410953392339) (lf 1116998272918945846) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 120959097602096) (lf 16443662547) (lf 16443662547)) (node (lf 3440987) (lf 6272631656766815633428) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 8117333085738890510356) (lf 1204363)) (node (lf 31339370061833) (lf 8855274904083629555728) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045637) (lf 9298239979323086733370) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 1062972119552196658) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9463480452) (lf 783715955561054232) (lf 909817289648930852) (lf 9463480452)) (node (lf 11289920813158002606098) (lf 927847086555775000) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 105014500835336) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 122609103339594) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 1008913530592428078) (lf 101159767834672) (lf 14429905047)) (node (lf 101717107875993) (lf 1135024762163740700) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876069) (lf 1062972117002059788) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 91264028819464) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 1135024766928781398) (lf 1099008059235991622) (lf 2214830097)) (node (lf 981897982089117834) (lf 7896044228741662457902) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 122606553202724) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522871) (lf 6789167508031340363788) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 7748461254658811691028) (lf 4630814725)) (node (lf 129205167055019) (lf 8855391997673941401616) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269653364884) (lf 1008926176184107098) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 101162049855544) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 102265520603164) (lf 9003074047650059616292) (lf 11745222791)) (node (lf 16443138213) (lf 8855419023669752184856) (lf 16443138213) (lf 16443138213)) (node (lf 8389369885) (lf 111057050353672) (lf 8389369885) (lf 8389369885)) (node (lf 16980549853) (lf 120953259155548) (lf 16980549853) (lf 16980549853))) (node (node (lf 828750302635278484) (lf 1135014320695902262) (lf 129749620408368) (lf 828750302635278484)) (node (lf 11585104751532957843482) (lf 9150368779262130241576) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7449944167) (lf 105013293121556) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 134148203610120) (lf 3522833) (lf 3522833))) (node (node (lf 1351843) (lf 6198790635077291409424) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 9298086850338686091310) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1099000915765919782) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 1098955282677366796) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 990873288862040084) (lf 79790579942186610048679940)) (node (lf 7315169293) (lf 954846689523630104) (lf 7315169293) (lf 7315169293)) (node (lf 16711950549) (lf 8043744303011894837332) (lf 16711950549) (lf 16711950549)) (node (lf 66528440295481) (lf 120952655151172) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659219) (lf 783718705078321192) (lf 1062940778772856870) (lf 10134659219)) (node (lf 31339772698647) (lf 1080956277062172700) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 860268902083624972) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 747674506507681800) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 116561320345684) (lf 97863514751026) (lf 51129237020685)) (node (lf 1581247) (lf 963875884648546344) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044840) (lf 81370840555540) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522845) (lf 134148204068872) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 963849490866077712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079569) (lf 9150666020136072118318) (lf 16175079569) (lf 16175079569)) (node (lf 17248952557) (lf 105015708942384) (lf 17248952557) (lf 17248952557)) (node (lf 3195219) (lf 7748542315054057996300) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13624254603) (lf 105564056190992) (lf 765702103586127908) (lf 13624254603)) (node (lf 1071961176664260774) (lf 6862972505321892069400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139091) (lf 9298240000213807661152) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 120959097602118) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876933) (lf 1080956280485314600) (lf 9002839863767970807850) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 105565598990364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 122604942295052) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 990873288056143880) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 1008919579315667022) (lf 120952453644356) (lf 1319063)) (node (lf 56630687948871) (lf 9150566937645734903848) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 90166329376804) (lf 15772246187) (lf 15772246187)) (node (lf 3391789) (lf 6789140486433576091660) (lf 3391789) (lf 3391789))) (node (node (lf 26940786663461) (lf 6862972500923845558288) (lf 26940786663461) (lf 26940786663461)) (node (lf 133604958691475) (lf 9150666024534118629430) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315731) (lf 129755190755376) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 7748371182666264117268) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 747678905225494548) (lf 548869)) (node (lf 26940786663433) (lf 9150368766067990708240) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 1080969476168351802) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867123) (lf 97862910771250) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624500363) (lf 963877532305375248) (lf 90164517273636) (lf 13624500363)) (node (lf 3288719377) (lf 8264925054926368129048) (lf 3288719377) (lf 3288719377)) (node (lf 138003407855819) (lf 14965850175) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 14966128710) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 878301994572759086) (lf 1062942977796407338) (lf 5838675991)) (node (lf 66524279021593) (lf 116561118134300) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 1004413776973873164) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 90163174998024) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269903) (lf 981901280086278228) (lf 990907372917112900) (lf 1269903)) (node (lf 12027736550504384708614) (lf 9150666016837537234984) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389501035) (lf 909832139095752740) (lf 8389501035) (lf 8389501035)) (node (lf 3457327) (lf 738667311682322444) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 81368424251412) (lf 7158066364012550996100)) (node (lf 101166412513444) (lf 963875883037933584) (lf 101166412513444) (lf 101166412513444)) (node (lf 12544308438262509879316) (lf 1117005970171428942) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114405) (lf 122607895085112) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 954852741401444376) (lf 1098968476817063972) (lf 5301739535)) (node (lf 16308986035) (lf 1116998270905679896) (lf 16308986035) (lf 16308986035)) (node (lf 6241869853) (lf 122607492284424) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025498824900700) (lf 1099000918181838922) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 18143619751945) (lf 1135002774548742190) (lf 1062950674377408560) (lf 18143619751945)) (node (lf 12416524441) (lf 1135030259721961500) (lf 12416524441) (lf 12416524441)) (node (lf 7852630117) (lf 1004392886789505044) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 93461709930504) (lf 3178761) (lf 3178761))) (node (node (lf 10805780625) (lf 1135026963804553306) (lf 1062960569982451786) (lf 10805780625)) (node (lf 7315480645) (lf 927847088032170030) (lf 7315480645) (lf 7315480645)) (node (lf 7584211023) (lf 1099000915631702052) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 8707628891700623392780) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3187075) (lf 945837291111743508) (lf 1105927)) (node (lf 1053944578863022218) (lf 9298140877041540218896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248573974) (lf 1117015865776078944) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 1099000916973879352) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 113262784528412) (lf 801731996492890150) (lf 10035172900632860393480)) (node (lf 12416491669) (lf 9298239960631389061144) (lf 12416491669) (lf 12416491669)) (node (lf 1135030266232520916) (lf 120959097602056) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056879) (lf 1098999268176199772) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 981891933633462330) (lf 1098989367538040880) (lf 6107144219)) (node (lf 102816351084699) (lf 8855256902879259574312) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 122605479182356) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 115454224400392) (lf 3326229) (lf 3326229))) (node (node (lf 10773348921001831055364) (lf 8043465042451602014224) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893197967) (lf 9298113871936450363438) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 93464864260138) (lf 1974385) (lf 1974385)) (node (lf 3244363) (lf 8117396131735627300876) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061028098951421956) (lf 107212047613968) (lf 9003074038853966594068) (lf 9740061028098951421956)) (node (lf 26941189349415) (lf 6420223625954293252120) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711950489) (lf 8855419056655101018196) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259417144) (lf 129755190755396) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 878304193193394216) (lf 801734195516145706) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 105564793585692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585337444088922204) (lf 1004392886252634124) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023663) (lf 76970377445384) (lf 2023663) (lf 2023663))) (node (node (lf 10478164980977407000588) (lf 123158390112352) (lf 101162049634360) (lf 10478164980977407000588)) (node (lf 17248559289) (lf 1135012670488936488) (lf 17248559289) (lf 17248559289)) (node (lf 7315742763) (lf 1098983322371915796) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 6789068428839538032652) (lf 3522847) (lf 3522847))) (node (node (lf 100616656707719) (lf 6420223621556246741008) (lf 100616656707719) (lf 100616656707719)) (node (lf 63228026216531) (lf 8855274924974350483510) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 12818366512) (lf 7852679219) (lf 7852679219)) (node (lf 3408215) (lf 9002956940865608237068) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 7748380189865518874644) (lf 1138821)) (node (lf 57727112241161) (lf 7822239221555506102288) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 8855401027962940342330) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 945860937054306354) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 139277) (lf 1080971122617221136) (lf 90166933192740) (lf 139277)) (node (lf 62125695688721) (lf 7822239225953552613400) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675210) (lf 122604941836296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 134153237332038) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 107215270035502) (lf 97861232902192) (lf 10268893319)) (node (lf 12953526455) (lf 136352327729180) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 990868890211549196) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 990882084149297160) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564823) (lf 1080980471888609364) (lf 1062970465587003460) (lf 1564823)) (node (lf 5302214667) (lf 864791195690647598) (lf 5302214667) (lf 5302214667)) (node (lf 1024109) (lf 945846088077295652) (lf 1024109) (lf 1024109)) (node (lf 3195187) (lf 747674507178983436) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 990873288056373268) (lf 2483101701)) (node (lf 12349415590) (lf 1116998270368808976) (lf 12349415590) (lf 12349415590)) (node (lf 134705007206611) (lf 1008922877649223764) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549845) (lf 1004413779926663224) (lf 16980549845) (lf 16980549845))) (node (node (lf 5301723143) (lf 1134996726496591896) (lf 8707773020082839044132) (lf 5301723143)) (node (lf 1515699) (lf 9298086838244058185752) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 12818350088) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599005) (lf 115455701016658) (lf 16980599005) (lf 16980599005))) (node (node (lf 10330428900450345598996) (lf 927848737836482614) (lf 115454224400432) (lf 10330428900450345598996)) (node (lf 136902151184537) (lf 6715398561528040243240) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852564517) (lf 105013292957716) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 101158828245000) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 1135030262339436640) (lf 1098993765584797778) (lf 15100813457)) (node (lf 7315480589) (lf 1008911881324986414) (lf 7315480589) (lf 7315480589)) (node (lf 7449731119) (lf 91265841004582) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 76970377740300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 1098959680724041748) (lf 2617368583)) (node (lf 7315267627) (lf 9150666003643397701648) (lf 7315267627) (lf 7315267627)) (node (lf 1108007568553951382) (lf 1135043458425127032) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 111063492804676) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 119859854393372) (lf 91266444820518) (lf 10805715085)) (node (lf 2007205) (lf 837761893560287260) (lf 2007205) (lf 2007205)) (node (lf 138553297944788) (lf 6980100104) (lf 138553297944788) (lf 138553297944788)) (node (lf 1007711) (lf 129757338239080) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 1116999922454822970) (lf 120953259130928) (lf 14698111123)) (node (lf 2072763) (lf 8043618178033072422952) (lf 2072763) (lf 2072763)) (node (lf 66527500754985) (lf 945860935041040404) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473689) (lf 134148203773960) (lf 3473689) (lf 3473689))) (node (node (lf 1026913085091496068) (lf 9297843639466133225488) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695889) (lf 8265123225404600696878) (lf 1695889) (lf 1695889)) (node (lf 13577380161132323242088) (lf 990896932791222314) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490125) (lf 76970512121868) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2885804043) (lf 878297594512916496) (lf 747687705076613156) (lf 2885804043)) (node (lf 91277957943850287122169870) (lf 7600815246673852039192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 50033349713947) (lf 9298239993616737894484) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018101) (lf 134155384815684) (lf 17249018101) (lf 17249018101))) (node (node (lf 7748434236364146507923) (lf 107215269986344) (lf 990885382684278826) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1080959575597105180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922144) (lf 76972189679628) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958079) (lf 1098955282677071880) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 136352327729219) (lf 8117477220718175928376) (lf 221207)) (node (lf 581699) (lf 9150512894450206359592) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 105014366699556) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 8117234002149041668108) (lf 3309861) (lf 3309861))) (node (node (lf 127005875364007) (lf 7600815242275805528080) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 981890284097585206) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 115461539381296) (lf 7718199347) (lf 7718199347)) (node (lf 3539287) (lf 1062926485121990668) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 6789167512429386874900) (lf 1138823)) (node (lf 31338833158153) (lf 864793392700669968) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158341) (lf 9150593969139103825978) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250566740) (lf 105015306682418) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 79174300680324) (lf 107212584484888) (lf 8707691955289546227748) (lf 79174300680324)) (node (lf 62125695639569) (lf 7822257240352062128152) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956382669815962) (lf 105014366601224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 990902975072010314) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 963865988708352046) (lf 1062947375842476080) (lf 14429642899)) (node (lf 106115288719529) (lf 1008922871206674460) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990851) (lf 122604942589964) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 91262686642184) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627507527822) (lf 1008923977362178134) (lf 1099008059235991620) (lf 8191210140627507527822)) (node (lf 58829979607051) (lf 9297978763947629002798) (lf 58829979607051) (lf 58829979607051)) (node (lf 1135039063399416036) (lf 1004423674189283364) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408183) (lf 9002758782482003574796) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 828743699860488212) (lf 4630618117)) (node (lf 3959775243) (lf 9298086833846011674640) (lf 3959775243) (lf 3959775243)) (node (lf 14832803989) (lf 1008923977160851542) (lf 14832803989) (lf 14832803989)) (node (lf 8121147507) (lf 990893079467360312) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745239183) (lf 95668450738204) (lf 8707854084876131860516) (lf 11745239183)) (node (lf 1466517) (lf 9298113859841822457880) (lf 1466517) (lf 1466517)) (node (lf 8389369941) (lf 6375915528) (lf 8389369941) (lf 8389369941)) (node (lf 17249050845) (lf 1062972121699680338) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805780629) (lf 1080963977066709046) (lf 134148203774000) (lf 10805780629)) (node (lf 67623924949035) (lf 7822203205952626606120) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547813) (lf 1004400583371014164) (lf 16443547813) (lf 16443547813)) (node (lf 3440913) (lf 120952453464072) (lf 3440913) (lf 3440913))) (node (node (lf 319523) (lf 1135039060579942512) (lf 1099008059235991656) (lf 319523)) (node (lf 7315628045) (lf 7822347324439237607470) (lf 7315628045) (lf 7315628045)) (node (lf 16175194319) (lf 105014501376038) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 990868890009862156) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 8117513229723985657876) (lf 11208417415)) (node (lf 3288637453) (lf 783709901133414424) (lf 3288637453) (lf 3288637453)) (node (lf 2040023) (lf 8265123242996786741326) (lf 2040023) (lf 2040023)) (node (lf 9150697582724241866934) (lf 115455096930372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 136352529055772) (lf 8707691956389057855526) (lf 3422724115)) (node (lf 1499191) (lf 963862685005709340) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 129757338238984) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 1099008066416705644) (lf 2105595) (lf 2105595))) (node (node (lf 981886983751221386) (lf 113262785462350) (lf 134148204068912) (lf 981886983751221386)) (node (lf 516155) (lf 9297996775047603634216) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820840) (lf 990873288258060308) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440925) (lf 1062970465587003400) (lf 3440925) (lf 3440925))) (node (node (lf 56628540153895) (lf 837748699420655632) (lf 56628540153895) (lf 56628540153895)) (node (lf 1974497) (lf 8855446057362144362542) (lf 1974497) (lf 1974497)) (node (lf 13577380161132323209264) (lf 1062972119015325738) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3490127) (lf 1062926485121695756) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597722763) (lf 837748700024881168) (lf 765702101170208804) (lf 9597722763)) (node (lf 131403384971431) (lf 9150341748868272947224) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 9298167939321234718810) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 115461539381318) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 963877533915988008) (lf 6789203553321033809962) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 105565330522140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843361) (lf 1004403881369075724) (lf 1843361) (lf 1843361)) (node (lf 8658067569) (lf 828743699054886920) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 963883583041880142) (lf 9003002001051137835064) (lf 778255)) (node (lf 1728707) (lf 9150539916047970631720) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 860288694903832612) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 6125057699778824273932) (lf 3309863) (lf 3309863))) (node (node (lf 8486322021408760414342) (lf 9150341744470226436112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092925651) (lf 1135012671428460598) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 122610311200816) (lf 16443662515) (lf 16443662515)) (node (lf 3490139) (lf 738671705970737172) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3211631) (lf 765693307493105684) (lf 1335435)) (node (lf 57728186064937) (lf 9150422809263519252496) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995510293) (lf 9298276008120105762874) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549875) (lf 1098983324385181746) (lf 16980549875) (lf 16980549875))) (node (node (lf 9664831620) (lf 878297595049787416) (lf 945846087204765732) (lf 9664831620)) (node (lf 11289920815357025861650) (lf 954868684320047128) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 105014769303560) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619436) (lf 1062960575552520266) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7896026202252887867526) (lf 1080959579020197934) (lf 909828284765110320) (lf 7896026202252887867526)) (node (lf 136901614297257) (lf 1008926169741606940) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315726437) (lf 1098983321835044876) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 990883183660941320) (lf 3293443) (lf 3293443))) (node (node (lf 6509830173) (lf 1008926174237950042) (lf 8117513259410799607882) (lf 6509830173)) (node (lf 1053955576127045770) (lf 8264979110216524578862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168868) (lf 1062954526426628132) (lf 138554573168868) (lf 138554573168868)) (node (lf 3277113) (lf 765688907030675468) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 8117396136133673811988) (lf 10000375941)) (node (lf 129204361715851) (lf 9150539902853831098384) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 1080983770222166106) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 122607895380024) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892968591) (lf 107214866432028) (lf 765703199339659302) (lf 13892968591)) (node (lf 16443138197) (lf 9298140881439586730008) (lf 16443138197) (lf 16443138197)) (node (lf 123709890978005) (lf 122609103093768) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980484317) (lf 122610311299164) (lf 16980484317) (lf 16980484317))) (node (node (lf 1269787) (lf 105565599850554) (lf 134148203790384) (lf 1269787)) (node (lf 12550824107) (lf 9297942731852075089960) (lf 12550824107) (lf 12550824107)) (node (lf 7986815079) (lf 81370236354580) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 97861098684424) (lf 3178773) (lf 3178773))) (node (node (lf 1368227) (lf 6420151563962208682000) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 8043735274921919152174) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 105014769352746) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 8707664920497642422284) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 13086515228) (lf 8707854076080038838292) (lf 9739988966106397196292)) (node (lf 1351139265060618252) (lf 981868287690506264) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 2040021) (lf 8265105231896812109908) (lf 2040021) (lf 2040021)) (node (lf 70926621122665) (lf 122610311200836) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 878297596123529256) (lf 1098969576328691750) (lf 10403094675)) (node (lf 30239992635415) (lf 1116985074618007580) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 666609717040283660) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 765688905285599240) (lf 2105535) (lf 2105535))) (node (node (lf 10477894764999764770828) (lf 117660831973462) (lf 101159767932984) (lf 10477894764999764770828)) (node (lf 1564859) (lf 981890283158061096) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860028456) (lf 122605479460884) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359007) (lf 1099008059235991560) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 1008885487810871312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131956429406352) (lf 9298239972726016966702) (lf 131956429406352) (lf 131956429406352)) (node (lf 140753663541484) (lf 122607894986800) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277139) (lf 8117477196528920117260) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476787339) (lf 105562780491792) (lf 8707628904894762926116) (lf 11476787339)) (node (lf 1071961176664260750) (lf 864786796167675928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439131) (lf 9298276029010826690656) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 120952655151174) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295441557) (lf 1080971124227833896) (lf 1062942977796112426) (lf 14295441557)) (node (lf 1515577) (lf 1008908577555300380) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 105012756267020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 1062930883167813640) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 1080977173353726030) (lf 129749620408388) (lf 1319055)) (node (lf 47834057990151) (lf 9298140890235679752232) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 122606552907812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457325) (lf 738667309266403340) (lf 3457325) (lf 3457325))) (node (node (lf 31338833174565) (lf 864786795630805008) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361377491) (lf 9298239977124063477814) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 129757338239024) (lf 16846315699) (lf 16846315699)) (node (lf 3408225) (lf 8117306064141126238228) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p34441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e626b847888eb135c23a444589b21112223c4d9088d0f0e26d83c287e30dcc1f852a389aa13aa273c4d509cd13a626a84e8a3e7137c951436989be47ca0d8c1b106d149c61bb9270a57b0694276524186ea4902923c601248d48ae1ba922aa4470d5c911523586ea48d290bc36f242d48a626f9228a3eb0d8c8fa427d86c609f2141c36305050f2627183c884830704120424583820912121c1c10485123e26f848e87470dd41d1439d86ea0e721cdc37507350bde1b082f685f70d8417d42fd86c20bf2202c37708090d261af834883ef06fc0fb41f3837e07ca0fcc1bf03f1091e0e08246a39301fc8e4440d86ee1032203c377080d07c60df81f0889f138422742f586c20bd217cc36105f10ab60e182ac84930704124439f86ea0e7a1d0c3750741102e1bb840a892f137c24b449389be124a248c4df0921125626f8494a57714d4921526d86ee49b2931c1c124c548161b092048eab135427587ff109e1d541ab814524020594050808901a14ae609792b790021d36420874c84ff07c40fb854704fd4ad623f8196a56700ec1bd52b18f361fb640387ec8f3321043cc52af80aa065a956c5b90bbd4aae30992a986f61ee441b501381ae4382807d00f20254a9e3a28836a54b16442c9851aa547054c8f942798de209e40cb52a1817a02ec013529f895e067c37991bd027e058491d928886f70db41bd529d802a141c04f529b8a1e006c0fa50db85220a4c516440986ee1022807d29b201e108c86d529b8836105c80552998a02027a94bc14502c54a5620d9186a313108c20d9188a5271bf42579289033e20240b1875d8f621d72948c1a702793ffe7ff909f1ff6105485044ef89aa13ba947c5b50b66146a946c36102220bd2945c801107f210441f528989aa067c25784eaa50f4a1c536830516854a1e183830315194a166188c3907c630fa941c3a7076a3f8a940d061232210648d652758db21b8436050e186da00ec07b924f06f510263008408a1bf49d45535013a026438420c90dea4ff35a475d84191cdd49f689b903508324532204c0ed081149ee25c84ab164949e6381922124d6146a93bc17b030a04f293acb6506022fd2939c183032204f2938c0e3081549be27084dd08d549b626f84e1080949ae2a485470de10a760dd829ca1630ddc07184089fff42c47fe84111ffd42c620f8419216148863819220a4d30ddc20452678a8201342ad80630f7b206c397c7fb0e5d1e063de8780a4cb029413852638afa021c123428186c60a02930c5230ab5496e2e085bd0a350da63888368a4b3496492d8fd3074e3faa92dd25924b60e947eb525f8a460dea92ec1bd044a0be40fc525b875649667f08fdf07623f4292bc221040e3e4a92acf231e7608247ad5253875a0ea48c747b98ff61ee23a2c7fb0e8949461838612a49f1eec3a3c7af0e8d3d467a88421082a3d4a7a8cf5108363d62926c5a906b60a3c052826ea49716a42c585d489db135437f84eca49348dc38086f08f1b211c3c6524781da1032171c35905c5491639487b4a487010404f524180fa0e7291fc8570f0148f626a84ed02c248ee3ff9239909e1d5291bc6850d06146a0e7c5750b89027e0de81ce8137026c007809e83eb06fc0fa523580fa0e7a919c35d0e160c6c1b4523186ba0da2917c14708ed48b62d481d304e148ae03e83a0a4531a2c1fc8492a44f15c42cc4805900e2012912c03f01ba009a911c68102960cea910c5b30de1487e0d88368a43b02dc0d680d0a437108c06b80f8a43314940e352178a8a014c1c3521580c2484e3b5872990921ca2908c04d0242018a907c1b50ed2071a906c6890de1482e3f288570e91482638b87b2a40f1afc2cd471d8e3a20d430a52058caa047417c52038836036407c5201833e05e4275875f10ae1ff28ffc0f923fb1db43a1c8210e851d8623b81790fe6213c3b051fb820e18ec098866723f31d444038842a3ef05fc0be82810dce0bea8fac5b9050147ce3438492a3e347c412c82571dd947c676d825b1e2547ae03d80948e430dd42be8087073d1c6e29087290e5e1c6c39088331036184c27e855a81bf0b3c1609044800b001400191ea81bb037c06e8196a3d31e344238830a3cb150c8f4855b0ee747943b951ef86c609fa8f6c4e30b860f228f5c5e705391de6088831302791c9639287788f871fec3e147bd90ae208a38bc7170f7947a600280010a8607728f3c7bd23cb211c40a51e38eb21f3641587cca3c30eac89851df8226065a3d0c7250f411f7e38e87de800f001c00091dd8a820e1240bc55b0f7f1c6c40b478f8e361efa3bac77510921e3a8edc031005e421a13dc36304f5476616690268eff1dfc4158758a3af211c3b947398a86156a2cfc803023720ac39c4117822e046c013459b8b3e140c2cd51d58232045401351d3821e0434013417582ea05c433f833d0d4647463d188571095473e8e68f9904ba43ca8e6c25904ae092c7d351cb9ef6424412a9072a39306fc13a8240a38f42f4849825b1f1545be12e82591f7945868b09165075245ba8b0c3ad076645828e2c6dd0db60dd41e451c3a38645c41da9160a3870ebc1d491688c1f1484330860ea38306fc00d850f03f146fe4b58881051e243a8dec6df0dba46ee02a8057032d3bc68dc8ef1005600bc7b04ef1a3723bc401a8ed8a37300b401980391db5) (ReplayFast.packedGroup 6 0x1b6c9184b2586a231fc1a58c170cfe2c940a28233067a0f6c3d18c7b1096162c37b937d0d454ede1ae93af149606b405b91ef04f61b6c91893b5861e09fc9d9c00d2763005c04e53af8182026a9d6c32302794eae37f858b0cfa127435153a984a235ba9b6c10b26d94e9e03d93a58ae609129d1c7a306794e860a28681093e4e7e19e939da6d20592997c19d0dee02349975399811a4e629cdc0a7273306749cbd221272b167c06453538dfe06949a941ed817a07b41405393834a4c64065526589aa041c93284eea723012c0ef538f84f6063417e538d8af6091a9c5d2cf017e170c93183c8a71305bc19e5387833e48829c2c67d0d454e0e14785d4a7031d443cd5305a60a05a29bfc58910a54df625884bd16494dee1e093798faa200a9bbd2a326eb4b143505373814e02945dd5371881a10f20bac23502e94b2637c92c8a6df4a8414052c786ee0dd4248524d846a4934963833ca6db190c1714c138cfe19f4609535f862e48c436c86db26bd4dae3ae8164a6d31d6c3d552c78f4a1e0a429c1450cfe214c0b252018b160a5437c92bd258e200c3669200a6cf1d743505365828e11d29b1c18709294d863df880ca6bf0784140818d05f54b3e05f92cea6bb156c3df87b4a6b74b1495153598fd22002969d2d307814d5e07a8160a6ab029c064531ba6360dea9a9c5a726a3029c417532f8b124cba3f2c7e50ffa13ba9a7c0f1025d21362d4884d0f0217529a6c1d1045d4d2e0828130a69317d485853478fe61f4a9a2c1310e6f1cdc06553378b5202943fe8803247e046c414924d266e03229a1cfb71f5e0e947d95341875244d2326c64d0de14cfe1c5933d8b5e0f022fdc5fb0de14cee2d7826ea673071c9999260a66f09542ea53358ab64cce3df876aa6634cc41d983ad22594cc689883a922814cbe05285a9105d4b4e96980c8a65b1c8c3fe84e8a657051433f833ca65315cc12151df89c2477a993c23506794c96388832aa647201427352b789de4adc09852c78dfe4b1c95e532184f60a042de82468e6f1d3439b531f828a059491c87ff09d14c760e3931b8ee21eea98cc59f09dd4c5e91f8732a62b069c9859313831a04f2988c681071611da987c693092d0cae0d4832b24614b6e0cf829501164af496d880302e2046c064530d892e12541fa84d0a617069c068530982220be2983c03f012d0aae346814d05560d22978c5890dee12f40a3867d07161a8c9788476a60b1d5c3a6812e90a71a8c3aec75d10a5031610080c4a60705943ac80c8a60309141a452ff8df212c42c792c8a5fb041c09852fb8b4e0f0297cc67d08ed4bc63d78850a5b7067c978484fa5ba1752411c67f109e16a411a8823247e1e8c96d826e82eb19fc3518175109648fc13745d982aa1a4c24a45d38bb21b1c2e952f7833e4a8a97ac80509dd4bce05b91eea5e34af491d8164a5df20143c452ed816e4b42975c14502c94ba603e809ca5cf0594972d23b25454b8e3ad8164a5c31a1c24a52dfa4721d2a96ed2d509dd4b6e0b8833ca5b3167495652d78b4e175a96ac80510594b4e3e88732a5a316e48f752cf8b8647ba138c5af04e11cf6065873d0bad1d6608d87588fbf1f7c3db52cd8cfa11d2965c7e908894b2695192c78d464b1641087fea587083c84752c186ba06c295fc7b90ec949e640787fca4cb1c8c3fe525f8e3e1d9292ec1a92461494e0bc8812905f03242ea873d8e7a20ba925c52d255513fe40f84fea47b19f441a522f814e032a916d0870a5a424a910c6f9243f12d4951521b882e409a90ccfb922aa09548785201905217528fbc5b904f9477619e90df8f5a20223aac19f0ea921760df927890b714b4907427986c609e242cd25d03e9215e26a920084ff06fc13f4855833e48f2275c6fd09d5213e37b924a909b0a349164849875e494a423c03124bd1a16342922090830d6c932483ba50e437a41ac4d7245d20ae0c091f6900f1c3490f47fb86de47723fbc1b524311ec601d921a84df0d6c137439986e20e621c0c36f07010e1e1b7838685cb0d6417241df836e077a0edc1b703b507760db81dc84e30d6c138426b86b609aa173c35905cd09ce1ad827284db0d6c13641c7836a071a14fc1bb053d0fbe1b983ee87070dbc1c1438586de0e121f5c37307d50fce1b983f287db0dcc1f6447389ae11ca23bc4d708ed0f0626d83c08ec71ec43b147ad8f621eb23cec7b10f391cf63d8873c82f3201c0bc475b900e1d6a3e7c8070f9d1f5e40387d68f5f201c3fb473b900e1cea3a8c8070ea1002e3d7800a8ee31ebc3b847318f5e1cc23c9c7af0f251c7e3fd871e8fc31fec3f04829905620a23eac82b0fa91e1e41587868fc721043f147e990821fa2410c84f10991fce42787f28f97213c3e547a5909e1e923bec84f0ef9203e42b880e8e47215c39147f190ae1fc23f2c8570fc91f4642b87d08f47215c3d1479590ae1e5240fc82110691e7e410879e8f8f20ec3e3478b90761e2a2d8c8490b61202e423880a8e2b211c38a47db908e1f6a36ac8590da9204e42e86d49023216c36a480f90aa1b522d8c81f0b6113fe40784fe901b203427f480b901613fa3b3c81309fd1d9640884fe82f31d940bc47638ece05e23afc76302f11c8e3af817880171c8c005471f8e3e002a38cc71900151c5638a800a86730d5c19c433b86ae0cea19ec3570679)) (q (ReplayFast.packedGroup 6 0x12d40b2477b820e18ec22242ef8f321e9a0d8c1b105de0f6c1a88a6b27a106c617783db243a01ec9f0835d0ef61e5c19181b117020d2c12385030ae6490c8b847978ef60bbc1ed93e114d61e5c5c04a6b816e487403d93ef27c20d7494f479786a248740d690df07b60bbc3bd80b700f64fbc0e893e118f631f456086f518fe0c3c5fd93db0f2e1df41a5807b046602241238a6b04be0854130477b85de06b486f80b7243a01ec9f7827727c208cc1a8835d0ef60c8c91881b10dba0d2c59282470a16140c289857324864eac9bf81ed22e22d4457d8b8494d7140c2b98ad28ef702dc90e807b27de4f843bd8ac90dee29ac63f4afb8cfe0d5c37b8adb168a2dac995863d15f54f8e3d286d498ff0bbc0d690df243a01ec9f0808906ba06c41a58b25048e140c9218c7f15b62d440cd93cf897a214a63fc30727e12b263bd82ef27c2487403d81ad21be0d441ae8ac9036231fc5c2834b060e0a4c1238573224d1dee17780b7243a01ec9f793e106a20d743bd8ac3253f06c4535c34b061e4faa3bdc2ef04664874044835d14d64fb418781b106960a4c12f8a6115324f3c3bd51bd8696091a535c6f705de06b405b921d00f64fbc13b93e10466437c1ae8a7714e606c41a5830f14aa498c5358a6907920d5c33f932b0c7a29bc57dc7a509b64fe2569d243158d0bbe1778ac9861e4fb2563d1551eb6084c85c42ef835a437c17783db016e487403d93ef27c20704044835124621b741a582470a16144c5698ac714f24dfc5648ae10b162b7253cca790b1629d2564d1bd027e003437993e301e203fc94f8855096a2de2563cad3243a070403d93e1035a02dc9f792310696091c285851321be0f6c28192430dba1bcc1778277046602241a893f1158e4dfc00681ed237a4f8c09f80f11592067c0af923b09dd2b26564858b165a0c0c57d4ac996520c0c57c4ac7958e162c9f38a62958f2b24563855505263ce49fbc217211d4f9e0cf92210b161ff49e78a9a95a7487403d93e10696091c28192430ae62b4c8b8d17127e12b4e569819f035a0d2c91886f321be0bbc9f0921d01120d449f38a7914d64fce25a8852a7cf487403d93e1035a02dc9f792310696091c28585130dba4f9c9bf539d8a620dea9bfc35d244a4e740fb4ad9a58a1a9a569d21d00f64f840d692310696091c86f83db0a06490c2b992630dae1bcc17784d504660d449fb937f22e22b845678add06ae19fc56c882527564fcc569865d27f3169c36a53f3835a4f841ed8add24621bcc9d585cf0b4e2b4a9d5c34b24c602dc90e807b27de09dc1e4539d82224eb256cc67f0f4a208419e86a3275604fc24c849515b14dfe0609179224e425c10a8f45005e1fdc9098066a1bf0c9457ac70b24610bbe1ed8af505de068c90e807b27c208cc044939d0696091c28185732486437c9f9937ea7ef2ca456f93f385264fa6848915504363cea9cec58f05dd4dfe5948c1b096a4cac0a2939ca2e345c410f8211217145c6848821922a9437e37c8b5515be4dfc5c34af585de1be40d181ad016e487403d93ef04ee4f8411981c106a20f6c57a92310db20d2c93182470ac2142c28185130ae6490c9f481ed23aa00a427787fd0ffe200c3d188211052437c18393bb0962162496486a70d9a19842e750df8df213bc3ff88210ffa1e8c9f893bb0962162486f917122d2425c96486a70aa215341b8885b036a19e440553f1a7e24fcc84a821322494fce110821b21094fc67978f43042a3c2257ac3db05de1be40d180b7243a01ec9f781d127c208cc04482ff061e4bd41a58af4a5eb068c60f4b41a5ea1e6a57ac6f915ea2d045668b4726ff12c49bf50df8df212c49f846d19002200c41f88290da2199a57ad0df0aaa4fcc57a84b10b124fd633f92c8a7e71be425a93f1a54620043ff883f1042199c36585890d45437e37c8af917ce12d49958b1da1be4a8a368c6d10b9d0bbe58e82ee983f13bc9ed8c118f3a202258ec351035a1bcc37f86fd24620c941ed8c8085df068c0d680b7243a01ec9f7827727c208cc044835106ba4fb4919830f03da48c436c86d70dba0d2c93182470a06144c921922505de0be490282d50206061430284ef100220fc60f8c11163a1d5424c849516412c7657093f1163930465ab8c1127e30c1c9e14c1f965a307c259875485df068c14d82ef032e04fc27787fd0ffe1e8c91c8339160612cc0b251d5a3aa009c15182f8a7df0d2c99053eda7c2487403d80b706964c849f5c2470a164fa60fb93e7801a0272912c07b038248929f2c07b01394f8619093e124394f8e8e993aca7c301ec04e804104614f7e0cf8147093e4b9a9d0c19f27414ade18292b6a3bb19fc0a291dca7bb05140cf92210cfe47729edc305020a18f417253d9a7b2097412d908ea7b33ee412c8f86a7af4f5c7d682591ef94f5e12e825b21094f567e58257212d4f4e85c915504ae3fba9e8c58d0b1e31f29e7c1450cfe4e8a9b2c67d26c94f3693181c1092e020c0a782470a26009a96bc55525ad4f2e08e844ea793127453253c78cfa4b229e2c1a302614f0e31d8662a56f041495b53c1a4b221248c083b523454efe07580e7032d4ef633f92fea7772d4c5c4932b15b92c8625884b309362c829dcc25b216d4ede1e78720963712c425984ab16354ade37e8c1783464ada592c0b7035a2c949db91ef0642) (ReplayFast.packedGroup 6 0x203601e85410bce06ec1b6804d04365114a1f871710160dec1c2841d082e0ef41c68ec11d663a7c23d94228b0f514c2a085e703760db41af836106c6161c64b804d101a07ec0f881f3002e142c1248d6d0ace0e9c3b28d870f864b4c1cf480d8a8206ec1b683a71b0e510c6b685671caa1d922c3c5e706be0d841b18cbb03f6086c0f881f3101a005c28585670492327a070c6e501c2366470b803d01da50d475681fb287103861b680e11b02382c74481b5007a03b4a1a8e7703f6179420b81c70ed21dbc3b687b9103e211c30a940b0b0e202a070d42b01da50d40fd80e11b3e3acc01e9439882e4afe98d81c681c350d40fd80ed0a820db41af836106c632ec6c685e5082e50e40fc850b0a1a0ab400e80e10492348c6b6803b0372159c95f837aa8730db41af836106c6011c00b8019055a325c288884704921ecc6b681b9287150d61af836106c607c40f98019286932ee01e81b50a820db40e3885b0ede1dac3dc87bf06f650042ac86090b06202a372c35f06c20d8c3729459285632ec00c82ad0a1a17dc0f98e6d1d1e33646d28ed503f600c4a234cbba85632eca2d54618ed61efc2ac945f8b9a37826b0c04d0252018a65dc35f06c20d8c0fc850d055a03840f881fb01da358465d8d811cee517c6a14d619b3e3acc6b0945f807a1fdca2ec419263532ee1af836106c607e428682ad01c214ec0f881fb01da32ec6c68d23083200ec1bd87b50f7e15642e68d6e997700f43fb8e4f197550ae1b083631c0a382c6b98e1b007a50ac0f881fb0fee07ec2a0876b0f7e15642e68ddaa85750ac285835f06c6005c12482531b8150ae1af836106c607e400b82532855516e73682b91c09516676882b91c2d515e3dc837a8dcb1b94a29545580f60922a29cd991d9609646fc54518a1614ec91a92d3877a0e12372c6e525a632bc6698cbb874e32eca218253193d513ea208ddc901b0e9c01e836d281606ec40687670f1e1dc4a2681fb0fed51361b0836303e207cc02380170a1632d465d839f077a1feaa05c54119694b4e64b86e583760d7c1b083630dca07ec10d81f103e635ec6c08da51b3e011c00b850b0a1a14ec1b682491ada159c1d38d87073e0ef43fd878f25a62032372d40b0dca39249a4cd811d124d241d38e70a693510c1298dca8dcb1b946bd8d9f074e361c2a0836f0376510c6b685671caa1d942f092d38bde36341b0836307620ed46c98ce3085e11ec03e840b0742006428581f89cab510c6b6856700621504026836f03761f0c39787b90ff60e1c031837b077a10fc090840f0762508c6c9847b09e2363423585ef0cb2202c40a94009c9f00c41da83a725a51b962a0804d06de06ec37286ef0326062401793491cce1fdc12987690ede1dac6e287170e5e1efca21838700c215641e48e4f087e03042e3856510160f7c2f085ef08b613c472a8495080950fe017943ea69300bc2a0804d06de4d2442387b30f761ed438b87310f7e1fec03180610ab2156c0d080a72897023c37d858d0b4e512614a882ea69300bc9a49447876a0e9c3fb92d38a8201343b4876f0ed61c5c39787bf0ff6018c03085590342029c2e685c925a54d26207802f0a820134a228717070e10fc3fb876f0ed61cbc3df80630ab6048432c846b09e23b0420f84111ac24d247595445805e1da43fb544386be0d8c2be8087049151062e68558a8170d7c1b18e6d1b4a3b541298dd9076a0e9c68f8ea500fa502aa1fc7bb0ee21fdaa1ed2691d7150ee01787f6a87315041b7871710161fec2b58567077a0e7c74f54378ace202aa1ac50d055950ce1de8561071a48d465d54318a4a4cd43fb542fa426018aa16c4db016205e2a15c2411b8147f606b91fca85317bc40554278e3e1dbaa12c039025247f2a11c36106c60e6c1ce94218a16507e00b81f8a83b15c4915541b8a820e02a0cc47b2455505e278846aa82b1af41a9541388460dea9ffc69506a536ee3b6881f0c2136a61b0836306ba35ae5c7830514fd327664e8d6b1b5232746b58db7281e4ffa6dcc35f06ba0d4a076c35f06c203b430082ac9b5715c42ca4da99b52092c6d54dad989634a61828bf2993b32741668d2899d30b3c33a4c9d81e233a46db8da9058236b40c7835f03020d8c1ae8c9d027a04a454a823514fd36de1af8363281133a61608dad06be1b7c375836306ba33a41678dbb1b6e19d43308c09176608d46d4940f1b72096c6d554118252499aa07c35f06c64ca2928c5e701ae503c14e87910f1a1d14418925101ed503e1808303254f03dc9538612a81b13c4268540b8afa0922a04c07b048147f607b91fd0fed501e2a0804d070d501601c940381ee47f40e354018a8249829ffcdb904ba33a29fec5e70c254ac69588446a70716a49c153fb86ae19fc40753f9838206fc13e53ef8e1e0caa9f6c3e3071612848cf45ff8e12177a2fdc5ff0bf54fae33f86a2a7cf02340ce8164a7c31874315925aa67b02c499e53b58db21b9c2ef53758c76041c22352218df2067c9ba9220a6f70694053937b09dd4eae01782170a5e4dfe0319213038d4dde0d19355825e1d3440084eea53f05543498492a2e31be49bb4c7f816602d40134b25828a19fc19d4afb8df212749514af5834a4d52569c64302160b92564c32d15e929ae11a932a836306b41ae80b7243a06c48f7827b0db648c419093b48f2f))) (q (q (ReplayFast.packedGroup 6 0x3040618d13013201f41d38e9a996b1fac6e98ccd006214d46528e7d03f632d47418ccd266b0134969d3af00c13ab6285859c9cfb1fac6e98cc7196a06e47418ccd009a00c41b6836106c61c9c39887bb06f639f49d881f89cfb103c38b850d0a7651441c283871d360e341c7843f10161c541f280d324d23ab265accb51bf1331e6fc8041196b09346894ca586c20d8c0f8800d013d1faea218e9b281e0e9c76547d586be0d841b183818486508412041098212398429682cf1da10426291852101c30b3c7364007800e038429285231af5038673085311b31001e64e80e1000e0424a078dd3049637e2084cc9d000e038436f86eb021219641c086750c4a1f5465287d506c20d8c3f5853b2889327e28585948fab086410d8ca8870332741c0865906c20d8c19481f30a761f543f5821b0ce233623f5c03d26711f567368caf0c4a086c65243818cb21b7c1b086eb06c6181433a832903e614ec1c08caf04364cd4a1d4381807a327c99c4109993a001c0da80e1021239f41b6803d193e071c3b4876f0ed61c5c39787b90f7e0e04423840f0846107420b8cb5198e49842ac86091016168c969804d19a60e141c38061071a029c3bd83c10faa1faa969c2c31a85331e1b083630a7615040f981f91a860c9c0068019020132d601e836106c632d429d854103f238a46a1800d008e00649d58121020132d693086611c5238d40268cd3070e048421f94168703001c64f940b007a071c3b587bf0ede1ee43b4871706da18140da8193030232d465d837b0ab21824406840f084610742e3880b1922331ca30843f07020ef4a1980d109e20f7a64fc36106c607ec10d81f103e6003400b850b06be0d8c1248c9f04a202746454e7da81e37141258de09cef171c2cc4109993a001c070836106c604242078e77007a0dec3dd8771038e07ec10d81f30a02142c66c862f0b3939de736862f194a086c6574ca59c921504652876b0f7e15642e3859a994b071c0178cae8213327400380e1194a042440e8771038e00f401c8e6d05a234f2652c36106c60d740fd8219043607cca1a8ca919b214042868caf194a0b2c19886331922048435c80d7198e107c8704109821239242a08559193a038473685c70d76360629986330a221652084cc9d000e038401e81c70ede1ee41bd81091d1e36041688d429b0314cc20c841f1cee39f42fa942882133274003803d01c2071c3b787b906f61da438b836d036a0d841b18541197615642e38d810832107c96982ff0212011c02681f919b2331c280850b0d721652084c6fb070a0e1c2d3863b2786210c3f687d7088a05cc08483c1071e1c7a969c5c7193a03841b08363269251126c0cc9d01c2001c65d8541007a071c3b7872f0ed21c5c2c08d8119224b4c1658cd8a69314042858598a5a73364a238cc7074a08c4a264d818df601346698061070a0e1c09081a10b4e36046d490b1820e4f0c6c3d1f9025d360614793830f022102003c0e106c20d746bd8d991b020db49699423000e361c3e287170e621ecca1f8d232692369416594471aee364c64b8031108e088c25584112802334c6c683050bea42c42298bf0a693348c6c0942b2692325c090803119a6088c09c8d76a857348c6c081fb28021984a294d8781c235ec9698d992846001c6c0854106c60d74a2d8d23007650fc3dd87311b0e364c20f942b03f6156464b8d6f009a01841478ba89b0f03846bd92d31b32508c0038d810a820d841b18d871b4a14cc35c86330a1a14440f9859503f6518e2e385589b0f516c6918d7b25a63664a118d810a82108c6c38d77192e01341c3843f28560c9ca0b542b86c20d8c0f993490a1a0484a15545b81c235ec9698d992846001c6c0945b1b26518c6bb94471b4a1984a008223192d518e6c08d990a82325c0268387087e518609c9416a8b7508c1688da5083a361ca29c2c31aed361e1ae86611865001e6c08d99102a206c38b87b9287e348ca298d9305a2369420e837b006e001c1d28ce3077a361ca2cc5712469514e6cc881b0f7250fc691881528a63694a23c533288d514e6c0854106da514c4238c96a8a71c5c1b684171b1a03b46b981bb0bce202c6c0836106c6514c0fc850d216249c421f847b07020e346c354538ac2011c00b8385077a0e341cf8d86a88f0d841b182cb0d7218cc2869445846207caa1fc03b06f61064211841f1b1a36946c985f5287314cca14c6b90c65508e6c0942903f6508c64b542b86be0d8487080d301ae0ab46b95429881e50d49a48d73024203fc8098d22a8471504026840f06da211c3d98717070a0ef43da87bf0f761cc401880610ab203042e3845b07bd4d261b0835d10760cc46bb52d39b0236641b083630cb211a49698329192e07c40f994350062003400b80190a1614346b99349081e18a41bd8da50f6e179c40f8612a6930d7c1b182491ada06ec026854106da4d243d98717070a0e1c1de843f073e49a46c38d8d0ad650a29a4c36d108e4d243388da4a693108c0808d22a5a719646c08d990dbe1bac6bb8675192e00c4111926702520b446914eb388f6101272ac423202532ee01e8cbb038d334e0268062901b33643308ca88dcb00e4094821726fd161e061806081c303847248e611af6399c2a08caf043600bca3081c681c31b94070934928a6161c6cf880d19a532ee3b587bf2801) (ReplayFast.packedGroup 6 0x1da43b7876d0f1a1d1440f829d053e1ec407b86150c260b641708335033612f437a81650cce20fc3ab4cd9849634ba663c5311a8529a6534800706be0d741d38cd917ca0b641628cc71c812f961af836106c62f9411a8b9099b30d7c1ae8cc71c3529a65348cd904a63a7a534cd2314d2386c003836106c637f41338b91058a0b647204a698d7629a2671c0db19c5348e16283b11a46001c1b083631c2238d416c8b9104ce37d2691c6bd2819338e2f783f0902750b44094c919b6e3712534c5330ae216723c9c2671a5d0c2614f87930ecd01760388d7b00ba35dc6b9830906be0d7416182c51a460d4c6d285e70a5a00ec34a804fa5521852005c1b700de013c005430985860b1469184231b4901766718a691b721a541848d8d00ba0b443128d9880bb01742078d73000e0b6417f8da505aa14b42f38611007e038c41c81010f420484185820b192d0c2620b84111b4a1af46c9405d9ae6001c16c805d024236a41b0835d06be2f8c6db82351ad901766b98007192e3244025820b06124ebc02e4309800e0b64396879f0611367e28185110c6536662078d230832108c20f8d8d1b4a364c35e85f51ae6001c16c82ff03a20d841b186330a0636646e5820d1ada35bc1148267165d29a653485290a5a367c66c8da49a1311b41f84cd986be0d74663c6bb06a529a66b9800705b20d841ae8beb1ae629a469184391b4a331c2168d8c998f179c00382d906c20d7406d829d0f221e343f0883107e2185421b8af70952364a534c0f11ae6001c16c82ff03a2063c0c083611ade325c09e8227040a04a45344c8383b613f414e433ba8ae1e42038c071056a338c19d835f06c20ab423bc011003a027219dc33b056e348a19dc0f10a22372c6b6800703a2063c0c08363055e35dc6b7820504ce325c09e82270252299a116c12921c101c603885310a5e331a038c0ed000e0adc23b803d19b2026c6848cdd083201c468f82b31c1633d2038c477056e08b466c809b19ba03b4684841901b2320c01e85e51cfa071c038876f0eda1d1440f80f701f2184c0cd833a9cfb001c738c1fd19d938a601e8e29038d3986008801d012d38a671480069c63012c100937e99b311dc01e82b701da001c1af835d19b207fc7188d4f0572359c20b85e5038e39263b6881f27fe1852718c00719b207fc23b803d01da071c3b787b9282638c420c82b91d7138c6003803d1c150cee30280ed05360d7c1b0835d060a2f8c5f58145087a12640b287530f460cec59285e30c29336623b82b7045a3924060803d01da356c7188cd908464afa66cc2b3018203b40038eb91cc23362718c0071c6232a4730c4191cc101c603881c69cc3012c4064e49800e07f41578ddc88ef08b4730435583fa3782038c5e5083603641b98007036e0d543b4876f0eda1f6c3a2881f07de0fc490180f70c26185431d81070cfa12a40a3819b0dea199c8fd884300961ebc0bc871500e211da714c1fd03fe3772705c1ff257d372e1af836328a9330620b8e30845b0adc1164cb58cc2184a116ccb5007a001c10181c501da33046a78d43082e359c15987f71a721dac3df80070a8607440c7818106c20d7409e822d250e49826a1c03d000e344e101931b0fed330665a803d000e080c3fb876f0f72504c01e800704061fdc076945d1d720acc7188cc100961b9265ac007040632d43fb8039056e34f265accb5195d331e15c8e6c996b1da48eb8cf9000e150c101804b03ba32d47338cc719ff3714666c2671bc1331e1af83630ae6515265ac0070406150c3b587bf196a517c2ab4cb5838a001c0e8818f03020d841ae8cb51cda0afc159822d027a4a1c7114cb58cc20abc7114ca5850e2ec264ec5410ab1324601e8031192d2036018837b248a0182070c03d257d001e64e80e1000d1fae21592688c131f0c3b24587828a4a4a084c22300621eec3da87310f7e018c182926081c31fac0848c9103f608942c38e49195e038440d872f1bc2388c666802d059a34f2070ce490a82089471181fb0212156c33080e08b0f324411281fb0c1220340188ca51c524cd42c34ca58c123244112880d194a00c41b681fb0faa0d7c1b08363196a33346e581b9198e018c03380470182030c0fc8cff0a1a14ec04c82cf003a01f474782ad1ce21984705856b24c2179c9b04cc78252331a666c6df0dd60134669806119d204841b1835d050e36a45d94cb58062379c6698129059a34ba652c1c91921161e7148ddd19ea01342c34c9186c20d8c0f8800d19492036167836106c633644068c91001a07240f84c91996a502c65281fb24c2206c3dc837b0846324265ac03b19230b346484ca586c20d8c94c81f28c131cc440e8609006200eca058c91058e32a4169880d24c2087c65046098faa32d465281fb044a0b3c39887bb06f618247478423198f0b346a146098e621eec1bd8609081e2074393871706da1504a0085590cc220342e38dd91c0201340dc85cd070e333421f8d130b3215ac03a851110161c541f280d32879182640e836d1c8a38a46e18cc70a8250040dc85590c12171c3b38dd38ac21662689c5412802156433085c7244e3a9265ac36106c632d2666ced51d121984a004cc79c8238a42a0944e8fd704247308e7d06c20d8c3f58cb58a02072c0f947eb996a3b2c3f58dd31d0633340268031194a07ec0308df9198e)) (q (ReplayFast.packedGroup 6 0x1fe46c68eb100a2036406d8d5f057e3862028c37b0f660e4c74387f909c23634758837309be138c0288c51130a3174055837f0e2a01ac26f84e118ba297c08384e318a2068c64484d30ec61f6493286c7071e0f02035c4df09c601ac0398d351a2d01461bd87b31d0e1fe46c68eb1131201442378db880a3297c1c981a30ff21374270812108d619c471f8d8d1d623224269805108da0efc27487fd19a20494391405194be068c3ed87170ff2363475883731912134c74e8df51baa06e4055837d07de13f41c383e70bd601443b043e78ff2138424e862518c50df61b983e706f9262652f84e10ff21374090846b0ce2138c36e8183246230821c9c7f909ba13846c68eb106e6137c2718c6518be314c4c483e907ce3a1c1bec4df09c60dfc1be8715101601a41c9856107463a723fcc4dd09be39946db8e9d074a3afc2648e651b6e3a741d28ebf1da614b426e84df081e10a475885e508ea39946688ed30062103c29692a88f5b4a2c33344759b961852005c5e70e8e14b41b687b101ae1854309819b028e352414f829d095211d408287f50ff21e643d6876327b6002c995475f89ba138426984df09c631cc62b810b0ef602ac3f4875e9c93179c30a4e41886e49ba6e7c30723f5297e6e78e9d14be0e9c7324e3b885a359a71ac04b0e2938a61698d9c8e3b1c743db4e1b8a023ab252fca5f1d9e386c6b68ebe9c3f386c75f4d9989ba137c6cc4e1b9b9e3a741d28e6494bf118452f4e178d72137426f843b098d384635f84cc9c17138426f84e3073a0e6c00e85110819373e26f84e31b9e490468b4df589be138c043857d0745376635e84ca9b9f373c6bb8ece9b9f0ed47324aaf8d7a133252fc4df14be13745578dcb8d2a1332557caaf1d9e39946db83a71d3902be36392a2815702ac0578714957f20fc3334aaf89be138c6bb8e9d1b962afc1c58aae9b971afc52f4d35a4823a7255dc4e109be356a530c2c50d81297e75f8a6109be126c2598a5e94c3137426f8a61094e2aea561cd3515862aec25a8abe9587127c2548ac29b8702c499d4dc189be13742644db99d3a36de26f84e3248235dc68b83b51d9d175e96a85d69b271eec3988d9319a536a613381dc9b4b207c40c4d219a42345a6ccc6b9098d359e27084df1acd36362fa926c9acf038c2034d5b86ee491a690cd211ab633dc1608ce7042a33c26adc21f19e134866c685231ab61eec3da87710f7e359c6908cf705823662690c6611a420b3c6ccc1c719cd364e3da87bf0f761cc43d987170a821d5c026855900c2169c14a81a126a1363601e803b19ce0b346704d5b9aee356c6888d6d081e10dc1bd803b19c135de26f84e31ae715c41cd4d6d89ba137c35f84c69acf50046814d5b874a0ecc6834d558df21a9a002c52d106220dc3c687b9000a0dea6a7d331268535262f6867f053d0cbe0d4832f2461350e0df81bd045134e626a84ad0c1a13ac94586629a6b297c9e48a609a571c0c9064d23863a0bea3f5d3bf0fd5344e110944099ff014c0ee4cf5867e498a66ec687091d33662b9859c999b0d3c1234cc78ae61662645c571073d320e2be83a097cb048423547938442424a3bac135032d1d5e2a0804d07090cd62a0855a846f19549e541db806a00bc77341d788f649c20eac1db03aa01740eb8237047314c471442378a6200f4207931a83af01740ea840f00e2075c6798cdd0f26179c0038e710471075e02e81db03aa103c0388335046e0b146db875703ae37623abc0070bce08e41aac1fd040637e219accc71ab5076e0ea840f00ba01c40038e0519f234f40ed82d91c46001c1628e6d0bce0d5411c41db800e0d5401c80d7000e1d5c0ed41d580ba01c400381d51c0a33e469e8db70072035c6e283350eea33340ed4a698a5e179c0e3829d0f1a1da23bac355000d076e5348769038e13ec27c829d0eea076a534d1d70f1a320a19ac05d066a33e40388e05000e0b647118a69058a39b2534cdb71b8a108472d835f06ba0d4c35f82531ccd1d5e6db8cfe866b33e419a836306ba2ea219acdb71b8a33340034239807214bc19a81c683ab01740388007007a14c40ea8cf319ba035c3ab823919e91d5e3ab84230f251d5e3ab8793858a347a3abc07119e614c401e80070bce0cd473881c684730b640ff81c70ed2475c3c6829d09fa077c0258c8a83ab0d7c1ae81d5047234d420f84231c22505470f423983aa08e43ab8d5b084608e43c98ed1000e07441b08363058a37e41338e3b04520b645974793800e07f40ff8e01058a37723abc0070406150c53487931aaa1d5c69c8be5058a359a5f2c531007a0db400381b70bce105c0e38d4f0ed2202c2b0856b283235223abc0070a86080c298803d05b2071c3b491d70f1a077c004829d0bce1d5a3c9c0070a86080c298803d083a359c1628d3905b2071c3b491d70f26076a534c41f08461d5e1af835d06a61d5c35e86bb04a63b023abc35d06be0d4c76386bf04a63b5211ccdb706be0d74695841f0846373ca0a8dd883ab07546db8dc10a6200f400382391b860b146ec85e7066a071c0fe8dbe866b0d7c1ae8e488473001c1b0835d05b22faa0eac1d5046f331c70b41d58a6200f40038d1319b2075453481d7849638020eac0d70a6200f41b68007036e0d7c1b185e7066a071c5f281d503ae074c5cd82370472497a19ac5e701ae) (q (ReplayFast.packedGroup 6 0xace65c86dd0dd20714292821b0b9639ec1598e910cb6197c6818d371c5a19d4118866116ed197e2f2802f19d2106c0e394030eda048440f86130cb249ba32dccb9005e149429f840f0b9639ec1b98cb90ede1ee44238e4c856726242e58e7b0566106472642b399d2172c73d8cb9005e086c2929425056638348fe81c702461da43c687db07dd0ace65c821b19d250941598e2c8b97172c6318e908b97138426f8377248e38346a985cb084639322e5ccb9043650ec3b6881f005e33a4534876b0f7e1da43c685e70a4a321c02384d30c2618548fe865f0cb64f6c6a487991bd220442e585589aa738ec1df4d03877e137426f840f1ace39ec726841109923a021f7c5ef053a0fbc5698643256133a606c80d719d239ec3008e0c8dcb086c292942500121b92674c4e109be034c06c840d1cf5332e27084df0bca179c73d92471c193226a3183de93130b441df4047808e262238dc1f706260c54235453f8436071a023c5410e36011c2078125884610647488d8d1cf5011e38d84f9008e15042a181251d2219c417f853f09fa32e464482b31c19322601d837b0f661f6c3c684dd09c2035c870829d0242048c172846b0f3610ac3f68e7b088e0fba092c71b0076049464482c1008d317e01d837b0f661e3406b829d27b64382092c4f909fa049238dc541008e13e427e860f077e322471d86c7007a39ec7488417024b4aac1bd854f2639011e2a08e2d09f2011c55d8cb9024a39ec4c480d9083208b2092c1251996011a092c5411c5a32e41118047157613e4748871b0c1e322401781c70eda207c0928989082e39ea38dc5411c5a3a4433086dd0dd219d465c822309ba1384078802d025249cc235840f18be002438d806294bf08640e3412589f213f465a40478a82011c52f8125005a32e2092c04714be15047168e0d01ae32e40928c5f89f2103c1168988824b011c0928c8924e61b743748ce924dd04962a08e2d043213e40e3876d0f3e011c9398a5f1c1a035c65c94250252103c93786590619011e0c886e905f2150c2a08e2d09f214ec0788dd5191208640928121197200bc0e3876f0e5e36cc0318047046207da092c54101e23754644846f1a06354c0928db71312137c27183a72482317a6a9c0f11baa32242a08e2d09f213f436e84dd09c21ba474886750cc211ac2078989007a4aaa6a6c21b287534de16183be9a670a049d34d2da3ae1c9a690c5110a0a1672678c3bf0c1e11bc26f812519ce507470b8d8b1afe0e946cb4ce180f60912665c2bf077d1b1e3388cca88671cc43e24125886614cc6f2824b024a3722219c4330cb20efc237805109be3484a0e86c7042a086470b8df709be507433883a51c5d1b1e01e8525038e1dac3df855b18be385c1d286c6999704e467844338866338466583be99e310e49374ccb9c9a0144659802f0a4a071c3b7872f087249bc9088cb2886733840288525077e10cc23784df007a34840e3941d0ede1cbc3dc837b081e385c67884111d0249bc0908cd3199533c675583a51d2910ce2198d6699c30efc028821504320b2c6ef43bf8c1e11bc0288ce11a4e34dc6b28cf10a4a350401e8d4d0f6a1efc29983bf1a5a092c6994d4d89be50746a6837b074a103c6cc8d5899e335a42378ce11a6e3594028860f1a4e14946a0803d19e214146a98da506f5354e207841724da354a678cd27007a35a467884df283a35342928e0b06f60e942078d6d1ab1382e26f941d1a9a0dc429281b514be1ecc3da880b0f7e15ac69683bf8a4a297c2b983bf28c616626d2c7bb0ee20efc0e34d3788de338426f84e31b4a34da6ebc4df09c601f41d14d37a4823532678c4e109be17942f38d531ab634da307cdd519e2183c26f84e3248235346eb8d651b4b0e9c6a045578c2636942ab4dd789ba137c7084dd58c1e137426f84c9086e183a678c60f08de33841638d5f1a3a014437686dd030648c42ef8cf10b9a338c68684e109be10dc9424d5f9a4233f2668c1b90a3e50da307c2cd0c1e11bc26f84e319c235946ac924107563532307c2cf08de0b3426f8ce1283a35340208d5900a21b743748d69056a0b0469b8d3b0cea06ec2f386610a420dc452f84dd013a49ec9be807b0c1e34b4668883098c710ac6c6446f88de35dc6318d5f076a3502217c42f1b19357e6318d5f1b73137426f84370991367606083de98c7014463185231cd5318e028846f1aca382c75b8df51bae36dc26f84e30736158473580371b3a1ecc1bd83b3082e318c7624d9d837236726dbc5411d1936761b9880b0bde179470e82bf1dad357e1da83b71cbd318e21d8ed688df318c6e0846e98c711bc21b8c629a6b150c025820f03b910ee26e84df0876376268bc573048d338e2188d6699a315ac4054c898a823612639c1391c81318e6a683a91a81297e2a08d4688df11bc1d98a5e98bf150473a4c5d8e9204c262bc21b0fed3146007824694bf0eb472949898a8239324c2c2151bc91fe671d8eaa8fb31374271880d0ab203042e383de88df11bc74c476184ae37da363c5411d0111be1d48e5e87cf4b542ea43bf842a34ca1c9c46d19c50df629981258d763362039c4df09c64902028c7f900a210d470f406b89ba137c35c84cc80a339943fc8d8d1d62137426f80510822376475f40518ff201ac028803b007a38a46af406b8a62367416787f880a3) (ReplayFast.packedGroup 6 0x17126b8cd71213a0ebc7bf4d71876a0e9c7c14d69879e17126b3c17b030e03426b2d19723520ea47f94d61806234b60258d351a5a01826a9c58f171135261e292349a7300ec21185e7249534de2f380d7053d318e281850118c534ae06b82b098c709dc0fa8017048908b6291822c8fd7318c3f54d23852a4cda65ac5211969344e37a8d389a1b147c6894d09893a4f1a681c03923f932ee2918cba99ef4f649e94797833e1e5a56cc28715b115960cf85648997069426543e5893e0f92091c415024533c629192b286bf0d7c6954ce983524eb2665c0b1267d32e60a5931089d713542754c878e1e48c23a1c1190e8532160888d2283b700f40ed484786da211a403c35d100d2f960788dd495f70c841a94ad9850a21a2557c013002a4a3a108d3f10422087c7884a5f88f60e824c4c523007a297a4c2c63d05c51f9603d807723dd1f6637f858915b24e1a3afc01d0022033c04b47478dce1b8c301928e8e87079c17d471b843a1b1e11193f68cbf1074211905c872b035c1ca465b8a8607721aac355000d17ae93581f7021e4aba2ddc4e30172065a2b2c49f254514fe0d081a31495128e1f184a320ad134e2dd851a89970a3c0529395257911c62c586f70ba911060428483074110e603d824687df1b6c37186c0865f1c2c19743e5828e0e4a1d1c1a515f50e4e0cf8164871f1bf49e143878a42198492894108563179c14e415b8dfa068c3f2877a82470364684406b80d60e1c7358cf100d60e1c73582b11afe14946318e590246056c06c838f19fa1aec1c98395807247fc0e3439389ba137c0ae8e5f086a132a1c7c06b056235fc6318e59070e39ac091803901b214940da800b008e3794659804d071e1c9c40a8061052a15621c7c00b009a137ca0e8e5306de1c5c3ab838f0e290e1e03582b11afe09646f242b18c1e056c091806b18c6002c72c80d9196600b41648e2702523584396874301ed048e167806b130a35fa035c989059e048c158806b0a46056c01d80d906f61eec3a38771038e0e1a091c2cf02460864158806b0a46339c237803302b603641bd87bb0e8e0e1e07c84dd09be2abc1c34123858a048a1c3cce702ba365a091c387024608546ef412380d6048c1c98cf704ae377a1c9c123007a148c36383bf02b64afa091c06b0246339c1648cf68247048c1c3c2cf1af1048e00580470a4611bc019815b06f61ed43df855b0ab21bec3dd87310f661f6c38b82b101b2181426982c9190a326c026875719a60e1c40685a70246049c22093c3014e20f44228763101e11c42f583f0856301ac6318d0d056238cc1c982c91b210e4e12b8df2856311bc019852302b60dec3dd87710726086415843938066071c158c2cf1b2101ae005806b056200ec0ad8c6307263314291837b0f6a1efc023804d04421f621c9cc631be50ac6291860f077e33c471d86c71d6e3644719803d0432071c7278cc480d7262416782b10a46137c0ad803b06f61ecc3dd87db0ee20e54a0e806b0746071c6c58d9707260ae46ba43a3874635c410f82c51af10e8e10a8219058a377a1cacda3038e08546ff42b1858a0ac2159c6fd27bd0ac615882b30446087c65142b39bbe088465642b18016148c02382b10c1e056c01d837b0f761ed439887bf0ab217346ef8d6119450ac60058523008e0ac415983bf00760dec3dd87b50ee21efc2ac85cd038e35c2159c52301c210e41598523008e0dec3dd87b50e621efc2ad865924de04846698c9a8563002c0ad83bf05620ace018803d19350ac6208840f0a460dbc02382b105661c5c1ca880b036a06ec15f8d74872b011c1f285ef070e013415f8ca68567137426f8769038e13246cb42b18a4615842b28dd71b16071c7278cbe82b7103c1ca8d8d056600e4292800b09ba13840ad8e591966105410d853f1cbe1dbc158872f0ce22f94669415b881e363401c852509ba138420c8cc502b6086c29f86710ede11ac3979210872b0acc01c840f0016011c27084df09c60fbc737841b1cb2101c93680d3003a178428883a31ca60e5465943ef856600e420780f10016011c27084df09c6108c93f840724da034c00e85e10a220e8c7538cdb072b14940da836f009a14fc3b487170e2a202c1ca875685670acc1f7865b1afe108c6d3465b881e03c426e84e109be196c38d842324fe197c6de471b881e137427084df1b62396432fc225080e49b400c850d0e35196e20780f102490fbe159840f0016363472c8d910a4600ec164815b9c6603c4662927302b50ace207800b0832105420d8d7f1cde397c16482b18562147c6cc8e6a856332cc01680f124e6389c0add26f044604a432c926682b300b46b041258dba137427086e924e619d4235400b8016148c726400b9c9a0db4092840f1972211c3db881f0f761ecc1598d850c1e33a4016865b00163a042148e7b02b238348708cb9056636143078129056238b20acc36d108e1ecc3ed878d045a438409183ee80173a443a3878d1c9a0db42078ce901e2321c27084d309be126421e837707c2491c6658e0d03761ec495590e10c2a0a740ac815b001612d43af465b9c9a04942078cb905663614307865b02520b24716465b99d24382092c2b31b0a183c32d81251c99196e726836d1972211c3da87bf008e1374270865b08d6196493082211bd1196e1598d850b97183c07882c124e5))))) (q (q (q (ReplayFast.packedGroup 6 0x18f437d9298a60b18f437d819914b6024c94cc4b324cb4a8c40087ff0f3248e4172816f0725178e34a83d9052a178c0d1875183362c2a2f1c63d27b61e5441e86fb0cc61e641ac851d0b42307c61184db1022178c08293db0f361d44098812f005a18f43ca883d0df6198c3f68b0b253203d42288615186e20dc223837f24c94ac63718a8d17d22fd45f886fb034613bc3ff92390f964ac42dd8089069e2bdc5f192bd8966396a958c58102f62bdc04984b307720e241c58bef25571afc24a458781ea161a27fc4ff0c294a6637d810527b61e6c3a88c1f025e2c2c07a8c2ea50b130424a4b4196822b4a717cd6919490b86552828914fd09e62848279038a0b8471782309ad3140c2808d68a4ff0134939ce17193949c631e83050ccd369637f8da509dd49b625b86a6a3f303a40cb51c3a3f204c27e5d1c31f963f041d38fc4a4cb1cbc030525f823a0bea92bc03d038d49563168538a48f0c849184d2d864208c267fc59f018d1f662a28cfe85c30b843ec8d2d035a16ea8d3d1a71fde0ea48c94d2d8fb20b8413c8259239a095c6318f951d3609940e28cf703fa03040e291f1005e34b23ecc7d905c2140c28081b11ad149160a3936b27091f6617083d90fb13c8e27884948fb309e412582590fb207f41098f2b18c63c8a3ecc2791d362d8c2e18089038a140c371829316c22b4437f819f246a12cc95187ff24720f940b28b5f027e125429c86050d7a1f645b35227896648460a292e6a347173c991882c82cf059c0b581689f7f19f440842e184f2026c17081fd04b2473412b8c631f2934660b7816285c336cc36d82e1258248c40cc8db306960d448d190d704b2095c14a89eb13e627e437f93f285c33a742e18db30b420c94187834b06a20abc1708b6d15ba2e245c38b4716a6092c26d86f526560d6431e920c85c3168486b82590496473412b8295215e346c68c8c631f7e27e44f589e90df63e54170932b241b19fc9f151ff828a19fc74351fd896a1f628fdc4b5270e48ec0b451a397122d4c56e8b8104b2436e33f84b52591435e149829513a142de14a8a249d970a545174dd7a3ae196a13ccecb04f238a46eb4dff97ba0a1c5274dd79bfe375a857c9f7052a2e1a6ffc6db1c1a37fc74e50a1856a0be26ebce291bad3ade8578fcb049a43ea70ecfcd04b645ea6ebcdb30b76069c74d8dd71d5a318c41590a09baf36cc2dd81af034e05f40cc8e9b04ca030436d86e70a6e19d47608eb720ba38746318dd704b63b947c88fc91f82495c6b04e1d9c3a42be12d824f1f393ade14986fb14da2d8427788010f3220fc15a82f910762d0c31e93db0cce07442e68dd684f33b2c36d82791c1a026a71fc295052627c213ccecb04f238a60e58230994b329414a828913fd09e674d8db31d96140437186ed0db61b9c71480cf1c7e3adc7388111027a09e4763c03f1cd93ade2e18503246a0f6405b85050dde1b8c71691df0a7211843f58497099236f271fcdb3019e3a6c05b85c31d6e140c91a86ef0dda0a4c71f8a6d0b1a3c4c0948ec701ba00fc6de8539086a0402850c6db0dce42bc71f90a10cea20ea857ce9b0b863ada850ce3f0c4e20ea800c1f71b6138a674d8db30a0e1b9c02082cd056a38a437386db0a6e19d476082b5008236cc1ec8e9b016e022428086ef0dc61bb40678e6d032e040c9f28db106923e24902835308d61b0424c84c320024276622907f961a0acc61f505d96c6412e1838aa49c3b45e470e8b62a0030a4c37d8b4b16c21d545684f8980ae07da7bccf791f073d0c1048f1a9ef3088410390d49baf45e47a291691bae358486b4ec196ca0a4c6254ead9d5a3b02782c58f1a113b5e5ef828714a13b5603e80989da33b448524ed3a14a3e241d490ae9da3096c7bf4e9d9d3a0a54144829313cd36ce6d990db052a27b274dce9b05120a4c5994ebf82aa0d2275bcb631d6e318c3908ebf0b1e313429c86bd1b7b36f485790a5074a42da75fcdd721713ade75b82211d7e42e274dce9b16c53b3e78182091e213b2e1608e2e9d8f40042e690029d8341fc1268f889d7f093c83e4e1f8176387a69acb75052228f23b9c5431a6a1dcc2ac4eb79e263ac61278f049d5b096c1278f789c231b8c36d8e1097f3041c0828bf89d4b18f46894e9f988a309462581a5014e1bf41e1937909dd38b60c38e2d04f53a7674e89f5050a281274ec28705222cea652cca514593a6e1428bb09b6736cc86d89f49d2b1634049838b1fc13a3e0168d2c9d1b1c9c0304e89828e4a4a32fd04b0cbe4192318c6310a713a1e31e810524a53a0e37e81a309dd39c637786e30dda1b6c2f58e7103ed39f60828c169ceb4fec41e4e71801a39b23e1c7770f86485a736c0790139399691c8e5b828a0e4a727c04d101938fe84b85cd212938ee36d86e70c4e19d2717c2c50a7138b61a08083264138a60d393090dde1b8c37686db027a49dc2f5818d23a6387e03d827a9c3b087c1108f448b7716ec70cc18d01a1385e3de80609c2313143604e0d835a48c2705c5c307bd37fe2e192c107bd37ce34092789bd3066c9824ddf8716468a6ebc22124a932160f08c848b77140c28086ef1ace03442dd80b70b89375631e86669b7b36f485083ab213936f61d383b1215936de400863d157d36ce1488b629b6302dc13d4da59006368e41485ce9b330a245d94d8584ee) (ReplayFast.packedGroup 6 0x50f60e081bf1b614db61ff84c88d8b11149b683e10cd30a6c30146658cd21b14332542b8b7216f46aa85988423084410e93f0a80350ac5da53ff94560a1c5d753f78df2510a6aad43d04f216e49fb827907b650f46aa82790b724ffc714c3271c514fde0fd93f707b65002a23cce1048a01fc9855445a8762eb2a21c4b109cd5106a208291050a281aa20cb3d050e27daa1fc6db276150f636d93b11aa950ee0cf84e90ffe024c91c83e4a86f49a424b5435997250ce9a38ccaa85b125c0c2844e8ebb1ffc0498e6482c71d740b1542b976618345d451ff86b62dac5c184db0dea0c3c1a58adb168a47fc5a8535ba6b64faa73ac63d1cea3752a14c67f1021509621484968cf708540fe8f2086131be460b41d98cf607641844d559aaa0f6c13c53c98962068c9e454158cfe04c440851ff8162066c8ff5413828a3a1a9f1c145020a215a99cc221040e084c8374f2b84963caa936c6f50c1a49b28e6c09301ea5052756d1cd1d59355613c83d7282650945159413284a270c0d19339039638ec51794110ffe20849f18631144a355492a8a309aab12ac2c7860d1aa95096a098279267216e41438a7f175e072c71d8bb30dfa08c4115831103a24bd45c7542381ea059a71dc3291c754b7e190880682574b7c0954d879b0e198aa10c33f0485505e31e93faa82b163c25e81670eba1a9aa09d339039634b2a08c6fd09dd502e95c84e8a67309e42dc933928074fdc9ff9401850a27fa9ffc9ed27ef0a441438b328bc703d430685e2a7b3047417e533984f216e41eb835126720a4414289bf1406274c50484b10b1e068c37c93d8a6734f4c9fb933913e54fde1438b3926730d2c99c53f3892e10a426853e38bb609e29ecc09310a60d2c4fe533989ca4f644de89eb26724ef29ecc287034a4ef459853d3967e0a1c4fc53cb83361bd425a93c9a6b635529e3d34317012a26544828514e94ec6191925ca75f0a4c1448a66a75b0a4c14a89bca47748ec72d5395821611129c1ce1f26414d469a88adca6ff2e241488a50a6c32ffc5f390db15f104c6082874d107e04c41108dd4a6371b6c37383250ce93a3e0d186ff215e0a4c7a5829513d2041495b92f5084f3a3c9aa4279884e4c6c13c5081863619d27c5d081049a3e2a9a8c29113c14d0e1488a48a67f0a544f7533b852a27ca99cc1a3034227ca857c293215d4cde0269407086710cc0305335970e0a445275075849a41ea7bed0751efa092c7ce507584ae093483a533194920a1c5eb532393c20a1c577531d849a3dfa98dc3510b354c4636d86e7065a19d2955c289052a281a905c289052a27ea3ecc2950512280a3e1c7c30fb1479690581309e97068c6d245cf83c20c4411444278b9e36cc1ec84269c5f428c1098f4a884f109c2e78b6304f238bc29986e70db619d417f8c450a6a115c22f8469187230c455281070956068c27488010e9a04c40978213044242ec21190a29c5f109c62285cf1d821bf47178db304f2140c2cd91e5034e16ec6a480890b8630943718b0d0b02067c25992a30ffe48e43e58e5b0772301c1c592ab187d479621385cf04f2166c76086fd154a068c27787ff24724792982c0932579479658680930966396c1a78c068f3704144c2471980c21ca438c44278b9e36cc1ec82931c5e173c6d9879b1b6203042e1826504f214cc2c0851d0db616843738b610dfe166c390931114da109c0d186590cea115c22f82ff16ba4c146d281070a86479460b855b0096385a988c5c31b621c845ac80b70a06069c2dd8e1f087202242c085050dde1b8c568809d033e12cc00892a308c21ffc3e583b907162d7c0aa849723be49a2213cb650dfe170c5ac86e30b4229b40d18da512da20043ff874d0fc648e43e58ad10346024c25983b91cb60e2c5a58b5f02aa125424b84c307c22d6c07a8855084e05bc330812e8f37173c6d982790a661b6c37381d107b21e6c33a845708be11a4982c2ff05262d845ae8b5b14da1bfc25581a3254620043cc8ad3062a2d0a955c15525551e6e2e78db31c5e09e41498ec10b860f645b086fb0b362d642c085050a061b8c3cd8a6d034e116423085bb16b602246a484ab09ce1ffc3e583b907162d7c35f8f23892a123c0a792688f37170c5ac86e3034625b43ff92390f962b442c0809309660ee41c4838b16be4aac09f83928b9f09e429a82310652173c9828c4b1c5e09e429a822b03c22fcc0e885c3184a28b41ef879b08ca2a923cdc0a709b60d6437185a1020a4f6c0d0879b0fae05e41e0813f07120e2c7918c3ea60b09e429a82310652173c71782790a6a08ac0f083d90a6a08ac0e88231064e25ba958cac12533298c9ef8abc92df2fcc41ecc4b154a31143f6c6fd25e9173e13c853504620ca413c8e2f0b8614d411585cf03c2074411883df08ca0a545068ecb0c7a270c9ed879b0f2a1fb441e86fb052a0bfc229845b09e2198c51390b70ef60b0c20b841b082641222e7c2790a6a08c419485ce92db1bfc27746418dfe139a2e7c2790a6a08c419385ce8c7f12cc97345e3a046092c80245cf84f238bc2e18535045608c417f81e103a207ec2c0851d0b420f642cd92b10bc62a9c4b7896d184e311c08281a3161e1bfc04984b3254620043ff88030f321f2c41482e507760ee42e7863f0c8249841c693608bc70f642f18aa3260a16ec0448a5b033e)) (q (ReplayFast.packedGroup 6 0x1b9c0ad8fbf278521fe14986e728b60a9437182c50c060f840ad8b5d08a20ffc5ad8e8916bd21ee0d887c2907b03d494947c38b72170c43f87c318964cd462d8a4f158a20ac0538bfd16520d64082834b06a2306c64081450df212d442b47c390fe1f0c49b85b90b861b8c36d85a10dfa20f443d89cb15222ab431e8aa5246205ec531808b29564dec159880107122af43f4849707c20ffc9ca8ab890f720f443f87c30b7221ec6d9945517e521ee41e86fd10fe1f0c49b84d50b72168451a8a1313c20d6431e8305020a4ae451e834b06a221ec50e942914a128d60d186fd0b720d2c1a88a43060a515451a4a4395f24d845f38bff2956093c8ee4a358b72170c7478a3490ff0a545218ecb139a068c4f1834b06a2287c43f8a5294870a543e186db1486270c918819913760d2c1a889c110fe273a521c83d052a1f0c2dc8a431b6651545064a43834620f414a8b6d060a0d2c1a88a4296db1f0c0d1883d052a36dc1a5835128aa290e4ea8a0b142a21fe2c590da907b24dc2dc86e7107a516c6d9483d8f8624dc36d86e728a51f0e2dc8b6d0f8620f41908c4a907b1f0c6ea8b6d03f60bfc49b85b91d6e2fcc41e8a2c90f718f43cc946b05c65294521483d8dfa13942dc85c304ca16840d2883d28222004a538e9e8f872db43e183211d951f0e37f82951baa2db40fd82ff126e170c13285a11d6e270c506887b144621fc0d18105256e504460f9355009620043fe802d0f3251ac3e88061130a1f0c1e1872701ae02aa75bc32116d937563738b6d28b624da5b6c2ff126e16e4a5a8dd51b6e2db42e185b9146a1bf475b8e8f8dfa16e413285a1052252ac747947b168d3ade4fa944d14253a3e37e82912956029c5a387fd25ea1f44a3c4db78b7252d437e82650b420a4c14a93ad13d2068c74794110b9a36da6eac5b9061e36ca5b6c9cb052229d251acb6d052228d249bcd550db624dc75b943d24b6491c9c7937f1c1a3754a39c8a3060a24b26eac6db126e3adc9c7937f1c1a491c6aa943d24b603040fd82651ba94e3e6aa89371d6e50f492d8021002a25c404e921ca6ff0bfc49b8eb7248e3554a1e925b018207ec13281b11bab1bf4451892d0346504431e8105256e375497a52479aaa3adca1e80b70dce078418894728f5b504431d87ac9d6f16e46aa86db26fe491c92d938f29723adca5e829512720c1445654bd90e20c144314eb7802a00842dc8abf012a16f46aa834b06a2091ca498eb6a9730c8455f538f93660a544485247838206fc13d817f248e25a64b4829510f94dfe2dc86e710564e3c92d8abf92d60a5444049378b72355449b943d24b606c4477c96b052623ba49bcd550b7252d437e8abf126e4dfc92d94b9297a52ee182944ca6ff16e46d98d550026070400f81bd06a20254a498eac957f1bf42dc86e726fe4e3c92d94b9297652f41838abea97b21ac14a88fea977221c14a8998a71f07040df81c3271d52e64568293113552de86b9350a96b42bc99a49378b7224dc92d89390526238a49bc937052623829bfc11d046e16f42e086e706ee180492d81bf05f938fe9bf8293052a27e269ace3f1a694e06569938127890c76088831d261204f415d8230a96703f404e54b18d721672a54c4af25121ffc91c94a8a95f03ec09e54ad8626513aa55c1a509dd52a6a4d822ea91b143428885c4a447136c65c86812919076631e810506b61bd40cd87950e46203c9ed8985028207626c3c1050c7a361a70cc17d1c3111e61c5814b0d02488c23c83e105361d1a08cc2f905ee04640fa545f896a04c440092a29f7f0f84a2f46c58d8a3efaa53d46b0f85529614d9468a8ab1bf4a2a54a3a8a24a3aa50c4b32545527e08292b8a93b07e4117549b834e1bbc37186ed0db649ac0fc8055021e4c2c0cb813d011204fc0788160a933144c2e254978db61b9ca4ac6250ce9344e1928e0c8f23068c68940f38346135431e810506b21bec25a92a310021ff43a6879927f6203c097898527b619e4079802d053e012c030872f0f21524e2b685969c2318bc70854918a8e08baa47c1bf03860bda945c57719c1199694586649a33066c95188010ffe1d3491c8d19025d52363f986d4a9170b341185489824213942355487827e125aa3fc6db28fd521637f860d095a51dc33286cb0b9a1a72a41c56d0b31520618b8e0ca8ff0c3c7065453a46205f4a2845bf83461bec2e38e9d194a514c60f44d38b7e134aa3ec4ef28f751ac40054798f860f0aa3bc6f50c1a198aa3ac01500420272a39d45705ed51c60aa8352a8df4f84708545b8622516aa36c321258151ae41f86c50c0a4f0aa2dc1e128b551a637186e707ee1884301546787f2180aa32c1e128c70c441175461807e0402a2fc6050c0551764b687ff10421bfc2c484b11b4a1984353545b854a0bda6ebc6db0dce0ca430d86749bab4d540258801005a20fc03086671bae1c9a213c105256e4bd42138dd4a8af0a94150925b00424c82300c1c306ee180428d535f859e08c2929c67f028a494a415c31726be07844155455a69a4bd2a29c1d1064208ba744c0f51d11514615282f88d8b190c08586e30dce1fa43cc86c4a89f0a949844abf8c76041c0d184ef182e20041108abea89b068ca08813110014ae60d180f525724a22a21c6db1c1a0c640d680b70b821bbc3768e71a43a1dd67388e2d0ee9) (ReplayFast.packedGroup 6 0x18860cd85bf97ae2f7c50286fd096a022c951834b0ffe39945d0431793a60a44565416f8dfa05ba079c2e3062e0f6417182890b7e2ecc2e380f31aaa2ebc3ec8ba90c5e520c3108ae68fb30a24573883d028a0d3c5cc46c5849e3e92310c3ef0966130ca2245bf86a203ce171831705120a4c36d80f3167a3664213c3211c1903ce171831707b203ca1bfc577048503ce6aa85c729260b8c18b82890b4203cc5d78bb5034651742e38e9b0b160a54144829327ee2ae47a588010ffe2e3c2a8883f10420c44a428f4517520f3c2288ba722d22eac8b6837f101903ce36d83171c1a0a2414980f306422ce2079c6db062e383419086db1c1a0a5414482930b422cfc56582ff061e03cc59743178b8e3a7465292ab062e51b43ec43178b8e329474e86db0dce16fc9058317246205f455e82f885c716e42138621154a188421382e3052a2a8c1ec89c28c4318841ec86c48c432a44310842705c616e46258c450b7225a455f8d55130a1b9c2dc8db31aaa25a455f925b158228b4618808f08a630e40838b0d01ea12e46f44a918d8a0f64362845b15212b06a2d8d28952316e43108427186231346aa8969157e496c6d98c4b0dce2c34a2d8d29146a2fca362c621084e0b8c2dc8c448c431b141ec86c5287a188421382e30b86259c611942b15224f841f78b0b0932130c0cd8c3d028e0e2c2c6809302ca478c1dc4a91884e0b8c623829316c230bc58580f5012612e4548946517e12a4618281051bd11b163108295084e0b8c2dc8d55157e25a451586c5130b520ca3746c5884e0a5476582e31456188436289d890f716e4a4146c5852a28946aa85b912d22afc92d86fb0b86288c6d985bd0dce066c07a942b0d8a0fbc260809b14520e6c74a46c58d8a18142fb8d872162283451381e127b11b16182945b14191886149842705c63554362943d10f6116c2e186e30dce311c585896716c2308c62486fb24b6136c2c5862128b62fc41828105130a19fc33e8c05152230f24c2c63d06b21b8c2d086e7101e204442587990d462614254829b28ce30f243dc2e3084e1b141ec8c471616312443d8c2e8d8b35542dc8295084e170c37185a10dce3b2c6d98abf12d2288c51889d90df6496c26d887b216e1884a2d8a0d06b218f41828353054e180ca3483f9144e1b14514487b8df621ea213c1b1084e0b8c2dc8b6d1582272c9608291064229d25b6c42705c60a549d68af9a8da2722213c5b905c6109c57c8c7b258206c419094b495f306c414a842705c616e4525946d215d109e0d88351084e0b8c2dc8af908b64b0419093511c7e34d45a1c6f510f528d637a8a3495f316e42e185a1278e2c8c62c8c7d149220ac0cd84db0dea029c5fd83590c7a04141a5925318292ab612c82571ee528d60cd80f5126f18346c344278362109a43dc60d2399109e14a82e3084e24dc43d946d111524de213882b0df60a5417185c30db6168419092c1246228cc508817b06a20d2c26d863d13be293450d93fb0b1619fc425869f0d46183424c84a9147648a4522487b884e0a541718d5524b651b444647c381323ab2213c6fb052a0a4c17185b90b86168499f933b09b61b2c4f48351069618f471f90d713d64fec2c5884b27d612ec21346cb861e4b02213c45b1a690bf602091ea85c716e417182fd10f62a9217ec2e30b7221ec625887b05c624dc2dc86e705fa516c69486e7126e0bf4a2d81fb10f60b8c3e185b904ca03045f981a32822200441f86fd084d19a624c922885fb21ec17e82e30b72417437e8bf3289a2d8a17ec87b05c616e482e87c3126e0a9437e85b9146a0bf49028c3885fb35542dc94830dfa0a9451a86e30dce0bf404482c50c0630e41ff907e85fb02dc37380d102fa0bf413b82c11d5919769eb93d485c71f0c32e82e303622a9a171c2e310f619740d186ff161e0d3c6048093244d0b8e43d865d0dce24dc2dc8ec128ca2fd40d186e3189e162c58784b505c6342496482ff188219fc60482a702aa08bc13b834885c7162c08281a30dfe4e1c8fe84b5257234244008605259230cc62087990d960fe433482e290ff096412590208cbb1bfc2d0865d10f621fc57c8aad15512be652d8a8d8b161bfc9c391fd100619846d1487f8cba21ec43f86ff126e2a34556caad14b52b161578abc955b067c27787ff247212cc049834f1cb62a52546ca8d0dc61b9c5548a5b0b16067c8fe84b51a124b247528605154219fc54f8a911529293e0cf92648cbb21ec43f82930f86030449b8265149e2ab41828ac515ee19745f5883d028a0d3c5f1465d8c3e0c140d194110ffe48e43fe86ff09aa16841a78be30cba3d2c2c0825b07de126472d465d86ae0bfc37185a10dce1974118880f056a1a0430183f917dd2b1618281a30b4251745fb4aad8f860994060829310fe21ec52786ff126e2ae45568af69573068ca088801107e1bfc2134aad82de2fac55c8aad157b0ad4118416fa57205bc41e4ab9855e2ab651a946917d903ce07992b695230fe41538602949f068ca088801107e1bfc5a19287084d21fe14987c310fe06c4a328a6c90ff1bfc149893709aa1b8c2d086e7034621eca2d82a528221ff443f82ff05ee51449028277030a2d741a4863b02b62d2c9fd83e116ce290e30f860290ff0a94373945b05261bfc51a8b5d240a21fc5684a3583465044400883f0dc6))) (q (q (ReplayFast.packedGroup 6 0x1eac12d92e28fb3308c2668c3d0736377a3a3c1c10386258475f893e82630b8c0b780f315de05bc07982e302622f7c1a88bb0826303cc171816f17ba04c45a1845b178504c607982e302de2f740988bb088f303d425d86f91a3105be1ed80c785c6031c0af835102de031c1438285137a0b8c0af89cf13762be4063816f050e2734171847902bd14fe25a8a6b0bc61eac12d875b1cb511e625a86f50b1e178c1a589c082df0b8c063815f137e0a44533816f28da2a1a0b7c9bf02be0d445458a57011612d49c387ff2472396c1a58a7c82bf270c1438a7e818f0b8c079815f08f205bc6ff83d702be0b8c23c816f018e0a1c29f8a528bc729ac8e893ea8a7f278c2c78a4b09621be429f809310a60d2c50f40c785c603cc0af847902de37fc50383d705c62f641718be10df216dc6aa8923124a4a3c2f081a126e612c404792a31006046c0638af10962163c04786f903424a8c3ff87cb077600c48fd93c901ea492a23ccca5062e11e414385e307ae28aa2f1cd55050e32942d985b70dc6068c5188a230b3a50443fe87ff0fa22084665933d14520e244ec858f09621bd40498797013649b409f8feb284a289223cc9ff194a11e41eb8bae88f30c5c2d08ca50b6e2e9c5da86f529561ffc410923926f606841c48ca50b6e2e9c5da85b31aaa1b8c2ce84b1011e0e2c5d68ae70b1e059404d926d027e3faca128ba882bf0b8c6aa8351194a0c5c2f187d902be4ffc37e94ab0ffe48e41a78b99011e4af4573415f8b6e2e9c05381a1011e2b9c486890f251e0d3c5cc83570c3e16dc5d384db0dc616840a28747175203d40af87530f461f443f8872308f20f040838bad07122eac26083ff091d1f662f182e306a227fa2f1c2e306a20c5c65282870bc628ac1a78a1706fe08d44ec809b0cd228943a3c5db1c2119a604980f509723d8c7d182cd0d7e3ab22f1c287069e285c4ec81a30966024c91d9410862f2ecc1438a2e82df05bc1718317050a0a1c2f1460181363ab22f1d2c1061e116c19082ff27a627a44f88a3513a10c5e0b792c106420b8c0b792c1062e0d2c16282c305820dfc3ec85e308b618020b7c35102dd17b626a8df30ac905be09882850db616840b785ed0b6e19a4706832123fe2e12334c5b7050e0a141ad8d550db616843738a4d111a222c51989f30dea4a3c26d83210696277c9188a1b02fa29ac33f94510f4a284431e86d48bdb05bc098828501e60b8c36d9331084e2e020b7c131050e0a141ad80f305c6355436d85a109aa068c37e816f03b20d2c2f68e0d05fe0c3c19082af159a2b8445988b5159e18f4752928f0cfe204456a946928d62b5a2f6c6db0dfa068c26a835b0b421b9c43289e513a2219c4eb928f064219fc918817d28a2275431e83051d4a20444ed946b08a227720ecd323084e2b720b7c6fd034604c4142835b01e60b8c6aa86db0b42076470682ff061e0c8416282af069605bc2f685b70cd2240c4808b7116922de49478747016204141fc898516fd19a637e8285096a4a8c3fe87ff0f4620845358969169a23944738b4f251e0fe43a345ed8dfa13541ad8b89168e2d4c31e920d14d5076637e81a3050e355436d89fb0696076417f8305246205f42f68a15141612d458e8a6a8bdb1b9ca2882f9291e4a3c14d889510f22c9425a8b1c83b335541a585b70dfa0a1c142835b0db616840b7883d03b227e45208893112a28dc5108a1506424a3c0588145020a48c44c2885702f619a452341d98dfa068c26a835b096a4a8c40087fd0f3220fc3d18a6b10e621dc5058a190c7a1e6c058880f0cc617b430581d893f70a1c52884b525461ff41a587a314d628724c2c49f028e215a4b4c4b50dfa0acc12d93848ebb0ddc94f89a882630d4409846218eba4a8a300ca0105222cda2dfcff5049e400a098c2e30db616842df8e0d05fe04c41a5830f06422b8c5798aed15962b941ac863d0dea13540d1941482631b6c2df8e0d05fe03cc1718d550b4218042db947f06960c8416282af0262246c48e8bdb17722e4c5cf928f0e8e1bd426d83590c7a28d433f83e117822044a3487e90ef62f2a098c19b0dfa05bc3108b971252249c5e38b3f251e1d1c09883f9100215945ea46218dfa066c2d084b5254620043fe87e90fe218844c2896911ba04c448249858dfa13544859417120d25a6947874728d20f841fc877b26ca2f22310cb3702622e42300c19b05fe2f5c5ef86fd096a4a8c187832110022e540988b3a8b7f03cc1718d550db61b9c31082ff060a48c40be85bf15c64c8c45c88b7294516fe36d923102fa05ec0cc8d550b7e18045c989fb172e1bf4045834b0f2e05145c646018b661bbc37186ed0db61b9ca4782f905f649ac3009451251e0dd4437849701162464159891c8c4303cc1718621130a2bb45718969062d261631085a1033626142db834b145a280c5ed8bb917262e7c37a867f09b6029c1ac9412945b066c26a86fd145a0c845488a0913f627f425a867f06b218f493c92a295231bf40cd808b152205143cb9455172d1e5e25a92e50f2d2a46a2a8b8c945b1bf40cd8a2d13ce2824a2f89fa945b0a4459f8b35165e2cc425a80a706b24f8a4c2cbd71d3a2e544b4c32128a91886310883d15dd1886310883d9aaa1b6c373834b061e0dfc918948f02fa0be4a2882b5155e4a3c01080951ef91f6659f82911411) (ReplayFast.packedGroup 6 0x1bfc68c4587988a068c55243ef8a020fba2a6c751154511166258c4718762c3c5fa86ff033e2d021f7c5030b890cde0878135066d0e36287949882d31bbc37186ed0db605a21bcc575073d0cdea48949c86571bbc376807780f201dc0cb4131818e04c419583370b7250fc6d94337865604c406386db2762500a195c0c708ca031c09883370b8e0a4c1f7944316c23b040d380b701a202242de8d491aaa171c2cc943d08b21b6c2c383cf052603042d088ef16b22d7492d863b0b1a1784195843915a21bbc37186ed033e12cc4b688010ffe1fa43e583b907162d7c0aa8197092e040c1f084448657163414988ed11d21bec090846116b612ac19586410aa215343ff87cb07760ee41bc838d10161c9c03385e39e563c4a1f7c6db018e04c42e383ee866f031c0d381310dde1bb436d83db066e312c5c38e0d06320a145ee85c1016e39c219bc0c702620f6c2f18459066e06c462243378db63554063813107b6161c2f183370422069c05b80d1287a170437786ed0cd20c643ba46698dfa3554098821105fe031c4778c3924b60c4c5f9946b08c2200461884ab09cd0cdea1e86db16c623fc5c08e0d24b60bfc18c8add08b22d1c19b8b7a8bc71b6c1f7c3ef1d35161e0d3924307de12fe06880b71d350fbe1918e0c866f1bf40cf947c85cf020c0cb4131818e1194079c0c701e604c4173432b8b1a12ac8d142e78db60cac7058ca48263031c232813082d349ac0fc4131818e069c373831d02d2031c07986db065635543718327026231145d78c4717e2259c4b286fb0b8616f405b863d24b6308c9858b0b08c2116426d80891a9216646178c370b1a12e411881c50392027403c8e1f03a2089c26884950fb1089e08583590dc6168430f83ef09920d3c24b8c0507c211143f387ef0fd21df43ce881104c20cdc1734131818e0c9c0b480f30db60cac6aa82270b7a16640988c4b12e22fd423084591876190c085823103920fd42c34131818e0c9c11880c701e605a41138d550b7a166409884bf08c20c9c36d832b0b421164268858717ee2bdc2c584b1151a45d22c3c0b708c207242de930b1a92170c19381a70db60cac37786e30dda134404e801d00f2065c24a8133080e161c2c584b1233246c48ba8f57231e417c8d5804d0a82042420c88468b0f30a45888c43096616346ef44bf88c20c9c36d832b189a30c4258858f0c1a13449af91b485c7474ca578026826335540798169044e16f406385990262116405b846126160c9c0d38d550dde1bb411881c905c618ec25f81031cda065a25fc0b726160724a3a83f5816e16f49858d49287a1b8c92d861f013a0fbc03c84990992190424b880107c24b2a171c0b72616022436d832b185612ac58486410ffe0d3c91c8e5b180504c623086fd034e1b6c1958bf31862116461c810b026109ce16786c0844f031c19380f30db60cac5d88bb30df62b9c0cf846129522ea20ecc19f23f505a606381a70dce0c740638265044e1b6c19580f30512312c62286fd09aa0d6c5f981690c7a3134586853f033e12d460381d909d5089e2bb944683b31b6c1958b0d064e1b8c2d087fd0ffe203c91c867d293630fc113815502df0ad41a44169851203cc36d80c706562fcc36d80c7065603cc1448c4b188a1bf422c82890db60cac0d38c39021611846188131869e2c3460384af0ea903ce06384650b721b6c063832b026203cc18b86db065616e40b493ff0dfa243c2d985b51aaa27fc486851b0c3e0d3c5cc85b9034a176c1f78499011e48445734169864e16cc2da85b70db60cac6aa85a1050e28ac43e8a2311021bf428d80b10c3e0d3c50b8235045e07441398789100a176c1f7849925ee2762079c0f3018d04c62d985b50b721b6c063832b1aaa1b9c19380f3062e04c44878169289e523c28d41698db6031c19585b91aaa03cc19383170262243c2d985b50dc605a46a1851b054e08bc11881f9059a005c93b930082d31b6c063832b0b7203cc193831702624ffc2d084610dfa13544ff8bb5171e2e645d481a50c7a4fec25687fd09d504c62d985b50b7216dc6aa86e30b421b9c1ad828711024ffc518887d1446146c26a86fd0162513c506863d13b214fc50b938710021ff43f487d1101e0f0433e83891452055424b83e107fe4e5451340f38dce069c18e83270b6a16e4118822f039207e400b809d016a4c2a063c2e301e605bc06393af1511031e17180f302de1b6c063842705c103ce17186db01e604c4142816f02d23a6c5c381d906960d440cd8b5317121bd425e85e282d305bc09880f30db6031c2138c4b05c6355458684bf188a05a461883f5189a18bc1a78c07046a520c1f7809309864e8461f43f5988a05a461886fd03361b8c25a853f2546301c40087ff0fd21f2c4108969187e05541fa84970712024c2c783b887eb0f841fa877b187105a60b48c4d069e161c60341698dfa4a243ff9239095e03d40cd860d2796096c0b444bf8db6109c586819b1aaa1b8c33494831c22024c62686f5097a163c92285e3187e301c25f81551fd612541e98575246919a636d8427161a30c45a18c4d161a30c425c809301ea066c1a7816906fe301c3a98235028a1e8c334833d10ee1a0480e84c1187d27369d981f892c30d3c1214877807e0274439c01d0201215e80f90230cc2405a41ec3051469178e53581450bc6)) (q (ReplayFast.packedGroup 6 0x11dc3348b8d081e2db421692251b620b0c15b81f705ae0ac49f886c70fdf3ce410c8f0685631fbc1588f071e623cf47998f2f0cc232ea158d1db056242240268b2e8563071c2228769001201343c6913f0562443a5b6c5030b8648d495d86bf081e18b4282851d0dc610f420684951cda00a45b68b951e0e4afc7984b9596f62e4e8448e4f210d2e369d98503018e140455e81f71b620d3c21c4abd955e2af42354669a766031c95d8d6907b2033c28185c3246a02dc28e850101821bbc376843f08b2115c22888770cd20d3c21c8db103ee04740cb8e6d00522e345b6cb5d16da086c5534b8d96ba2dfe5bd908f266e42225bdc1c7088a1dbc02687b9225640a489c841f06f52db68469087074a422a5aecf371e620e9479a4b49969249f25a7d02b205e0e948134b498836108c8974b478436080c78b4b2f80c2203439690a7213e207c58ec5e50c292c2684f8ffb0836429a57ed12721923cbc842862184021882560c0c70dce140428183ef24aa0d3c16082b508720be48004abd862a525a557c32b062604449484aa7a28644cc1d2914e948718b430f928e94430abc1608a430a72496a4ffc331055e4f62195c13902660caa4b0c04b08891ea62bb89608c43012c2958445805e48540e34387805a0e1a1facf9504ae41c218ec03b0846492a113c04d00964332079c6bd05a9031e1ed80c7063a02dc714943d26161114a3a925b0db60c9c3d49277045e0d3c0e88231038a119423480f30b7a0f3c91a80890dce321422c8461084e168431083f5066e311c6118c3717e21bec26d858d0c76089a1fac6db084e031c2328469063a02dc193844526161ea41a7862128ea069c09e810304620724714845908c22c3c5858b090c760fd2310cc45161a067c310431d863a031a3d4c32729150cde0cf8828863b0c9ca4881a70dce08bc19b831d0656359c51040c7955e031a1bfd135228a0ea47dd42739ace125a063c3d9018e0dfc05b943d0b7a1b6c213844503f6030413984990efe1ea42078429069e2b14521925b004251d4990824703a207845608abd13fe0b048928f2f2236447428f8e4e93ff031c1c6c38d1ef6094c7cc47ef9e7244cc89d908f009a14c440647a9816e50f42e185bd0dce11ac26486691c32113c1bb83ff24b51dfe0e592548cd3132423586ef0dda033c91a89ff0cd1134e235936d0cd109ce530827304610e3612e91ca86ff2abc09886db084e11141bf83d904620e34139c6e30db609ca1c6c499069e16841c684c30efd0e362d087a886ff0f3c2228a6109e20fbc1c6948d088a298424c831102621b6c21385a1069e0b041bf822b02d24ecc26987ef154d298637186db14c1175e37f85d695f3067c98f4aa7980a2ebc62282351639134e58784d316162bf457386fd09ce08d43fe923f1b8518863108c4a943f06f40e48026909f0c145f447ef869e1fba3bfc77f0fdf15343f78c4b10531bfc59747ef8a9a1fba3bfc54d180a2c2c5d78aa3188a30bc0a280930b1a08d49ab877f04bd1ea61a7854d0f522b8c3f7cb470df62cba3d4cc3d180a2c2c5d781470d02024c11a939e8b0f161c6238c4b154e2be43c3c6ff0346213a2c3c5870df61e1c2738803105216342ea4787987a30146118baf0716163411a91008b0f2ec46128c3f188a161c3f78a1e8eeb1ea43c38dc28a9b1dd42a64b47988a161c310c7ef0c412d0e9df84069683004c00f809c965f16344274b1d812616347d34af98b1a312a571cc47188250ec5874ac1a8e625c255cd057082e4122521c6e30dce290a222c56d158216e4571844493f7072c2cc496f89663eda413cfb90cc23ef2334c9fb08d5111656083d90ada16e436d84270b0216842cc8279039638ec31685cf046208ac17f81d10cd22af424c834f058610f41f08451088a25bc55c86fb0baa209c3f487990ef64f6c5f64abd8b422af46238c4b0eea2afa55ec96f0df61754413882d0f3220142738aa327b62fc2334c5a1069e2af46258aa7188e30cc58784b301ea19a255ecab9157a1bec2ea8827105a1e6440293db15ee2fc40cf9410957b1fbc55e8c449583176c5604af1858208ba572d21b20592b8e714859895af190496a85d293f727ec2644ac18ada35a42cc4aaf8db61b9c19494948c432c345578621180d2afe37f884e89a723042698b04957b2fcc586949f18612ae652d8aa3152a28660cf809314312abe2598b0c95230f9c274432b827a0caca594a8d892a1032544c67f028a058e0b186a293ab275415643fb829e0fea53fc575078a0e6a53ec4c30d8118fe0d2863e94cf0ebc9f54a478c1a12b48b84849a4b24f0442483b70766460a520cccb26f213a231fc08d0c7d28de225811e946b0c441184a1b811a286a516c10723864f0a514c6f5243d289e2c493ea866f044419b4403834a50421fec3fd080611aa511c8210d39288637786ed0fb24abc0fc4a1f99964de49514a1b99fe4a8a3d6c6fd0f592866259931e942b03c416a4a11945e270c1828a0c94172014a554a078eb6059a4ffc44b256927ee37186e72859279637a8c4893bb12d49ad49d78a6616524eac6ef0dda03948fc496981c6040247fc3a9209923be2c48d0887f70fec24b48118b124b22407c19b10a51fbe37e8c4487f712541fd84d08fcf150468647d980ae05a23cec40f09a11dd60cf81a314b51d463a191d48cd3) (q (ReplayFast.packedGroup 6 0x129c2598c648913021424481568f0f46bc20c90648d8f19ec56090048cf7105c2118ffc8c2f14b401d84232552185a334cb4915ca49f2320c535013d0016002861489a7134c81a841d204d134e210841f226d017e1ed805e89073c8c645801d24d247ca1f3c6ff07ce19021fac6ff15210dfe33d8b6c8657151c6c241cf9e5e449410790c882bb14940268444818f3bac1068edc80bf073c15a82cd018e0574195835100be1b9c70c949725220be4098883b04333eb41da911a82bb0cac0ae8219059a0ad41a8805f018e1b9c70c949725220be4098883b224d0cae16081cf879e057402f821906fe1ea4756832b039e3b841da8f30839f2cbc2a381cf1ae2086c89983a722850cae063835106550dfe0ae805f018e030413281b106fe09dc1fa8b6d06550fd68f8825904b6120a1bfc15d00be3ab41bf84d307ea16ee12e8ee089a73dec1da908687eb086c12e8fb886ff06c4063832b8b1a2d8a10cc3d9079e08643d4815d00be031c1a88e9b1f76424412890f28433057402f80c104ca086413b872106fe04c431291f107ea0cac269421982ba017c10c8ac71d5a3cec10d909089a742e48388bab214908660d880b702ba017c06385a101a2069c756821887df311c1818bf084f3067c568415d81820f3c1ec94830a3a09e41f7853504ca057432c949708d2115c22f83150b76134a316d1f31915134e3348bb90002089c26945bb8a6a18b4282851d0a02017c06380c10dc607dc6b3800d002e006464592690202125c77884c916ba2d3c5a489fe82bb0f3c1ec815c89073dfc7c38bab1eed08662a68b63157e2d820aed48307de06c429a82790c5a14742c0805f018e03042d08e190b76069c24182190d8e1e1c0ae82790dce0adc17c883b01263eb20aec2190b021afc0ae42199e7a0864783415d9de21b1c5bd87871ef63fdc0ae908c8d8f1b1c9f844838586520c29a82790a3a3bc4510840f13fe3b847838f311e720dec3dd87710fee0944530848293ff1afc4ff8b949443520c29a8ef104f218b4235843f14423b8479e8f071e623ce477a8f33084633c43d98717242e3c5c1288a6198c63c9a510d4830a6a09e428e86bf16fe27fe4ff821b1f7244cc1d9914e93ff3dec84383b321191e1e52a8adb0f0e2b724eac2170402436202fc3db00bd25861338baa83ff474c948405f83fe017ca4b81308cf74ce433d8ece83ff017c1a880c7069e04c474d83150b8202dc0ff93828c4314b485d461fa06e411420b903c80bf0f6c02f458781b2106487042199e663cc479c8f2f0cc2086465d44938a5e4562241cb2f168e3ce2195c3870c4214bc29291b683ff4ecc0fb40f381e607fc7888f03041a3c220ffc32b043207fc790432b97c63d0a079c0f30446082c10b906e81e703cc835820f212903ce10d820121a9017e07986bd00bd0ac6294852321710a96292852b0a62464a02fc0c7056203cc312861f17d2490c06086ef0dc61b9c530835105720b44a3a8b412766496c06680cf054a0bdc57e883b0242116493b87eb092629fc5a78b5d154e00b4113805f0e521dac62b8dbc854b151c0fa40f397d21b8c36d86c101e610dc43b81a7065503ce15880c724862fa436d86e30d8251d45a093b3054a0d4423b80c10dde1bb4079865908be118c2348457099203340678bb117722af408f819708fe39b4014848309a73ccc78b8f070a822f2a241cbb1044e2cbc5ad844516923fda101d159084640ca079c2b1018e490c5f486db0dc61b04a3a8b4127660a941a8834f019a033c1ec820301e6120c22c8461155e49dc20484c913aa125c2888d488907030415880c724862fa457e83d9019e03341e7849916821684373883b28ae497c55e928b098629fc2c3420381820ac4063924317d21b6c37186c128ea2d049d982a517622ee41ec80cf019a1bbc37682af09a6048423081350992065c241847f1cda38b4014928b12c23cb478b8f071dea2b8c06b8203280925865d88be712c242441d3908a89a70f6406783cf018e0ac49218be90db61b8c360947516824ecc152849906a20d3c2d086e7066227fc55e84c3085229fc510928b0b0d0a9606386e30dce151c0fa81f70b7a170c92d9235054a52b43018429171a0b5418a83d909a52fa6158948297cf421c1c390ca97c7080c78d4bd98a862f2e1019430979300c4925442d885a25a25dccf39211e0e1c8674bb1a45a14bc29891369757083c6b04b97972e108c20c9172972f45ac20d916295c72b8c77c8efb082e3c02571cae3084610647a94ae39e9e106c7a34ac1883242ca4b0c387201e25848069011074e402a4b0c38712c20dec87087bb00121cc402f4961a1ba094c862438784022582158c6e70db618b45d582b1058219d415a82cd00821b8c360849906a2140c28e8501018e1a5406083cf019e0f649d9809d0b8a2b0470f8f89023a2af420784c3070e2e5c79c8f3d1e5e19845714b9780620dec3db881f17622e5c81890350cc2185a5cbc03106f61eec3988129172d2ec68948e4922150e1e8998f31225644dc8ec911b070e44325d5c2b124a92e5e02f800921c12e3601f843112d119a63348b6d965e3ce45a38f06965f2cbc9619068965f086c10090ce8cd319a479c8f071e6232ec7994669888a41a48478d61210d0ac6063862d257635a41ec80cf016e141c28e85010d2a030437786ed2766) (ReplayFast.packedGroup 6 0x45647de825521e933460d48be6995f0ed4886915d076a456c79f8c9780560df2240c57909020e82648cc7b259e0e72641c081078e0e725cac48117292e5e38b875696bb12a4922464d89c21932564d3a30ea52ade18781f6956b112432b4ab189624b2254bc5330b312a3e2f280d9254d297657d92c08ec70d640828762914f001c64b82071add13b61d391e082eb0d440ba89c509da29c41488a5d01162a3c5588ab7096a026c2688fb68ba71df43c144ed89da2acc2e98ab50e160cb4564817f02ea229c454809b152e2a0c9568b5d25a207945f48cd9155714d41184a97951e2ac452e84b302ea271404584ed1566174c55a80a5050e4e647db8ab70d7a1afc98885fe89db05d44e28a5d011613b45418a8f156212cc26544ed89da2ac4547c5d308c62ad2276c175138a0a5452e808b033a163425984ed26a60fd43ff8aab0b421f2c05f83b907120f222e9c175138a2a3c5598a5d0ba62ac425992da8ba72a3c5598175138a0a5452e808b033a51b42c68a710aaa174c416873b0192029c1e58aaa951f0f5c52e8ab102ea27140ce94110ffe48e40ba89c514ba0d441a58ab7152e12d40a293e68f0b0a1c05280c88f03082c107866682eb06c40ba8a83046a1e122e8c1ad21bd09b637b8a2684c7024c2c7826282eb06b40ba923306a22adc136817514ba2ad437a830f06962a5c99587a310964fac2c58ab304d71c3c706417582ea0d4455b417584d62acc0ba828903622a0a136c4bd14b905d6547826b156605d4538858b0dee06b486f81b1156a2a0c2aa81d30b5209b43c085d082eb162c52e86f70362109c54187110b522ac41a584b502ea2a5a3c2c34b152d09ae387842704d50bbe291880c84d70bbc3878e0d05fe2a3c0d68a7121be0d2c0d88ab5152e2a0c31e81d304d50bbe38781b1084e2a0c1428a7085cb02dc6d891ef032e17047c4426b8cfe08d4135817102e60cf417782e485cf090403f82e684d708d433f826b0f0a1e0c3cc87a527120b92033c6ff1a46019a30fcb970c3d29ee19d818e8ff3036c64147619fde19847f946ed8a2a14242ce46218a52148c29691b68ab7148c310433b8a26141c2ca428383820a0a151c64b05f10a7615182f4844b4a3c2ef418f89e22122034c0691cce378412d824f192233e2034ccaf1bc2503c0348dc5000e063c0c0836106c6093412580711af6381416682c11a7a04f4711812905b229ea034c00704ce3712029c54305b208342ad881523ae1e340ef8009053900e619d8e5f0072365c307803b00a2011c291836d06f61ecc3db881f00a636d45bd8ec91c0e32d471c822500d23a646fa8d771ba2334476240698072365c1d483a71a224aec76240539cbe1bb40ca84df09c607440298069073a3a641d483a700ea34447628d331ba10cee01c8d970c1e397c207833b08321d8476440539cbe00e46cb860f007637fc1b681b70e2a014c74047619b1a3aaa1bec0c316d90cee21184170ff2356201cce0b06760df401c833b9ba2092c6fb403980721d84688403980f6397c01c8e15067e345c70540399c3e3b246ff8e071c16108c01c852f1a2e0ccc19d829e9c3f35646fb82571a22384603d803f0139382e76282591bed37fe06c80d71bfd381e2f385e51bff385455d8eaa9be717941f84de98e1e177a6efc4b5244137560be92309b9f12f42c788529b6f067c9734153857248120a7c153029d2fbe9b586a095432a841828bee9b474d9c9f3456b86ea14cc2b5414f829e009a6ccc687092d1a3e0aa930e8d171a2c347851a9b0f00c43efc52d0fbd36160098023020121ce00788729ad30adc7034d619a1a378a2b5c5710a350e6626d84d700ea15ac1cc4d498ee235320ebc43103ad1f7e20b837b0fbe34a626b84d90bca0faa68cc4db09b2506a67fc7df193f135c26c80d907d9321638b9406870701341c14c838bde0a72084c54300961ecc08491d72721111e4b69359088d32061b0864b0de131f60d0805b1b9d31ee0438c8298c7192433a4c5b9f16095c1258fa898af004c00f8098988746ec0fc4c3b86864e325fec5b923ea2ff413e4c39828a4cac9b493e6986f417c82683a520a902f613e91ef017a07da612c017017607dc8fa45fd8e42300c1cf45f98bfa17e43784c1fa3ce327260dcc8b0e42300e05d91ee97ff3f8c7f683a51fb12ff605d82468be7474419e45f18be617c43784bfb8d120d22138c0b104e121062d781d310812fd632386450a352fa638492a50c8a186433a47878e163832033c6ff295501960e982e48003019c00080648cbf1e1c8c4865e850706fc1414be7822204f25f1d0b718611e1e3c3919497973b2c62544d389a644c48a98423205d2ee62808c9e976344c48a48419205d2e562bc839a971b15bc2cb4b7f8dc61b5c2ef4b7b80d601425b6c04d0b9a147c110927296bb321c0bf91f4969305c41e04b47883e10647f24b2f8dfe1be46264afd98ea31f42548b22954f44cc7dc83a922850a3e147932e90470a2441145779d5a2a9a195c57706550ac629882b093cb1bf44f24ae58d0e4a12560c64f28b51e6e182879a957b195492f4aaf8aea3522426c35b1099175e2eb896c843308648934a218b860dd45108378954f472c1c691cf04a23eea548c6171ec90f8e4cc89a307c6263a530c5750735288600f925a800b14b400249ff985e2c1c24f8c2c8f53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c4a08581097a067404688530dea3aaa1eac69501960cec1e6882a8197032c39e882b093e0f544b5482b92ce067c37c84bd015e243c1ba837712ae4a8c3fe87ff0fa248e44108ccb267a258c347894114ce4baa39ec0cb12ce067c37c84bd0d2a008400a837506ee220404b8849254613343ff868f24723b044a0449f815e243c14783cf11010e8e4b184bd015e243c1c594332479032e065896b004200541ba83dd012e063a065c0af121e0a3c44080cb07a6255a065c0af121e16a437b84bd06ea0ddc26d92f112c61a3c4a0826d10961cf49fd40af9d3e02bc06581b112ae230c4ba84db074625ac2d386f7093e250433f84bd0b1209b44258dc527f6259c39ec9711d55127e06580af036225d41d1896b1d3e255c461837506ee1a3c9788962874702bc06581b111860f744b3819f25da08cc4ba837506ee4f744a0868f1e0a258a1c9c8cf093e236a065c0af0362032c05785070a260f6c2cc427389823372065c8c31d3e255c05780b7004200541ba8377013a024c1ed896b0b1a3f841c589631da609ca057c0af1d8a0e8c39e82d70726006c287835101960f5c46d88d30df226dc0fb88b523ea20ac0bf88970646321a4dbc5b90042144c1908a269057016c1808e7c81970d441c984991d3e26dc46388db11aa1bdc0658321105526de1a883930932225c46d88d5064620ae960920111a51cf61d180af1d8a0e4c24c89b706a222ec4158a5d11aa3a7c4638ab70197032c45a42978b162afa065c0a70342016c14b80cb0e7a046c40192a2956f1bdc46d473d8e7a234c23188d694bb0c3c01085130b72289e643834b02fe3b3a39ec0a70b4e0a5c2aa873c936f02bc1d18351117602bc187882b07463b141c984991d3e225c46388db116a06a464388d50b4e0a5c37b8471104a20841a58a27117d1d6617581f6874702bc762875907451d4e0d483190222381c17c43a387461c3c283851325b10e8e1c9808b0042005404a84991d3e141c2898597156e20ac1d182950b1a3eea1d1c5070a26165c045837506ee25fc4db89390746268c3478a5d129a26ac33f939b1b8a093c9ee43a386b2029c26d819d028e05943a992390e461ffc08283a3115a4c944d54ab78042005404a929d0a0e144c2cb8021237a15da3acc351015d0f963ac83e487270e4c44683d7156e0d4444a4ab78042005404a85070a261a542cb834b14bb00842898a5d048e4a742bb43939df2223c387801b0042144c2878015012a0e4c5fe824725a205fc9188efb0d7e2bec55b4efb858215da1c9c3930ffe219c1bb83750d1e22241a688950df215921c9c86706ee0dd43478889028e126491c83929df3219c0cf84990dfe4a8c3ff92391df221e41bb83750d1e22240a3849907253be624c80931cb50e4e04983929deb3bd44d686ff13653bd637d86fd13553bae2cf8af49d8b02bc0108015012e3b1224fc49f13613b7645d82371195127e24f89a89da7008428986e30d123b3e12391ee99bb0dd41bb8cdc9d9719fc6e24ec98b4e2afa762c3751092141c28983510b39233e46784a9096a2682467c8d3093a233a75bceb7097612d44c54eb7919212b44694ea59fda3d640619152815f02bc2dc8ea48f9b4bec9a38834815f02bc4b383d71d4902be440837506ee069475b8499015e258c34789410f9a25d437c92a30ffe48e44618ec1811a4baa4b8c3770c7a18ec496823712bd1f361bb8375015e258c347894106ae137c75b84991102069474f89571d4a029c26d83630e061a1c46186f1028a1f344b886fd1c451f366408649125a257c085932c8f93023c44040af9d6e126444081a51d3e255c053838b1d821604057808f077102be3e487cd0fa2200c05783c09d833a7c4ab838b1d6e126444081a51d4a029c76092a30ffa1f443f883c10d9a20d44614ec18de64ab275bc8811d4a008400a80991d3e255c1ba8eb712c6126c1c5808f1fbd3ade1ba83770d1e4b1c24789411186061c34392d112ea08cc9ee4ea59d3e0f7c4408957004200541ba83771d6e3a9446180971d82258c34384c1091d3b06440808d06ea0e2c25384f11fbd3a964ab896b12ea0cec37b85891102008400a837506ee230c04b84bd011a214c7f0894107163a9275bc1a108ca228a755c46312e13a7e2e18e9e9d4b1a3c4b14e9f86ea02fc1e44e9986ea4f0274ac2351ce13a3e25b84a113513a264408287121d3a061ba88489ce32bd498b8dc29ccf02fc8f64e6585420a8a18dc31b0c960be40be9232844b140428682249cbf16241fa4d719ae23b4a727c6f1090e38e2355c6b30d561bc2724c1ad246538ee37e863e9c7317e42054e2d8d5a386a714c3192519388e0a284b3012636da58ac49b096612ac58a4dc5896a067c96441fd9c4607f46e24e239f2608547bb4e1f8ada15bc3784e0b9c163a6a70ac105060a4f12705cdb3026234f2703c6d92461381692d851b0ae647ba6ffc34f0b3537de2b6857325e530e625e8c38856308fc2de92f2854b0a9415890a50a3e428a311c6190c46146a6fac29716b537865d4828d18610fee1fd84cc9ba33554a494d8d8ae636326e2c2091f0d36d605c80b3073d0a7e2f3829e9b2f1f9404e4a9f82ea2a7a6c6cd17048601fc14040e18a6203826bdc6b913ad356608391e526e934f605b82809a6715cc21c4d238e064ab2029c5e700a5344632a93d899f3) (ReplayFast.packedGroup 6 0x2a41b584d11d01182e1ba83772302467c20c90528bd3169c91145ad8b5a02bc48c45ad834a100c047880302361e12213c3770c7618f448343dd87ba0f6c46b85e9134a051c2d68427135a02a44c884ab0c1517a61ba83770d1e17a2305cef51b6d17a64a785ad084e26b446b819f01522644255931e8b5b024c46b43dd9122109c4d680a9132212ac0d284e91006046c047878507b916ae1ba837709a2123a2b2d1e70669113e9629384884f0f5c05489910a2e141c1e5898109e2114c4cd844f134a33743198426889f0dd41bb93ec884f26cc054899106ee26e419d84b70b120fa68d5918f082e46d21eec0af12490f5602f8d3c87870dd442943938dfa15921c7c7db10622c72054c0a906d70d44065429f8e0e38320eec5a90b4e227c74f88a482cf0ddc31d88c281f33df407c4067834a019a0b0c3dd108d03e6874908504a23eb2054c46101f202a422d88d282971f5c3d7838b16924be20a4c8a5020e25da07cc0a901f2116c4d8412f86ea29ea096c0a7014a20d207cc0a901aa26b437a88ab033603541bb8375097a03e4266868f1296024c6e740f98a0e144c2ce94751d310356283851306ea1674056d475031d02a605480ad071e12d437c819f25461ffc91c80d501e2024c0b340d589ca0ddc21e84cd033e1be41ba837725fe024c33b94870f2d02b644b88d7015a1d344008e82815b02a41c78377015a08dc07c81a30df2103c1b5837710be24744658107278a04bc078802d087a126495188010ffa1fa441f87d126ea1dec06a86630cce150402680d90c16480c39f87170fb6202c38a87fb1be60e5c05585ab078103e6054838f0a0e00842898307015e032c45a88b901f2219c213870f11aa0d2c45f82490b2e08d4144858b21e503e645c80210a260d2c45f8249046a0a1c87a866121e102b60568305117502b60d186f906ee03e421e84992546200441f80ad1c2a22ea07cc0f1025e041445d40ad83461be426a836b06ee1e6405680d51176041431e879b24e24f6c09786630376035c290820f0a86012c078802d240610f439f849923ae1e3440592a30cb605843fe85ad27f503562f486070cc502b63cc87e903461dec056812f020a231a056c1a30df21354207837701e200b421e849925461ff4404812d01aa03e439f878d029202b40a588c702c318f43cd829f0cc505261b5837506ee1a3c45f885f1176052471a93da825b1fc424c802d081e0dd41bb92cd015a1a3c45f891d11764fec333879b0ec64f6c134853d01ae012410781dd01f21d143bb40ad88a22652054c8db06ea0ddc0548147028a26a43478952815322c40d189b90dfa02a424c92a30ffa22c41e181a309aa02b40578928815b0d6c39180a50162228a054c8b1078626e437e81a310c20e3c26a836b06ee10f407888db125a20043ff874d0fd248e41ea839302c2113c097812d060e0c1401580af127a24a411b835b133a26143bd80a9014a02b41f4871887870ddc08381050785113e1ea837506ee26a43ae92c7091e254c0c281870dc219dc3718357089e0f24057899d1306204c49443d5827e051c96389a8872712cc46d438f872626e4458860511b610d437e81a309aa0ddc05780cb12520d6c4878843071e0c1c1828903127a08dc4ce8107125a1ff41ea898501420294058889513064714a4043d586b626a41ea92c7290204fc44a80a50e4524b637e81a32941243e4028e82871f1bf41bb8663071e230e31e83c2872702bc21a84e506ea0ddc461848f0726032c302890e918f114449848c38c0a139433b88c7258e0e4c461491d86ee18ec31e8edc918f1b8c33b86e10df213541ba8377027e06140c3844f0792247425a889711ae22e446588c703460d6c409c1070c76204a48ec6770c0a230a409c5af1025243e1ba8377118619dc33f867d091e0d2c4a34907932a08dc49948cf94461ffa461cddf22e2068c44b48a3912a0f3c4c14881a236447c1d3912690a702e41e4483592fa3a7c48e482b871648f23f9c0af120d1f8e84c90fd04a23f320c5c18b0de11f4e29892568f930bfc14d81d105b2238c265c64b05ed127e05788de87e7136426b83f288871be43cb442580be4bca1eecc850f650f561ba83770dae1c1c24789a8878724f411b899c871b16041c643a3893650d2065c3d5079e0f744b384d5019625d4057890f06b6255c2d780b1093e258c66e84c30e7a230c24c895d027e05ec0cf84e910021ff43ff87e30fa21c8c91c83c307820e8c4af81070886042c451892d0ef203c40b083a908490e8e1bb823708b20e8a24fc3dd12ae259c057890f09360e2c66587d30fa21fcc3fe88c3106a1b0c2b243dd87b20f561ee8881011e032c4ba849f12ce09cc4b180af07aa46fc1ba837709963ecc2368fb48997127c4b384cb015e0f548df8fb68997032c4ba827312c602bc1ea91bf121e22040528499118606740a39302893f0f544b58881015e243c24f84990f92132a24fc881034a02bc48783d512d616a48df8e810b022afa1eac49f07a91cf61ba83771b31127e44083d712ce069424f8499015e243c39e8a4112c51cf60d2849906ea0ddc34789411186023498f449f87ba02bc1ba8e891a9d0f76010801501310f561e689568197032c46143a3925a041445140cb87aa1a54065833b07460f7444043a386ee0dd41ea869501960cec1e889570746)) (q (ReplayFast.packedGroup 6 0x1a8a032c49709221a1c26840219f6644b41da9144803730c46fa8a24802b01940108015003602bc06586ff027e117c06a88f711e6041c95c88b481970dd400a8463003623ec94e802127e102be00a80af04e6118c45540af802a11a403281dd003602bc0658351112e22c40cf82968037006c00a410b8a5a0dea057c06505120a4c24f40ad865a08a2032c01500ca006e056801b0a1e02bc06581f9065a08ba032c12d057a0cec056802100ca04fc05780cb051605244388273110e21bc431810b03a64e02145c719111a052600a87091a2501960568065127104b615e833b003602b428781f700420a2c0a4812d06ea3e0a0a4c28b00cb00542348463027e0af419d8021133226ac456864302164f14057874912421e54032412d802a11a4231845f027e00841e68149025a265c455810b03424d120a4c021034a02bc1bb891102922294052873727890dde05781a5245e1ccc08d923f1006210427484ab12290a2e00a846908c604fc15e833b015a008449c828b126224d44508107034a4f143a783cd023648bc497428b85161fca1bac015064a032a15ec01508d20af219dc01508d202b40108015027e117c23182bd06760f6c456898f13562fe40d184ab281603d446a433b815a0dd419d88ad00b6223a19dc01508c6117c09f83cd06750dd6450805b10e10cee01080af0676016c443888d110a21bc0d184ab03a613a46088ad28677229443188a91156227c0d284ab0516210497784e8857b0054231845f015a008444d88e311e623ec08281a30956502c07a88b4815b005418a801501961c2c05782bd2536375405642bd802a032c18d80cb002a1c2c3258675057a08c2139c4690029008600a802105fe1e1c065413f88ae0052097c701292902a604582351f31008617f8015004208bc11880af2382032c15a831a8043005422f80d501520084289824710d623cc05788e7002a0ddc94d88df046a0a1c85f90ed21d61f2420b841921ce43d415f901481ab07ec94e80af25360dfa056c64b05f502a61a580ca804b18f4267401581aa02a400a80ad002a009406a80a90a2e141c097863309a209ca097c02501aa04bc09f827306ea0ceca3a8fd101260d3c45f433b86ea0ddc19d94751fba0ed435f91a086770dd420b94750d7e0daa139c37506ee46048cf8417234904fe01280d50d7a0b443054025804a00561eb8014804b03540548025015b126419d8cdd04e50096097837506ee0094347894b015a0ddc1ba868f025e22fc0cf873d027e0f7437e84e70ffe48e41bb83750d1e22fc0498164815b0f74097837706ea0094347894b0dfa139c3ff8821002a035405485ab12a619dc36b86e30c1a1a742c085de804b00541e680a9004a02b44bc84c907ba1bf406a80a90a2e141c1c986331306183433e83c323210e4e097834f128502b6097838b128e0d3c1ee84270dfa139c400883f002a03544d4947701960bfc13583dd0b5a2222012c9a1071625f200ac0d5004a0ddc1ba812f129a1a3c4d184a107ba02a446a8147072626ac00a897f0716114c1f1899908e61fd43f484650ef622b200ac025072626ac1bb8375025e253434780d501520f4c0108015012e13c44d184a1015a114c1f14393804a0ddc1ba812f129a1a3c4d188d501aa12841bb83750d1e50ec4d142738e7e12dc46d416ba2c23f1a056c37506ee467c8c383a91fc9009606a812f072602b40b5802519ba251c250844f0d7617a2012c499015a0e4c06a83770d7a19a413980a9004a00542d0427381e20f7437d812f04e61cf44a588bf027e05ec0c38855011202340688878815b0e4c2f6837706ea1a3c05480ad099117b61bb83750d1e035405485170a0e0d3c3198e8f0bd30ddc8a99149082e44c22d0c4c908ca0402227c37507d345442769140872704bc0b58289015e032c1a6890a867712ac25089a082d702b406a80a90a2e141c1ba83770c660cec0b5868f1d1e131c2c6837707d105ae28b8507015218cc1ee86fb01aa04bc1ba894b12a612c430685892352465c8da83c3098e19dc2d540ad8a0e144c1ba85990159035605480d5132604bc4a2834d019503560b5869501a905ae054812f128a0f7437a858f06ee0dd43478987094a262c0b5844f072505ae05488c8825f02a4097816b11910f0e25883a7119e4fda1b5cd65250646141d78fd882d70f0c25b83dd0c1a145c28380a906d618cc012801506ee1684940810108ca05aa2d0c4f101520dac268416b825e0f741e188d3015223243068eb70dea19fc2d08a470d4205ac2f945a1825e02bc11a88b8899f0c143c843c3825e0dac46d416786ae1bec2f4412f82ce19fc1b580a9025e133c39f85170a0e18cc1ee83c30e32059c1ee86f5028a02a44c5819f13ba1e5c2c080890cb50f0e37a837506ee18348d291ad23221a841d48419140e21420b3c36b015204bc267873f06ae0f740b389a90d021d744d886fd072617b43fe85a10fe232e44c183c30cc51d7605489931352009400a837708ca040445880f50946114c4ce473f897a12e44c9471986d60352097c71906d61cfc0108015012e0f5c097473f87b21c661b580a9004200541ba84d10b5619dc3318719013a212238cc5070a260f6c2ca46638042005404b865b0b0205141b583dd0152198c4c589b1111a12e437a860d1b45198e0a286fd033e18fc4ee88948cb7) (ReplayFast.packedGroup 6 0x8d4052826f05b6135436789af249a0f444da42db80460d6c0e181bf02f2040c16d826d12750b6e0df81c105ba041416d82df115e0c9c861426f804608d43c487ab04de1b3499342dd80460d6c0e181bf03820ce486087ab02f2041416e88af064e43da1c6c28700450cb634a828f837a070462b832c825b022c9cb40a990d20a3c44c81a10152240424880ff00460f341e588fd025a16a414b428f916612a447088690046070c00f81bf0382004c045809511d60d2c19188e5046a3e6c7c682d91f3902a624888690046007c0e08013069e239404a80a9116509ae1db9134828f0694064412d804626bc14788d081ff198c2be80ff025a259446081a500460f9404587850236200c9c38973127e1a243a3412d8cc615f407f8023071a2524468808b025a0d340ce8785133e26bc39a814704d619f691c93e6871b007c00980950046198c2be81bd0382069433e88bd050e04b41a688cd11b20e34684467d834a008c1f2808b0f0a046c40193870cfa0d444a8467d825a0d344d343e5834a008c04583e50f09198e2be8875069621f22bec57d02c612422bec01f0026025407f80230d0215f433e866311a208d43ba8a6a8cc7008c11a80231b86198c3c4468181fe008c43288831116067c0a282351b861e243c188050f4a4c9c36184ee8afb03fc011857d12f6234411a819d0116370c98b87848afb007c00980950afa255401182351ce2022c460457d80460d4433e857d11b119f601181c101522312331c6f9141515f60458e94893f50cc24f40ff87ae03fa043c0870afa091232dc1a5148d18269d980d0870b18241c2464381b20fc22afcaf714b62c2ca2a8b0e8abb1b9c36d867489f3157c27c855c802b00547024623802a188a112c015044918a600a936e8c170054345414f802a053a2f9c01517d117b600a8bf48bd3005452145c3802a287a2d6c0150ea10b8e00a82e28b57005463f45a1802a47522adc01524b5152e00a92a48a7f0054947451b802a217228cc0152491145e00a9236822f005408b4027802a009a289c0150a35052e25285a70b121bdc33e814b10a21a72273c4e7238d143e3908c9114c2300a283c25704b23f5a273c25704b23fca267c1c3037e0c5426544a9838606fc189928c831706240c54443833e110a251c6fd2975127e252882a8213082c08442a98d0e29f20a6c14d0551127618a8e6486ab0d5445343198a62156a14ec31919a1045608a829c89232b64011447380f630ea22ec01504ca008c950444f86b23a1a213c49b28750a36146884c87c700f442d43dd8df214fa1e1c5f50fd50e4e25c87a882bb086c0ae4377833628a219dc08f0b1a20ba141c93f028a2302135c283096a09aa141c8cd093a2342135c4a9133d02b6a138d4c804702b40df81c11b62008a0b1c1bd037e08aa011c0ad02c6008c13583de84db0c4417a426b837e07048fb4163817e170c14140238a1202b40df81c127f21b8c13d81870a322884278802282570e2c3e640238a32008c0de81bf092a116c2328453081636141bf822b11f223c447a8899116603d425140ad815a243207fc5150a1216640de81c118ae15da056c26d113a04ac46e80ad12460c841a88927116e066c07f87ff14524b0448d40ff815a248c1a889270dea0cec484867f116e04ac46e832106ee2414136889d060a03fc0de87a510424cac34f8253049e4212056c1bd037e04ac05688dc825709b444e8377120a041407f833b1212008c0de81bf03820c040b1826b06a2249c45b83c307c60e4c3f189d501e251841ee812a87c70ddc482826d113a0c041e188b706a2249c082833b121206fc1688629122603d425d9009040204aa1e1c8b704da227407f81bd21320b443148ff901ea244a135c32502c7058c162826a82c7248c1bb890504da22741a88927116e20f40b1891286ef0c3c0e181bf06eb0bdc17a86d91ba909b60e181bf04da38a4482426d865e0c8c45b833b12120d44493867f124606a4643891f0df603fc0de85090a2a06fc2cb858b0d3e212c3d18b2504da41c416c909684db248c0d48323190e247c37d80ff067624241a889270cfe162c34f884b0f46142428a859704da0cec48481bf116e2c9499582d904964342136c1c121f6092c893426b837a06fc07940ff916e03fc1a8892681ff0cec48481c3037a007c0df801301fe0dd444e819b06ee244c1e180f1064a132c48283dd252e1d6c428826d123e02b413588dd10da0254180808b00b63b921eec4b508ba246a1e1c605064a0e4e0e181bd05a90dde30281c3037a103c6c2832505a90dd619780ff8c0a070c0de89230c1a244c0b1889d01fe0c8c16a4163897a066c49186f50676242433f8145038606f41ba88dd06420b54078858f02c50dd60cd89230dea0cec48481c3037a06fc183837706ea2414688830f122e0b54083934e86eb0cec48489230dea066c1bb8307020a0dd49a543778cfe05143a4874b0f4648e4410932b02ca0954351412b833604ac94b437580b621b40d6833b1212116c3aa891a86770d340de81c116820cb63768576825b055409642bd8d4e1b0c35242a985520d220ffc01503fd0a2e01d852d24a109ce335866f0de108a603e930683bb176c2ee85f083a714c4291908e8293191c2a5413f833e0674515412d83860704349834881ab067443e40cb833e12cc50d40af896a))) (q (q (ReplayFast.packedGroup 6 0x108c5e4406d8016011c64d806300a20804693822d024203da023c26d030609b4017806300ea00e40368051077e011c10d813907e23902036c26d005e06d403980750072137c271838d1ae633f4729837100da0e5c2148e5901b2014414780ac872f01cc2b2838d99fa0974735426d996601cc64783a9076a32fc6bb8cd680e701cc092c07500720f442148cc5086a336c2f28cb30016326c00f80750072137426f8dca80e7002c031807300a20a3c02384dd09c209b414d838d077e03dc0da85250436353409287690ede1dc43ed839708d60fc632c9430872f0dc403a8039081e10d42148e6f1cb2065406c83f10ece0e5c38f40f780ea00e426e84df1afe148c217840f086a211c6d387b705be03da217c0750072137427084df08d6131c32c86710d2a185c6d3429b80ea36e401c426d80a20a3c031800b024204e41c683bf045a086ca178d4c845b01d401c8d7f0a46161c6c8842f1576369c2548d74840301d4639803880e701cc0058cbf1ca6362c0c1c051024b14c4147821b088a030429884dd09c6011c10d8d4d0ed61efc644406b8f7e3272031c06b195a002c6bc8e2701e2014410d806301c2103c092406b801635e46568075007213742708d3b086e01ac23581211c4e060c0c88e46836f00bc718419180a22dec1008d4c830701d401c8ce31c66105c070821b00a101ae32c802f00a2011c10d94308017002c1e88075085200e2005c2c1001638cc03a803909be137403582c10016391c1e8840f0bca389c2968437071a042c3db80f7903e11d2005c18303220f4407b800b0b96103c03580510c1e088c1368a770e6219843dd88471cdd064607b81290c1d03de0358cdb00a22f94330806b19b60f442078075007210a41c68cc50bca1242005c3d1081e01ac03a803900a2183c0058661085208b2005c60f00d61ba416086dd0cea01440fd85cb07a2103c0c881b7025200b414d82b505f2388454980d705b203dc00587410e52056214dc2c10c1e06dc094802d00a207ec2909267269a002a0dbc051008e01ac0e581fb07a2103c66d8521036e002c1b78ca30536329c0dd85e7196a155c41885c70b9a202c6e98cd6853701440358cdb0a42011c0fd83d1081e0a6c23685e5196a0dce40b8832836f01440358cdb0a42011c30781cb03f60f4420781b707ca11b41b985e5196a155c418880b0ac2161473b8cd687cb179c16c8d2b23d232d2116ccdb1cde3aec06c822c87a301d46e0803883070b0403586e90dba19d2035c075007210d403a803909ba137c6ec40638306064409e806b008e01d401c842f09ba138401d852307a2018c6568cc5041a10641f2846a80c700ec0c18191027a011c26e84e1051e083c235865924c2206c39787b900c6211c09484191c65159603a8d6d007112a62968e54892332cc9258cda88db138426f8ca71ab63312100d21304010ce6299833887cb19649ae837a87a301d421a8038840300bc025820100c50ede08488468757035c07b426d844600b4031815904d90e361c6803b006232521c6cd41005a32ca1adc2d90ff10ce62b986bb0b2d0cb6526829117090b7e2f285e71b222aec6ba42dd88be118419842db814e169c2c5944884df0c84643426d8096002a104ce1b03ed06e6083937682a71444282859882471aec2cd407582a6048c26e84e300a208241d2826f07be03046598de51c9a013403a8dc90ae6166429a815d1afd01d6028822106e2138426f81b900ea092c6bf860f0a6a00b42cc80610a221c9c38a80d301b2103472c41539aee054a104c05102461374271826d1ca63a8c1d985231a0e0f7c0608cbf1bda08841048dcd0ae64e9c1328599175614cc0058ea7009a1074406420980a2088429189610496002c0358d8b009a3a9c30784211019048e10484e309be048c1cd8e530412138c26f812307360ecc1338d06851f012c026800a84130a3c1ed8208851f0e941d58e6a8507352440e4209875a026c6af412384de15c409185731b9a37b4104826787b6026a104c24d1a0d048e13783ad1abe0e9413785731b9237940918041049635fa0cac5e50bce396455d8e0882470e9413785731b9206e46f2819525a2142c28885150a96171c26e84e109be0f6c7308099081a005c72c846d024639bc5bd8267179e12c45ea412386e20144023850b0ac214842f2880b0eca20543f08559024607ec10a82090c1e07d4836426f82a609b475183a51cd509b61d883ab1ca5054e26f84e32482054c73583b719f9054e1d883b31a390456162815281ff173c0f08ac10392072c08a855b0c5102be37b858b015d035665c87f10ffa4fda062c6270c36144a054d40704461592027c129151d007e298803d082e013a009c28f015207ec24880130152008c0de81bf03820d3c00f88bc80270d441a780d5050602a40fd8023037a06fc0e0834f0922004c43a801f846a42fc83982011e4d004e1a8834f01fe1cec00f8013012a02a40fd8491004606f40df80a5011a3dec0628f8e81ff02a40fd8491004621f4052826f127d02a619680a911260d4443e40a98152007c00980ff06a20d3c04a82db071a008c052835b038606fc0e08283118224fc045823504de33ac7cd8f8d02f20b7c081826d12550b6e0ce88c081ff0cb407f819d11b103fe19680ff12a20d2c4b940ff865a0e3405480ff05b6051446c42db8046) (ReplayFast.packedGroup 6 0x18a415242b1955a3d8412d9002854b13d411882c50a721e1427382c31de20abc19482a5016e03440d7930b1c32359c8f88cf725e608ac0f181e103ca074406081fb04ca008c1b183cf0e421e54158823b0a260d4c2f086950a2e19ec2078615106e20e439787b90ee201841bd8d4d009a426a3cac04504ca008c61d802701de3bc41b1867b0f2310a4424478998da2c6463482b318cd1e1611882c509ea0c9c161832925e611cc3f2822b03c607840e880b7018207ec132802306c60f6423b80270052033c1e787210cf6103c228811f00a20d041a98157098636f412c878381c2464c7a6815d22fd1dee15290b921523c4c37690a48cf70a94235843f0f0e134435b806308921ddc571867b088a096402687830f0a108c8bf467b8ef62b8c33d90a521362db485147879b7a09643c187850ee603845838c2f0966463a3c2d1b71ebe4cdc8ce4783a0c63bfc99b90508ef742f478a90ab16da42ea3bbcbeb18662a7c3f68c2e8eeb0e343b9c4230842463a3b6c56f04e51dae6c6827c8ecf0d8c13a87411a2e01443b2c01d023d1d76125825701c23e7a3acd07d049a3e1a3aaca0d052a2fca3a8c29514551d3e132802306c615cc13b86a68e97294c5258dc513c513d6118832109e9156650989cb0fda292208bc26500460d8c12381170ab11d061a080831a2d15661a0805089eb1d042ac823105860abc1948045026213d40c3818d017e117407783df08b6114c0a9859b18362b9420244f58e8208c41938329026208ac0f181e103ca0d8c8f7874b09ea114c0a9859b0cae1ab4031474b8b361ab435a834f00c6345c0d9801d01060144226811e8e83156405b80d1035e481c90e8d671bee030411581e103ca0d8c1e785990b36355429986ad0d6a4bcc60d8063092a166c0a99207046207ec1618329069e195c68b801d071710fc22884490e820e2c4ff825701c23f4a3a0cef10cbe0e347ff8ae3266e095c5a38fce8ab31d042ac809a8e8f1ab435a80628e8335543a0809a8ce719b433980628e831f949798dff1a2d1cfe1828aa28ddf05fc0c680fb02791b7e36f86ef0bbd184e30982e08e7b00c4291927e8d07167434185128e77074400385c303f20bcc03b47398e12031439bc5ed0ce91cce099813700a11ca67728f911f92012c7e043dd96a62cec56e8b8107ba2e22029c6610a42014a147c2e5051e1672393cbdf15de2e847658bd68e3f051422145eb93c228745248a5107ba2812025c5eb0512012a38dc08519151c667368d668bf317042fc45ff8aba17fa378cbf7060a2aa2376cd93108d1ba614886dd81162b42367c5490eb1186638185df1aaa04c429f86190ab91aae8f683de8d4f01cc2cb46a5871a04a457146a393860a5455246a18a320a54508469f850e2e3a34ed019203a0e9480d468b83a2001c09282f105ca144a342c4cd09a2182ca12465d88a2112c32e4681988a2c342138c3e8cc7195408e80770b41184e30985188cbb019426446138afa0a2430946299aaa184230dd17b22ea10848214613860a2e3a308c1311bae156a307c4951642440c882866121f117ee37086d70ce90e2e2058fff185e30841c58c2c893711a432b438b8716126c85645f98dce1b6c6aa81310ada524c31186748be34b3c1ef45eb80960a545d545cb8a6652c22d7c5330b3a15962c9870300161aa42b245ada66613e2039c5ed00e515666fb8598850714941418c9c8097012c2a182210062148c3b98559050e385a2c2c07503f115f65d982891895159603a85128ac3424c8b791588abf16bc9bd45579f0a4ee4846451b85fe157a28ccdad1549138e12c824f20f5094e84690ef04a64542270c65d27ae449a26fc5732841137638793b08917122c0c544918396167223ac17f262511be1b0811100a103ee07d80fd08b911b60e282e7042608547ae405780ae0154028443b843603820acc22302b110be290873887e314c480943d1884603821dfc52d25650e5e21187b1249e042a1c6c38d072e416c20e9046872f1044209904e871b2ae483043738d5a16721b8c64b21010d7e33f8dde85cf424c8ab821b1e79077618885ac8017002c0ee4273801609ca172c00b1c3d0b7e0058e4e8537002c71c428f80161aaa136c00b05cd08b600582e4842f002c5a14077801601da100c00b0bf106d600585f0832f002c6214195801632020c8c00b0bd5060e005835e824b002c2fd40f780164efa06ec00b0d0902b6005851a80eb002c935407380161462036c00b01b9018e00586f080a3002c0cb404785fe1c6c10887ee8073051433f8bee803f14841b98612801704940368063008e002c10b802f05fe01443e9876f0e5e007c01c812119a63a4201cc6dd0dd202b200fc0470016085c07084df09ba01d401c806d098e1a5403182ff0dba1ba400f842300e60484056c67524dd01ce3e9876f0e5e00bc03a803919a639ec6718d4680a3137c26e8075007201b4263869500c6011c0058217005e39bc0ca852f038e1db440f86110cc20142036c063008e002c10b80750072103c21b80e11a8239bc094804700164eac1478050803f179400f406380ea00e421d80750072011c005821709ba137c03180e1081e3762031c00b008e35040948190801701440058c9b008e0a6c69381290459011e00580471afe01cc005804719ce326c031806d0cb219c42378da705be)) (q (ReplayFast.packedGroup 6 0x1d3a226c49b15521134627449b895a4b22226c65b0fda2fda1fbca2b25fe28c208bc231058a0c9c1948321055e0b0c115827503c607840f280e704ca008c1b1849b089a4ab436c86d70e1a1c0c0d98afb047a08ec1a08051022e0fdc318851287ef180c07b83f7023d045e956870d036609d4956870d013611ac0228116889b039c1eb874106c608ac13a8231064e0c8424d81b300a211342fc82c3058a078c0f080e70b7211443b3811f069e03dc21e83cd18360fea226c231058617c4022849b064e0ca4190822b04ea039c1eb81b3089917e6356834315f511363a0836300a215cc2dc846b022e11342ee823b00c61ab41a945f18936026a28bc2010879126e1ed80e685574bcc36d8e0c854b188c2ae40e781ce17e4152826500460b3415a81cb0392184416082cf01fe4bcc13e91ef03ca02ec22e809505564b042f840a98cc202a2155d1ef08ea47bc0c3818d01de09f40e892f304ca008c1b1849b08ae117c15583530d4604bc03992750a2e0804759857e85570aac1a486930809126e350862908b62f8c278861a80971a94025825b093646da025cfd91fe2012c77744c5a2da45a47a2806b22f1126e872919700963d7a073c0e7064208bc073834b24c60c8496081b104ea1aaa200c7c91c3a3f0421187ba87ff294c609874a847f078c0f281cb04ca008c20083ff0b8608fc289437d9e82457c8b491671f8200b41be436b96524f7c63c418f871a2b8c094861e81cf039c1328023054a0b0407f81cb0c2207242fc822f03a2079413a851706d6131423082a5058217e40e581c904ca008c30880ff01ce08bc0e8827503ca145c1b584c523d60d3c9318363031e212435b80630402112424d418f86d60a9416081cb0392099401180e7045e078c0f2851723d60d3c93193cd0bf221240c784c88f2f465c33091928e0b1e5c2798fd90cc23f52279c41908463f9a262c2cf05820b341b184f30d461b0421484c48d471c043828628898b10f4262845f0c5113ce8f58be30fae1adc27980630d461124100875581ee49a2351d1eb17c61ec435146298d462f2c31487548faf1b0430d87010d411ec6571861f02521e5c12d904d20b2105c83347979ed23dd420b8f6c86d70a94160822f04ea099401181cb0c220724166836b26161f940ff451b8d6e018a1b5c36b054a0b0422f83d901ce072c1328023069e498c07f82cf0c2217e43d8840f03f63f2c28c851b0b1a024c7eb8fdb1dda1e5c7f747bb9f823f247728fc30f2f1884035436b81ce0a940e5826500460b0411781e50a2e18441b187970d6e018c24c81e3069e498c07f82cf059a17e40fd83d90f76080422492690cae196423b836b18022c1c617809315f10dae7e5836b0fc21f5c0498a5a8faf1f5c2118ee71fae3f3c7ea802d0a4e499a3f0c7e104b61f8c09484231e991f8e47f90548fc31f5c09484231dcd1f5e7b48f73074e3daa3e4cf6704b6410a3ddc3d903924f3426447b18392365a3cbc0e7054a072c1328023058208bc0f285170bf20b3c36087050e0249d413a81e3069e498c0e482b5059a0d8c38c879708d6112c02880cf10911e5e0e487190396099401186030a2608fc2e180ef08ee3862352d0e504b63e5a279c4f3036519ee35280de81cf099401182a50582072c308822f0f2e1f243d8867b08d2118c073467b854a099401181cb0c221e5c3e487b1058208bc0e880ff17961eec15282650046072c30887970f921ec45e5867b058203fc16785f917c618343eb84650d4238723ebc4d10f911ec6160822f03c607941ec87b10f9b117c26847c98f2e0a94160822f0bf21f2423484630f9a039e13a81e303ca0b3c0e582b504ca008c1b18353036608f411d83410686014428985ed0b86039c30147cd879e1c8442447c98f2e0a94160822f03c607940e88265004603fc16781cb0c220ad416685f906c61ec45e587c90d42119493b84590e261f342e1823b06a51f3600e810d187603bc03182010cad1f2630d8be30f771184351875508b618a230dc61b04b63f347b384211f8d1ec60e582b5059a0994011836307b2359c70c871306a608f411d85130b86080407740df81be1ebe3d7841f084245aa3d7d165084645da06fc0df206e1ea620e903e8f2f0a94160822f03c6099401181cb0c221f9423b85c28f0b1e143cb479b9dd209347944797a03e09347b847958e9e1084561841f02523d3a3a7c74f0076108c8d98f5923363a9499b474f9e9246348be874f1fa51e1642b8661049a3dd23a7c02b01864cda353d0f9049a3f1a329cf67049a405a2fcc653045e079413280230bf20a94166853506c60ad40e487850e9e117c35391ef0a2215c42b78457030e063422e80ef080a481c24a4785854a072415a8653045e07840f28265004617e4166878523de061c0c6845d01de166c1b186ad0d6a018c1008ab48f0b0a9429a8cc68ea3187c32f86612501194e16082a48c9f194c3278512854b08c419082a48e5f3c3c1258f288c17182c2dfc14f092901ae0268847101a1ed414a806a8af321fc2df42ad848e144415644f58af2018a152c23106520a945e5822b09ea1cbc0f081d104620b0c16283270562139c35187550c52116c5f184230a0d1cbe152809a8cf728c414a8c4c8c531fb43a88c448a0f141c76845e18896180a29cc26500460cfc11e80c505a90a960d882650046) (q (ReplayFast.packedGroup 6 0x1abc35b80630c6a195423584c3039a0d3c0fe41cd85261a0208ac027276607341968027069e498c06f8db3276601ec04e8041005200fc0e684730112030402c823307b209d408a846b081e130c6de825903da1e0a08ac13101be36cc0608363087e045432a845100c61adc6de82590f0e07b610a8ac6839b11cc03d80df1b6602dc1b181cd0e0217c402f8280839b037c70581f70a163332013c1ef06a60d0c11d823d01be36cc05b805904ca008c1b180d11c3206bc1a0849d02621c4c0f6806304c219541e7872108aa073442483fb004d1156318846a8683037c6d980b703de03440d78059067e36cc1e787210f9a212219fcdb3066220ec9db8fca83df0d4c1a18341047608f419f80df1b6602dc1b18477013a4ecc020803f08ce033c02884550c960c5417b81ef0a71115606f8db306c604c470582f308aa018a233c0df1b6602dc132802306c6033c028811f08ce0a0470586e71aaa17042ad80c50bc1119e06f8db306c617c422b845587b21c4a196c64b062a04ba13ac27505262d2c5688b5f27422d8213acc3f161a312c1598c44832b1c040ca426184ca008c1b180630502193c2a481f6835726f414a8a7481cf16e4132802306c61c242f6806280b315cc06f8059069e1ad435683511a2e005c07381ab1b65039e132802306c616e42c980e717f906ae1a78d170176005c93187410d5a1afc24a83510d6a15cc132802306c6017c6c6806300ea07dc31a82f10d9e0bcc32782a300a2164c0d781ab052631146258b0d012641fa0d5cb6103560f3c0fec68116962d7c5b2816716b106ae2598ad080b315cc11980df06c6166c2ce8e1b0b7214d4299805903620d2c1eb870f1a2e2ff4612830f06e208446438199028206ac4f98adb18722d420d5c14325fe023c33b867f00c62b3c1788a1503b1050e4e893dd13d505065708b5713f20cb45c581451c75016602c81210c2215cc2ce85330a6a141428e859b0b72386c3a085810466037c1b1835301360cfc1a185dd00c618d40a18141052228c44ec8a2b012612d437c81fd03b2074407882d505fe0c4c5278a0c82832d9c0a08b60828706ac23384550cae0c4c23782752519050637c89ed15a212f431f86e9270e05040ec87ff0efa1f2c410826107760af421194048197032c1488a17138628c4515867f03462ac2065cb6716c227b45a584b1034a4fd202cc3530686166c2dc83630bba018c2b9859d0a6a037c02c85f906fd01662cd86110ae6167429a851d0b0208cc06f8b6700b20f5c5b0405981361be44f688ed11d22b44536863f0dd24e1c0b88141028607643ff80cb23721df402c8715241e0982308c3db0b3517e610882eb0ce60cc22f8c07503ed13ce14a8b5284df27cc14a8b8081df067c0ce89f281cf018c03a864f03ed037e07380df25a205fc13780ee89c74c7483b449b8eb2045c035872f1e1a0eb476d41179f02093483c40ef81ce045c07792ad0e060d4a203cead01121dec12580e121fd0fde1fb8421083e465c12c90a687ef138c3b991b483c7078c21e87768533107c1c64125871a108c94040ef81ce037c8fb81e525a2015405d818d030e4bb42dc826500460d8c56281250e06152c04d8201047e03bc22e85c3008908fe16682c3046104961a9811781ce037c8fb81e525a2061c2dc826500460d8c08b870317f64ab4092854a822f039c06f92d1030e045c95686d7158a0d220f1c5791ffe092c12c87732211045e08b80e701be4b4419386ee822f045c07380df23ee0794968818704ca008c29a81e302dd045e07380df23ee0794968818704ca008c118811703c60abc1a441e38ade1a34289411781ce14cc11883d70b02037c8fb81e103a24b4402a80bb031a061c976826500460b0c15783290a9a026c0228349004e19dc34980ef099a0f8408b849b1616311c61e8c49012627945ae4117887e11441fb40ff8c9a194428940df81ce045c06f83510b7208fc6f440df81ce045c07f81e30e064ab429a857304ca008c2dc83630d5a018c2f685c707ae0f6c1e68c1b0d5a1d0435f849505fa048435d82cd03f60b041a784611a2e116400e8407098a037c571838d0532030c3828bff09e649ec94a429980021cac3c58298898b2c1c6168427185d0ff64ed8a39084e28ea0f1c703255a14d42b98265004616e41b186ad00c6193c160834f045e47240f281e3002a19343b384f707b606ca07fc117059a039c07f82c1045e079493b81c9039617e4956870d07b60f348f5872109890df63e483fd1c3a108c1be44c584ca008c200c685109108fe29a8cd881ff045c07381cb0be21c240738117058208bc0e483d70bf20f6c1e691eb0e4203fc11f879108d50ff63e484011c3a0df412d852d098908fe0e491eb047e1144263884881ff045c160822f03c60724132802301ce0f5c15a82cf03ca072c2f886d90dae0ff42fc83cd0e420f6c8f580ff279a3f2c50886110c372fc439f8c468c2306943088c271812313c06a8c408c231bc47828aa087fb072c1328023047a08ec28985c307fa180a2fcc117039633622f8ccd9255912b65158a0d145e1fb44e1449b895a126c97f8aa8895b4bfc627449b8fda056c5f64025945628945068a2f13860094518444d8346270a06ac4b101a90fde11882ff045607440fd83f7089a30bc97f8c34889b11346248bf1188e2a8c37a8937096e) (ReplayFast.packedGroup 6 0x4561448ae681eb008c74d80ad05822b1465282cf008206f4044802706a639b41a486e10dae1b8c34886930cea11dc91585ab07920f6407a846101960a245d38bb52802052c5d640fb8d3a093c61b40f586a6008c74d8ac5004e329405680411cda0d2436b8691059e0b043708675045e072c0de868d0a2607a423b83d903a2001c05e81eb047e039e309811f08a2112c30f8776815b008c74d8231062202b2065d09d0af902b60118e9b0456009c6528231015a039c06581d1000e07ec02f834f047e0c9c19482c50af200b49d9847703f2142c2a4805907ee03d41ec83cf00f2055c3bb9235055236f43798259080d03d60118e9b194a08ac11880ad01ce009c0e8800707ee0f6405e877708a2047a073c1d1000e008c35686b500ea273406fc1d1000e0bac18f813100c5032e2f182591d6102b601380231d3608fc11582310622166c1628329064e32941ec83cf0e2607440038353276611dc4e6850b00ea48d41a281ef017a28dc0f140598d5e146a013c023194a3a6c0658e1900b2009c02f834f158a08fc05682cf058209041219291045e005c285857b0faa07e442c8195240a18d436c9275093232941ec83cf08d60aa434082890afa2eb45cc8167174d032e02c802300f60d3c12040bd819e0334028405980463a6c02c94630196008c74d805903d2329405e83d91ace009c04381c103961002065c0231d36016405680bd80f628d4020809c80b3008c652805907b2009c04381fc815b009c0118e9b0462021c0fd823f058a0ac4273850707a235c202cc0231d36016404acaf1045501660118ce10a16273202ac2891751009e0118e9b0ae64e94a078243002e0d0c663859b0a0214d46aa86b5045608c403182eb03f1008e013805500460164968817f061e321a02cc02306a2008c01380f50b36009c09891ef031a05fc979805500460c3c91886d905f20ad43004023804e01649688055017a037c02c83d7004e4bb401192ad0e0607342c792d1030e025402a4023804e01649688055004602b405ec17f01f61de2011c5b904ca008c1b185910e06164c35680bb8c9e018a056c581004e0164968818700aa4bb41eb80df012b073404a80cb054215341a4867725fd02565b082911455016602a802701be09940118db325e61b9c36d81310b8216f418a80c50ce9015601380df00b202b4197813104fa47bc02a80bb0e1e37a408a80948177037c02c8027015a0cbc09891ef035e02ec0c680e7017a3ab49838ce8817b02f438381158d5a060a056c0df00b2009c0738db325a247dc02a81f70a0206bc2a4850d06c6045475680ad01be009c02c80e71b6647dc96880550411045602c802701be026c073c363016e36c40d3811480b3009c07380f500b1060e1b1827d23de01542f840bd9772374405e414380aa07da07ac2650046437c0bf827b23de151c2de80c52635016606f802701ce050c098827d23de074402a835103ee0254a5a8bb900b23ab416082cd059e4b040d582c1296a0cfc1be824f049a1d8204ac2091bd10166013813123de02ec06f80e702864c1c13e805503ee14049218351177215e4a5a805903a20254a5b802901ea34d422d818303570a4414985588307037c71f86f5004e0984127840682870d8c05b8db1035a045613f822d001a1c62073c02701be04546d991f725a201540fb85010a16050c38480e706e64ab20a1c02701be04546d991f725a201540fb85490a1a1404198814306a6009c8fb826500460d8c30c80ad8d5a02b20a1c0df10760cc401381151b6647dc968805503ee15240c385b90306050c07c8209056a4ab436b83488287026c08ac02701be09940118363016e4bcc6d8827f0dc63554006855b022a017c1a941158e320a9c1a4405983560a4414989ca804f009c13a80590ea60adc14e4059804e09d419780df0262016416681af069633a4140810f03ee14042858c51013d0166013805904ea0cbc0988de901be045467b835123e2088490e82331c7e4ec41a58711028609ba13ac02700b209d415c81311bd2009c13a834105731c2c18d82b906e10d0613a8027022a487411980df296a0d4471f94b706820a4414989cb06ee1b2c9a1437786ee1ff43d1834b265628721a0c6cb04c1050ea5b93dd09e6050a13ac027022a487402c823301be09d438592ad06a238fca5b834105220a4c4e58a130602117c2318d3508f24d0a1a0c34108c609ba1a0c45f296e06ac69a80f506960764045814284eb08cc0988de9296a09d416092c1067e0a4414993431426128c4e5433f85824b04a5a835104c109d60988de919ee47c41108351296a38fc13092c108b60b1469a860d09cd09860d5826f1c7e52dc1bb87fd0f460d2c99593bb052a27aa08ac115013508ee1a58b52822b06c4013c02700b24ab438181150e1a0f3439081fd909207be1a981ed89a21334214868e839b2d9c1488a30835f03ec1608474822b099c013c0df1b6602dc013930b01be36cc01381a700f6027401f81af0ef204520d7c0df08d2382a08ac0df06c636cc0138473276617c40fb850b08720f64234834f0e25009e01381cd065a045406f8db3079e1c8401381cd00b2037c6d980b701a206bc6b3836300be0a0438088490d5e115c22f80630be213243228019286d073606f8059022a0cfc0988db3016e03440d7802706c60f3c39088490932))))) (q (q (q (ReplayFast.packedGroup 6 0x327408b4025800200941a8870f064248c40bd819906ba34b424882e50ae215bc288853519b2386c167802701360d2c96f823f27de07ec2c0801300460f34342849501aa192422f840502060a1c04780ad1ede2ffc7e98fe501f63fa4290858682070ff433d89cf139234244e340d5892a009c04d8023022a11ac207843d07c2103406980d5050e023c0568f6f1fa603ec7f4852321c1035624a802701360ffc08180d5024e27244ef8a4d097a03ea093c495004e026c3078b21046a03ec4e040d5892a008c50180d5137d0456013809b004610fc2288449024e0a1c04780ad022a3dbc5a38fd2824f009c04d83ff07fa040c3ca861e8233138c12582571f3d03d6100926880ab1d6412582571f490096011809503a2001c00080250e061ab403a80270026164407a853505821ce409880630c9e07e400c80170a96080418b86bf069e0b3c11f83cd07ae322c9ff848f02ae01540d98461162a1d44262402581ea14d416082cf012a074400380010bba0f5c70d849119b214442b7857105ca008c0138095047e2b14012864b0c92117c23481f902be0064934835303de17640c784c4804b0094902811924ee0d241a9411988d60d4c0f785d9029a4dc2012c31727fe195c228845902be515434f802481f71e6c09486a681eb009c011823106520c5c193815f062202540e8800107ae4ffc035c4ad0fda1a7a025c18103260342013c3db0003012c000802700460d441a5830f0b364b0407a806b0b1e03ea07ac30f06960d740d68e191c1a09b436c90a11d5901ae76b829505122822025c001004e0d442cd80230696012c74e8321045e0e0403580f48097009c1a8859b069600041ae8023035a386406890df04da02d475680f5059e0b04960811903e2012c093821f0cc20f741448b3c824f1ca4126825b21f504660008d67004e06b41ae8e1906a2166c011834b04da3ab416092c11c1a1b5c06880b3016a170c11781970a1636d41fd8001004e0d442cd884882071e14329406b804e008c74e8d2d059e0c84960823f069607ec00080fb04b6093c28f8f631f3e3e8476f8fa9084601aa07dc0fb0bd60a1c39340fb852a0a244e98a0913fa3b2c50140f581ea1b147f740f5849a096c88340018002026a065c70b06e100060118001004e0c3c70686d91c92040c15a80f5035a523c02093b306ba198c36b86f3079e032a07ad2430a020462065c02700020c3c08182b505ee523c9d980410b4201f41a8859b026201ec2bf82cd053a39b416792c1069602240e581e90a26180c1f0859b026215fc289802308d61a141fc80cb01ea03ec0938c1518ea50d462c4127a5320dac307815b046a303a065c0230512032c05680d515da4f445cf880f17b50356011812717462f845e980d51775049e011860f02b6093c5758bcd1d962e72081c02700020c3c0448102823f2cc459f8acb1d962ce2081c02725820d2c1a880231a5a08441ee828916622b2c59c871f167d03d65908afc81972a2c52b8a8525e22a02056cb2115da12f45ed40018136009c1a880ad0082009c736835d017a03341e783d9035a0304167808900460d2c86f82cd05824ecc23b809d1c1a01ec03e86f30dae000492185050196477c23084d124d2125407a8293050a03ee5eb8aef17a20acc5ee40f589a2166c1ee82890b1a2cc45658b39167e04543ba835e81970b0416680270b36008c08f843f261a1334228844b01ea03ec14482930b1a032c08a87751ebd000601382c11c1a1b5c37982cd035a437c1a5859b01820d7401181fb045e065c286853b02060484230845909a249a479180fb000204541448c5518ce302c1d18c68822b2f045748bc505662efa000cf510cbe187c000872d0e621e7c40e830d1a1a1d4420f879681f7134407d410380460b040fd82cd004e040c2cd811f087e1144225865d261a03ec07a828901963d440ba8bc1178a2e445e38305061103d63c4867b2561032e01682c1059a008c14480cb02ea2f045df8bc7024e23ba065c67b0cbe2b0c2e69337233102b60138023015a34b474e40ad804e0d4405683d90196008c9d981f106fe0f741448b3115962ce459f80e78cfe067c97f40cb8696009a056cd2d004d015603a8196804f008c74d823f158a329405683d91ace38640138055062248141518231262a0be436c86e106920d4c23582cf1d3603d408a82a880ab008c74d823f194a02b4065931505c208c416781cb1a860f646b3802703f6039c02f80f50d0e04541be86130e02117c09784570c8a1b042f6857f1d661ec402a8c30822b1a1c35f89fb0ae2125207ac1150d01039e0118e9b019608c4167823f194a02b498a8ac51ace009c0fd859b06a60df41a485fb0c25032e0118ca51d3602b41e7802705820ca4162822b1d5a04c40e8859b0d5a1ad40a9800700ea018c0fc8657002e00646458023194a02b46b38e9b004e3ab42cd86bf0d5a12540a9823f079e0f6406081fb071502b60118e9b029608bc0e8800701ea02b402081bd0112329402f81cb276611dc04e807d01ce0cb40f483d9019e1cec02c860b019604561448115175e109c5d640e78046329405680411cda3a6c0a5822f03a2001c07a93b303f21524097805f00b202f41ec850d013a01f423b823f059e039c22c846124d201943408023051201542be8baf09561d42073cca507b2039a0a5c2c10159) (ReplayFast.packedGroup 6 0x119e798820b2195010e021864088af024c04789da88ab0e948a2444587ae166a21ccaf50b3e52aa121c24300a1109e2d38b588843024c04789d08807000453b8a73137a2954537840301163baa20dcb45060a2e0a1f0c3e1018f031c111820b1f25101e0708f0684f709ec88d440194b2208c52b43ff869606c4a0443fd9e7616ec78343fb877a36721fcc53724850fde018803b1ded0f867e48ee5041e3e42036c06d28c10f762cd912687a316a455f43c98b1a354a1c9c43509a10cbe288832e871b1b1c584420987262c5a0a7c14f04110dce35886a9017503a6049825a804f1b9c01340e581ca03a213dc0e121090496092838d084209ea0b5d16102d60dcc1d28fc487470e5c1cd42438916090a135c3a31f5e09ac89843a387460ec41d98fba874745441da8fb686bf1c84010c35f00410e763808674872f15d427a438b89a611ec334431f863e00ec01b8f6486fb1d1c5dc437786c2192c1724373a2c23f021b8c7010e6d02ee1b080ba86d73dec84383a921150d7e1af93411f750d7e1d383af1f5d0d161a2913322ae40c41459114863700f418d434996c6412c6254345841a431c86590070516434a1a0cde116b50cfe93486688677021c2bb43378cd619bc17289d6865f14142cb431f9f5e00cc813431b806e3dea18bc0750a250c36159908286133444235430380be1d1a17ed137228e0ea47de42f5a23e3eb41d4911a85c7139c2b042538002094a027c41b009d0056151801485c3000441442b980024862159c03b072d0ac600083368517108c145425f800211c212dc00104bd096612d8258854f00f49ce42a3a87a004a150c5930b220f6c009851280eb074403a4295852a0cea14ec6fb0da10a6637d92d684c700041314293a8e20602127cb1b049e2c5a148c307145d0a26843913504ba3eba143c0011fee40cc12e8f64850b2fac1818c3285071c3c92e428196e62de42218ad484c309845b0427b882a0a648c5427596c22d2c57c8ad084df005c0fa426195460c1c62340e981d2014212dc007041608146504259800e37741038ca884af37f41da8cec84a32c3c1818af6839f3de40e741cb83962aa2127c4b9097a31aa126c4850999092e0418248824b4a040929295071909169f984cc848703dc14d423f842642d2116c4b109662c42112d29100ee0152108cd4303d2350c38186df276a08942ff80dd0c4503fe07f8062841302141ce420189a619a40fec47d098d07ae32a846a83d317cc323812e818b16cc2da80c50ab9079e0e881f300eb001c03a41ab896206aa0f1c2d103a902b60568050839b007464541cb96ce0c045fb41c189722b6a0dac4b309562b520d7c04727e106ae25e8ada8353125424b842924d1064e2229086831f00047d7908704a243aa0c0c35305420d22027c02d009d05ee1838b0e82eb0d4c157802482df0c5426781678e1208949da85df0cea16cc062415f800233b46fe825d1add055e15a802482a30e6c1ce8503001e027a0a6c2b505820be20a5c1a700aa4a420a0d14f224619848a9413199763ec208fd40f023d049e356856f0b39047e0008dbf275233b208cc1d1000e07e47168584822f43ac7d7825522690456291851f2269040e0008cf881fb0004874912704aa3eb207dc52b0925037e7d58caf222d0356183830513d1032e0b7835280d706d428b405581fa0b8a013c6e10afe193a012c6931d7d008e38185de801701dc04e40018046002c00080270026015430c40238002002c0138013004a008c38482250bbe355416085b30e71008e0138013004a000400581311bd2177c36c86d70046500c065805500d608bc0f38353158a07242d08151069101ae01180270002002c0988de90bbe1c34a018055045e074403586d701960d4c562823f24ee0d22035d3ff062e01ac0af40cb804a000400581311bd2008c01382fd010e177c38681fc80ab0b04012c0010016009c00980250e1208942ef85b3018a008c01380010e12002c00982250bbe1b8c2d9805501964c6ca0140cb845608c406f81f880ab003400b82450f850096012800b01f63ab2012c023004e000400581311bd2500c0fd85c7010e026c8f88cf71ae2096412b82831fb5002e0058023004e00941a89402801701542998023004e0094a01800b00020d742ce85db0ed901560008023004e0094a01800b065e1c3c2c083d708ae015416685350c820b042ce801124620d2c22f85110ade15c4268926903323c8c08182870522047a02ac0d50002008c013802528060f5c00580cb1c3607cc32c85c706fe03ec62d805509f2206c40e87b90ee2117c2688119022a10743e990751f09045608c810b108e076c0488eda81f7009c04d40d58046009c01294030ae60d2c12140ad802e1d92005c0010046009c01294030e1e0d7400983d71c3602b400585330c6615ac66c840f058a0b3c04d9231042201540bd868502321d74291849a815b00041eb8023004e0094a01870f015a48c407d85350b3a15c42b7817b1c3614441ae82e502fa0ad4320800d03ea0bd432b930d099a0b3466c834b035206641e6858101aa11242288291020503ee0118027004a500c056809b28820d2c9948c5b00aa198407c40ad804a04c40008023004e500c1608e1b07ae51042e3834b061e0b0c04d81f31de20dfc6c6814100aa316c08c85210c1a042c07087b50f7e)) (q (ReplayFast.packedGroup 6 0x26c012405781161012012c0ad00ae36cc01280bb08c204e416092070d76134c6188c3316b60a2c0e5855507663ee205dc0ad02a6015c6d98025240e1ab405d83cb08b6114c0e682751a9d02ee9038db305861aec26982c1046e0d3c198836107be06cc1de831b01761d1c1e28d4e81770cc41b082ed01d502b601280130e06176c2c8859300ae0b0435d86bf0d5a02ec19882dd027604e41a780ad2806079c269837f16b502b61b181830ed61d040c8405786a20096012859a808b03841868ff6804b0b041eb83cd0bba176c012804500ae306c03fc0011a9d015e70d94031a9e0e24645849b002e0bea022c0251c360b0c162834b061e011402b8c250ed6345c0fb80190521015e70d858103e64ca41bf84730002063c21080ad0719009602b82af004a306c0f74025804a0d4a02bc36506ba386c690834b061e0c8c268840f08a2195c03182e5049a01fc02b876a80ff01fc0cb837f000210841c6818e84970b9412a4249897a2a2211fc23f1ea906ae03a81f882bf06ac23c8ae0818f057c5908b27094a2c7a056c20909a63a9416f8423018d01fe124824b00fe02b2180ca3f0602271223cc4b3170911d68a4841722a50cde19b8d808513000414444678b22119a236c84f184d0b6e37b82da878f00049cc4373841a0f1a0afc4b306e5047e08f815e870b06fc2d7436f86de0e12233c1bf0ac9070e0e1868a88bb0fbc5b0444b8b4616944054439984230c47648c2e885f2c8c576882315fd031e0638fd288272f146068c71104631b218dcb5b03960a2c18d837b07661ecc7d88ee1172e3ee2202cfaf071b03847bd416f8dfa05ba0dbc38d036e2b8a1f0c1e115790f1e330842e876f156c8f7405780ae07da1bbcb970f6503fe36c80fe811b2844046840286e712f41b94319833a0234417401f803e17942f39110846f08dc18c90a70a42428a121c44b0892090a1bad1332062455c254911486cf0d9c3894373894e31da1a2c46d21761e4c78a42df85be40ba184cb8b170612d456f43058bce3eaa180ca0f0fda28ea10ac221042a3c3a17dc1f506fd0bde11082151e150b7e77e80c31edd0a768979137082644c20b7c16f09dd072e843913304363cc20dacb15036a072a075c43d1a9e03ac1ba429188ba47ba145d08d229e086c79b42838102322a12ac25500c509d63168d72839b101493481cd1e45095603a85c4836f06dc8074237863214bc2929194841312e425b8ae083972c5410441b5894212e458f41a986120cc20b7c555053903ae075848881ff1b8437386eb01fd05ae08e865508a2090c11b413f841a088c78f412d845e4aea079c50d035103161288ad0810f05bc0438267018a0f6c23280f30b2208bc2308001069e2ff41e6849307c206d2079c22f018a1194079808707b6004c30c826704d503ce043849902de0f6c133834f060204fc13a4087818a119411780c505060f6c043813f16ce0004096408782d6021c079416b845e0314141826707b611841e684d1092e05aca01872123ed021e16682cf056a021a09fc6dd13d9009626884cd08520092096cad113da2d8409f812d02e2110a0b7c2830189021e12a8344804b0094043868e818b0f5c062404f8cc214840274167a2363eb41d9912282930c145f540d588920b7a063c0c31e91031600080c7018a132c384864b0cea17dc1ed801302de0ddc299853f0a260dcc70d40c581aa031c11782f707b6004c062816707b6004c1e681490be6072c145849505210bde1ed8013018a059c1178659224a446c79790c900622f64842853525760bd40a485710e71035606383db0026059c1ae82fb07b6004c0b380c501360d2c3b584971b1a0d44117845f079a134406a82b5059a0d14269845705ed035624b834b06a208bc1ed81af01aa108423a84b71f6d0dd61e3805085230f84047829113850c0624983e085f70f6c00980c50c4e09cc2b781490e710bde59b8b4d046a11e2148c9ed06022832145cb6113da1be40478b59087227b212ac467043a08147798f1905163c920c6c001095904267d7825521d5031e11784a307b6031c41d8abd000211ac2078267052227b40478fb91dc23e3c1db8fae818f0634133870f246205fc8fa84a307b60f340638abd06ea11ac26f840f056a0356000822f035e063c18d81d308420dec7dc8ee102123e3a063c0010e1e48c40bf91f5033208bc1ed80c7084203540d5848a831b08bc25193b5090a20ec17d82f7000206348fa826700420ad419d44858e1e4ab4251822f07b6026c000848504d512b6819901504aa3d92251c2670002125e0e785c722363cbc8928fad223a148c015808f24fd11ce4f989d113f23b2c4f5441b8f5e40dc3d4904488072bdc52d8305161d0356201841b01aa11cc24b449d81020e8224dcb6716c21be44f68b330abe2d6224bcadf060a2b3224ac1fb257603ca249c08f01262762245c351069611d2242c3cd07b6031c201842106a20d2c24284750252163c77640c787b6031c047809313c60c1c4dd448588420d441a5847d08ea163c7b9447d886e1342148c291011e031a06ac0d513ed11e659b8b7313e239c45b44475967e2d5c4fc8b711d2a2e1213cc61d0c56144a0dacb6115a227b40da827908e70234052c4e90b3e051c57a80a51669025e03b809688e32d6c54f830718650a4614889c288cf119c102821d1e39) (q (ReplayFast.packedGroup 6 0xb0405c80c1015a06b418781b1016a00040f8837f046e02743ce8078815b0f6c1b380b9003e0cc41a980ad068600041e780c706fe095410082032269031e17582de816b02d430440ad82ea02b4063825280c301843de8334818b3ef41da913681730b0c03b40b38286089c02b8192810b1634626407989a608dc04e407780ee0f6c160822b00f2166c35a86ad010a0bac1e7824a810b01dc03c83db058208ac05c8017010a481c1e78c8b00fd021603c807707b60b042cd80b3045501e603b83db0b361ad40a980851ace0b0411581e51bee173c90383d906520d3c181805f0cae4bcc931824725c2007422881b50536000403c408580ee0f6c042859a817305a40fc854906f902ce35a831127660462042c34f00be34cc979407786420f64160800101f60ca404280cf019a07ec00f83db01820f3c04e840f09a619a4235807703de017c121409d8312050c5c980e102ba44aa042c2c1079e074a041c43d0022520c2cd81530b32049c3a3857108922a3203dc5270a3e455a03cc28b1762060a03bc6b706cd01960c881ca80ab0f14042813f0315007e234801f00aa020c921850507f201040de807708c20f6c03292c1053e38340d886d7059a0d2c94881ff021a043c08984d100fa49a42df8125036a02ca032c055019a007c04192430a0a140c280804100ee11840d3807b04b2119422c83cf0eaa027491a800b00f204447c480650992073c1f780e5050a12bc128407b80020154066801f0106490c2828503008201dc23081a707b6119422c83cf08ee027491a926900f2019423784c9036a01ec891408380ee020c14f801f00aa11841ed859b035e4b0414f84d101120ffc1a5825304120a02041c05500ee0f6c00f81af034e03040008465079e4ecc5a0808300f60d84088822481074494797908502ba447203dc45d16c6031421382b080ef0b041918055026a04e404481d5017a069c03b93b3079e1164232801f019a11840908001062601ec13f81f701061c84285824702aa13240da8b4f229e4234889828b0172340a03dc001031e0dfc5ad807b0172132423f82c5036d02e626983c3176101ee25581c0803f069c22c8465064e08bc0e8800700aa08c4020846107b60334005809d026601ec03e801f053e383415582cf09a21b5c0798217036a04941a580b380020504209401f80aa0c9c1188041034e08bc0e88007001604cc066845908ca07ec16780010082027403e807b034e0744003800b030a118409082b501960dd43f281970a1a14ec3aa80650cd213240da912322a6198400f405587b6069c06880b50166386405c813d00aa145428480011b6a166401040b9834e034405c80b70166052c9d282c103a5052e09c83db0296069c06880b7016a11843bc832303e209f4160837f16b615dc162920709a5052e0d380d1016a02cc70c8163064e052a140c281169a051456a42ed99823912079c13d24ee065c08680f2855b02141cf419783a2001c5f39277032d04fe24683a081cb04fc7aa820b21c5020e04180e5068e0ab216fc32b00c50b1e31082c7232a149c8c942c78a3e14848cb40cb8dc6017c06542a186ee211a11fc52d0e39085610a823e81f703ec848851f211d09f61ed84be84ab2d9c2c48b6281d3163c074424d8b520ac2122c07d1c3103fe07f81a11455083e18f8289050e0b8c1bd87b30f1a34ac7d5911704ba420a100d13501c2424207fc0ff154507be0f787210159074e000835f0aed02960d280a483230bdc717418f83a6421c29291328313423c070913281d744dc07090928177073413a4057844e2032022d34902a6520c32b8746804b0b140758189004a02ec1618321008a054c1e5809b0d7e1ab422981cd024a09d45f18d4e808b0b04012832706520b0c0c480eb055e0c4404d86bf03f608dc11581d10002134c0228057060103ae01283270642062405d832905860d3c160831108b606cc35f84510d5a1ad4000822b03a2001c03a809b02a60f7c32b938b00c61f6407541898176166a07fc1a5089902ee0128329004a02ec2c9859100260c9c0c482c10456074400385db07ae11ac07f87468313009405d8703058208ac0e880070bb61afc3568075058601ac15040bb8bba02ea0c1c1892261050e2038f30817702ec2ed8025079a0004160822b281a386c18881430136353a0a1cc1b0ae2507c1cf40bb804a02ec1e6844508a20b0c2ed8d211c3607ec188865702860004160822b03a2001c1728063070a10f40c1840f031d01160229087204e0e54886404581c20114849418f81360d4c2ec8343031e031c0c4c0e12119060e243839a8287386c69083110cae176c0a1822b03a2001c0318b9503dd050e29a8491051e15bc2b88189048902ee1908025804a19c40128469017504ee20e8411229902ee012813b0e020c9405d8db3062a160422f84630cda0b0435686bf0586134c2a68b5b06aa0dfc3a381e704ee4b3c21c413b8b3602ee2ed80250cb20c9405d869502760d8c0038069280638046508df91bce185c1078cbb1a5e0b1c6b7413b802616442c985ed0e8d02ee0128325062a0f5c384865908be19b405d8363000e01a4a018e01194237e46f3820f19762d6c6b78423058e34ba05dce1b0bb6018c05d8c2518764b440a1827c81770b942ce85350bb6018c70d81f328060dfc5ad82c3040102b60ba84cc804b) (ReplayFast.packedGroup 6 0xf646174053803e2a7c1ed8c310aaa068c3d6402d87b630c44ad89590cb2007c54f80c103f60f6461780530346041c31d86fb12da111c60b88010ffa013441f87d10059014e17f805303c208ba016c1070c76068c223815b0df64f0c3d681b9182e17942a8802d01b23a3207dc659003e0f3c0e580fb024a0b1405c412596b6114c1ed8c310aaa30842d386fb12b6256400f8a9f185e068c6d2896d024a149c400883f0cce18dc31c85890b0613fa07dc01f07b630c41e78c21153e073c5ad83d9185e068c00080fa839f007c54f83d907c230bca2a8bea83970bfc23883e100a5071e61981b1178907063ab804d086503de08086612061001e00380f680df001c03740d3800e034a03bc00700ed025e003809682d3001c0b44163800e058a093c007024d02e600380b880db001c03640ad800e02b2014c007005106f6003833681ab001c06a41bb800e1d520dbc007072d06a600383a2834f001c1814059800e01620bcc0070e65052600385f08257001c2334073800e01ca08fc007051d0416003827281bb001c06e4063800e018a028c00700a103b62ad92f281973cec09490328113001c339404b845e19c4025407f88b21022038c08900fe0dfc065821f00e1032e03f837f1e420814038408980fe0dfc10e807080ff0dfc03f80710446082c867407f86fe3c5c79c820d00e30b040e7406981162b7202ec4a70255013e79d915522b2452c027903280a730cc0a48a9e8097001c05c822e801311b454e4007800e01a402e800100963774106805300e233b40048ddb00fe34bc0bc82cf1c01014e044800100a638041698001020a34ba029c08900d200dc000804b1bba0174291800700a60dcc6ed881b01da0aec3dc80cb06f5041604480010096377402e8069000e0b3c15a8e0102f2376a044c089023d012e000806905820414025802504ad0416044810480bb00046fc4009800e150c034807103c601740ea803d0fee01fc3b48d1f19e6475c16c800882f3108c1f2410580fe0752024c5270bce00b40d3814b063a1a6434b87b300921ed206bc04127c902ae0268545040e36a2037c42901ed012615984a903361e3469b81451a56179c06b81bb084600ec1b680ab067a159c4058049035214f42274049809201bc38a40ab8c7a0d6408280d7037600ec1b687a70f561e943cc883f02f21b5462f9271015614f42e4856304d216c2019c033005a00ec77341a98ec6211493841a7847e042a030c04d00c1065e7418801107e1bf43f6863d0f024ada0cacdc30ba6096a004ca690012077a0c9c4f102e9064629587db1062163c58e416b82d60e9c000913282eb1af41c9416b8002450a04cc3db013103d60fb850d037e14041db81f081ab035407a413f82e218fa04cc3d9000215cc2cd809902d604fc13b83cf0bfa1afc6a7416b8b360f5409f40998b3604fc19c80cf016a4d241ea809906c601dc05b827703ee34cc3448195019e007c005846b0d6a05aa09fc59b069e4ca207fc1a5263203fa07bd41908f61444641840b0ebe03da09bc0310b9a2db41fd80e48203000481a40e58a46088460f875681a715c423d8a5f14fe0074205829b0a0a1acc2ee8daa80d70f6c01282310e0616441ed80130b26009416685db045e074400386bf0d5a01ac18b40cb9a5e10646f740bd87621152041c43710e501fe044807f059a017203fc07f003e026a03fc1c506aa022403882c300d208e43b787b90ed21e34168803f054e001c207896902020b0c17680d300fe04fc1ad8eb880ff00f4003841701ca383a03cc0010aae3edc12e9150806b00d400586bf07b6012c03b85350b3215c403f4035806a116c35f83cf053e16041ed8079017a096429a82cd0106190205ec581016706bc03cc001008b007c1ed817514d900d622f86bf001600d400f813706c20b0406082c306060004065804480ef02e4118400b81121afc060800b06a20b0c16081d500ee000416e830305d601161bf80788017103c0058495018208bc00092bb046e02ca005c45103a2001c22f86b5081e0f6c06781910b32011417282f105e602f40058ec700820b520c8c0c10a3a14d40d780010139032e00f82eb0d9e032c19893b32439062e25583e6830b2a541838c0882eb2d8c5b08b5903463b22065c6e10db201d406541698d7210d42e58d211c3615b4a1c81638a6604cc139413786a20cc2099c56f0d05025e00f81370266025a0a5c423077d050e325839c8283026c35f8610827f000488c413d88f631ea09dc30f035e48c436c814c826b455479d82a12279049e1ef80dd073d04963328e8281ff03240a380fe823316a42eb4113853a04ec23a4035809602e2017c035005e3b82088c52f1b76071a06cc0d9005a150438b87db0896202c3ab8643072202ac1e0410f8e1e4ab2086c0931615026604c810d069e34ca04cc0410a6a043c3f2859b07b60262087c5b9292504360208535084a398443d829081f71bfc96e829881e715c454b40e585b229a2068c3a91e69032e17581f2818f3dec770821b1f7102162c78084815b386406880b704d900a61ec80b9003e02b41a882c1046e0abc060802906fe00040d4840f013900a605c801f015a0d4419882d700be1a5415782c105d20bac02c800109a608dc060807900ca0b9c10780cf001600a408587b7103e18542f39083222a10ec79640ad87b2)))) (q (q (ReplayFast.packedGroup 6 0x39cc1d38e8a8157000c65b406d883233fc423403f807e007c4b44003800601b40008df080db01b465881610f8a1c943e087c7015639a438b88151bc61f9c73140ab807617d406d8de302de371c05583991b5e39440df941d0ae215ac243816b00e901b6036816d019e333c3e2873101c505b6036803b199e05b471e82c91b36084c6fd416d999e08746fd40e3809a00c496980da80db056c68c87c50ee200ec071806d19320b2c4c48caa81c7056c68c87170f661f143b8803b0856036c4238d4d01c6349420f8d95000e025c6c483a71b41038e68c87c50ee235340ad803b0856036c03780e31b2a0ec41d28da11b12073c079415b859e00ea036c03b0856036c649806d083e33240038097197a0e9c66a40a9802605a2001c00302b602a469f415b82da327c3ee878f0006056a0b6c003007602a469f841503263972054c0031ad202a43ee878f02b7058465840038006104420c816d02b602a20b6c16d02ee05d46ab84f102c21c5c2a0881500760e4c35c8d631a1a34c20bac17501b505de06d8d5d02eb01bc01d82bf1c2505b606d8c9300de3322001c0030f661c5c067400389ae13640ad83ed07d6000c27d837a82b71f743c780ce81b7056c27881e101b60ecc0b68d5702ea036c75e806d1cfd05d606d803b02ea107c73f8ebd1a321f1439887711992056471b82c91a9a36520bac16d01b607841d98d5682b7056c0ba803a82b707840ad83db079a136c26a81e482b700ec0bb80f302b505de06d81e107520ecc74b41739b3e0e7a0b6c2d1007505ae29986b10bba16520adc0db03c20ed41d98ec281b707847258e631a321f043e380db1ca21c5c40a85411962056c6b08e6882b700ec299857103de166206dc03b07320ebc1d68dc71cd2397429986b919b1033e68c8161199d02a62f780db07e5025e27885f50d7206f4a1c81fd0bb60412036c1c719e100ee036803b02da02a40b58097019e0ec411483a51d41033e01d80a902d601b404b816d019e3b0a04bc03b015205dc0ad819102da025c6ab40a980da02a404d8cfa819f0e9c1148e96812f0ec46b1406d8076025c0dc803b015205b40b98cfb1cd2397469f803f00da06ec0678e568377056c34d8527071e34a2067c01f085901b601d81b902e602a467d8d3f019a033c00f840f00d905ce00f80a902b606ec0e5841d082e05cc6878ea9007e10b20e5c03102b60ec473f81612412042a0ddc16d1ac605b40548d1b007e007c0dd842d1d6906ee6c3815a837300ec0ad8177037206460c881bb076239fa0ddc16d1d1506460b09209029505de01d809782da025c658416b815205b468d83b11a1d025e66483b119a900ee0dc8177007601be01f8437012e21da01dc17702b600ec3ef81bb02b600ec3ef84f102d606440378d508323108c0a5819103be1eca0b5c15b007605b40e5842302d5077e38b81611985072e6b183a71a9505ae0b6815b039605ac76641bb89e205b40ad8d451cf23a2c2118191074e39ca01dc0310076324a0bbc0a919f605dc66f80a90076056c2118d01039634520c8c4d709aa10a423d8c6482ef02a40b68d1b059a33940bb8d0b09e206441d38d04832310c423d84c882ef02a40b68d1b02b6105c0c88d28815305b40548e691c96398c6588c971bc502a60bb815b0a5a00dc0b684d9076a3a2c66a81cb0152108c72182c31ac505de0b683b51d9905b60ad817703c605b40dd8037075207bc3ef8e930ae2166475785351b1e39e46618d1904361c5c1f141bb9a161f7c0188c8c82db05dc0f0815b03c614b426d84d503be07bc1d9816d07b20f3c0498b1282db054c26c802503760f2c0b6847b1d7a39fc66480a91c6d06ee1ef828308b6114c27b81ba83df136c26a83db079a0f5c0f2c08f1465077e0f183a903bd078e0ad84db09b213547318e4b196214840548e25004a02e41ec83cf05822dac10d8d7c83c3000467741df800237aa0eac52d0216492c3da84fd102d073e2ed85dd01a9072e08581c7a41234620bbc177037300046f141778136056c133859b003e136c26a83d9079e002c6298001084621dc6984173883a108c6ab416f8132026a0b6c6d309ae05b40bb86c909aa291414a8c7482c3136c26c838282b700047014125a5e601dc0f940fb82d6469a00dc3410036099401640d981b22f045d4802d140203ec54181a1024a13a43ff923915d2022c72d834b173504962598ae881b3118c06c40fb88d203665d480d901f6137454140fb81b2056ca448121175204940168a0108a605bc400874d02c2016c59b8321000203ea0b7cbc508a63a0c5e0416188a62f040928bc5005a280437e93c502e600049c9415b87ae2f02092c2ff01b200b45d4880706a2026c22b824f09a200047db40d9975203645e140fb88d6446c892911d087e058479740d9978a1bec0168a0115d20d441a5819d178e2e6c045858b279d01ce152807280c7018c34381a8805b00b40e38463005a071c2e883cf1842007c54f83db186230bc0d185a705c1014e0008e5e805b007c54f802d0362014c59b830707b62f0c2aa86fb06a22f1c07d80d917824b041e9830f06962edc5c88b9b09b6169c73a40fb83620d445e383db0b122f0a06cc1a3166e0c1c1ed816f1785014e1ed81b117860c84960829f15d22f045e3834b0b163b2c5cd402d9752196400f80fb185600b42388b5b00a6) (ReplayFast.packedGroup 6 0xf642a6822d25460fd43ff86cd0b4e208404480af012f0f3c5824089879e30a2032c05903f60f6c00f8b0d189a2a949c384b50ffe48e43be87cb0126018e1dd826328460382030c01f07b62a92025c3d9017100c600081088053009422f8028805b000401686590182018479d91350062012a030c0190ba201661ed80848097455479d913d022a0574030909101460b0404c402d8c2200661a88019005a012c1e78044805b002c22f81bf00320d4402f86250cb20f3c01686e10cda49d402280770efe0724166837100020f6426482c707b6030402c8063071602f2031c57f27ca008202cd1551e7644f404b9134808b0f6c01c80010b1a0112016c70100c6006e02c800100d1006602f862500320094160866d003601941a2841d00b2022200cc45f03f61c043128001065a06bc09785fb18c601c41668645015605241328019067e00b200dc1fb06a20f6c160845f00364fa41ed80bd8b1a016a05ccc49175e208c602404587b20112051c0a322aa088c79d40a3843e08747ad409d8b4e16a45de4099a2f23d141109126812f00c4030408b9f7600940b0407f814e03fa02dcc3100fe31840718c6d01b600e405e8c6f017228f458c898d01162acc02d809880ff114c03f405b828a0d5c183805b0dea067431d810725fa31f46ac8a2d012e1d242a785530c0e028c05387a3013a0dbc2b4932a811702f463780b9147a2c64618808b097a2c641a58c0b028a038c63680b9147a06740b292390ffe13ac06940e388c601fe618807f06a231ba03fcc69163202e403f8a3c81b72c6405c8a3d0002036c071813f18d1038ea368c3081b731bc05ec351186102e60168b1907b231a40598c0b069630c2059c2351c464c140a286c3159102661a58c0a81130854145407d80d248d4135407382ae0d4a034c3e9017a038a01cc07300fa27d45b1834b15ba01a45a98039028a110c5c0407380e62e2203fc4b502d900e622d8b7508c6017403e89f500d206741a88b890dea12ec3068039047501f656e807317122d8c1ec8b81270e1ffc91c9305047501ce1a88b62804b002c0124057a716090201ac46100fd002e1ed812307b6166c005803507b601f40a9859b0d7e015c2b88503079e050c1ec93490132160414f80ed00e600046a789cd025901ce11880b280af0f6c2cd807d0e0200d463186bf0bf6054c1e780bb1e4607341ec81b507b64d242cd803501ca01cc29a851d0286157435f80990002015a03ec3db0b36017c06d8035053e1afc1ec801f08d60f3c00086ad034e1954224807d04ea123c0da9122806b00d41a8861080af0304092828b22623cdc0898056806b184416280890017002c6b38034811318441ec82c50172007c0d3808903d60cc2044c61100be1ab4044415f82be05d41048ad5097a2de20afc17508b6057a0bac17702ea0d445b0417582ea12e41ec8465031e116c538418f88b6063c1e58b68831f116c231805d13e2066c05383d728962dd20bbc4b302eb0d44568413f8df204fc9cc40cf83f6033a0b9c2c3005104067738eef1dc6040476c417182b21ef464e40ed854603b201ac6bb006901560db805482df161c8904163837a0f6c00985331c3616740b18d9e82d710840b0c8271f5901760b08b8307ae2e1c02e8b8b07b227dc047846514ee068416d816a80bb05845c183d907ae2e1c22d8adf16ee024c25c858d0136017434384c11fd60f2c2298153090501760b08b8307ae2e1c1ec89f70b1a2b7c0008b7d00ba05ae1e58b6e80bb169c053805d0d860c620b0c4e502c20c245c58adf02d62e1c1ed89f702db0f1c9c381710cfa1ffa0b5c1611716050456f416182c20d345b2416196aa286456f415b896220420a0c19f096a162c02986cd1b8904de268826a806f00dc0ed8f0b00563dfa07ec5b90b6a16dc137837881f303e4000816681f303f400086bf01f214d42ce857105e9041637b8589049104063308d3881eb19840ea40e58a2a14242cc407d803e0f6c03e40c38a32030c2d3800881a7119463440c38c360b8428c40ad8b320f7c2b88e6680fb03d42018519049a186a003d03720824094072800720863bdc0568f6700fa030c11083a9207615c46bd80d305de013481c40d380fa001c821840f01a6187a072c0ad1ece3bdc2e390250186088439e9038815b01f400381412085001e1fb8ef72082001c3da87bf204a1f9c81c407d80fa3d9c81f83b3206d01f681f903700fa40dc81f809b074a0f3ca2c903a80fb0ec482140078a520dec003840f020240dc1da83a707623d9c81d903f00fa1204557810509e240e477b90410b0240942e6813701ca008c1de8172800f181420790370c3e106c1da83a71ece001c81d4097812e317201ed409015900de01b8031007a3b6a07acd6b1765038e89a84ed2259036e04c92f2819f03d403840ab8cea17ec32581e6809300041fe40038006012204ec00327f5025e001872280db04e4118403f8a6a005201dc18f0139000e0018e4b000600ec01f806d05963512036c15b0006360c74280ab00da39e404b8e7f083e10ea04bc003007610ac2fa803f0ce2036ca1c80ce807f000c74280ab01b600ec01f8e7f086a01bc6a2806d1cf2025c067c007019d00fe0018e2b1d0a02ac0ad8d83007e351420f86e4807f00ec071842b01b600fc04d40e380063a14055815b1b0639e4208843a819f)) (q (ReplayFast.packedGroup 6 0x2ee41978b8d1b5607d42069363007d00ee00080152576009401b845f00ba018c0b04015806e009422f8001081e00ec00a805c807700940d740378032000401386bf007600dc01e84af01263eda01ec027000201944b7403780761afc013800f2692054c00080250b0200f402d8065008a1bfc03380d9006201a405f803f1f5e3ee47708fb10a3a00dc0d786ec807b003c01285810956448c7db808f012200f40c58ad70b4e3cdc89c8223038100ee35f80270002003c03f8b170076023c7db8faf1a9e10740798fbc80ff009c35f800101263edc1a884b9185d01f6007920680ef003c087402988f6075c288844114be12740bc8082800b0014014406b800a01fa034c00501590196002845680c700142104061800a049a02fc0050119016600284928027004c13c40558026053a029c0130bd1013e0028a10809700140d94045800a276a01ec00513c100ee00289de806300141ef4013800a004a016c00f276900a676a8068804f001404d4023801e008a00fc001022d000e2118002803b296c0bd8ad08033003c2cd4015831203ac330827a801f0f340008025010e003c2ed85dd1556005408f854904ce07ec1ed85c707ae02a435f8d210b3a15c417a8aa705fa148433084f9103620643dc881f09a2103c228843708be4ff418f86570216070c8864015801e00941338aab0bba176c6a785710e3635cc645859d06d2007403580d4801f006429a8267013e003c00a8001004a322c17a8aa704463cc40688ee0802b006429a809f001a099c0008025010e0f6c009801503d204ac0b5805c802b00942ee808707b6004c6908e1b19b204cc0fa81f7002a061c0bf92310301006600080250bb6021c1ed8013035e00640b4812b02c6103c0af818280330f5c01281af000217742ed808703a20f6c2e38019007627cc4f784ab003e13a43fe923f04e2279c1338c1b006e0dac17a8aa705fa1fdc33085ac803f066491889ec80330f5c01281af000217741ed801916d6023c053801f01920664077923115a1007e047815f00020f6c2c087350f960eec1dc83890136022c1b581311f71006601281af0002176c2c081a502be023c27480a50ffe200c3be811b028e02848f7823304b5002e02a82ac800b002c162800b059e00f400283cf06a206bc022400b800a0f6c00582c3059a00a40d7803880170064207802d079e001401e800106a2007c1ed8027008a00a41a48007001606bc797911b22520ad4001910a8017002c000804a805300f41a8800500160f3c02280010b1a012a013c029003300b400583d9003e11ac0b98005005a00f41a8800b079e01141a7801f003220ec01392631f96035c0d74027803e00f41a88005005a20ec1e7804501f203349d980ce8033195408e814d035d001604a803d0032002c02983cf000a035c390801b80020082002c05303920b04031803d00161dfc03081bf00be0014013801a800b014c01e800b00b2018415a82c1240a007c1ec846b059a0b5c0e481bf000a49d40ee824505f10016207842925d2000401e800b0d2a013c06f80c50bce001401840618016014c0e482c1003e0f6401e83510a9a0f3c1ed80c300c210940008721110101861e7801f07b200f41a8854d07b6030c03080638002002c07c92e9110101861a7838080b30b3c029c077058a08c2025d3e901460b04893403d87b20f6c029804b188a06c401e404b87b2014c02581b1016e0f6c9e8800b00020f3c02c800b00020f6402581b106a608f41e7872103da01f202cc35323de16f4086807d1f7648d40f6404b87b6014c1ec93d1079e018c000803d00962d846118b0b18922ebc086849f0dee02c41468195187a2fc41198693052500f61ed805307b24f44005806300023cec89a80c1035a02d402c91270696028c01e806517090166160830f01124242029c08500b2014c03040898a620e1c0f890d080a706c40d690df0696014a030c06307b600e402c81ad016a01c40d881ad03e207d4187813b0a0206bc9218e1880b3021403183d9003e0f6c2a6808902824e1c25a80e7007201843ff8c070efa1f2c41080591b8a342415e809301d219dc33c8c3f03b20eec119831d02aa065c0c08bf28113007c1ec854d00020f6c58682970b4e025a042c089010a0f6c62640858112007c1ec854d00020f6c1e78c29010a3b22044c06300020f6c0d8808900722b8459f819f07920f42044c1b1035a437c00f83db01322cac5328af3165a068c0444099836202640d8834b0155026615883cf013902262aa811880c702240008063064206b41a581b1007a437c00f80990166299457980af160502ce0d8834b01560c8470686f31c4609345d240af846a3c9c8748129202a0b34168807681570f6c5958bdf0166307204cc01f07b6014c04c8a6301ce2a6a04cc3db034602649de8b0081330f6c049858f0b3607641ee80f10195014e00f81410802068c02986cd02b5014e12f882d100a0f640d18e8326fa014a044c063064206b40d8834b000200f41ec83db00164f44879912700ca2f6c11a8c1880cb0f641ed842f1e7643cc1ec801f00ca2a6406584bd08fa0b341294065803e0f6c11a8bd7150e066c094810480c700041ec83db00ca31141e783d900ca016400f81fb16163124611810d15461bdc2d384bd0baa20b4412875b0f9e1df4031406580b201941ed8b2f003e) (q (ReplayFast.packedGroup 5 0xed47bd401d89a619a401f813d0041006e14384230511005600480188017420c12e8faa801300540048001001500260138001002a00141a88009081e18bc261801b0582117c21b831f0b1a086401080c5004a31ec0fd801f01ea0ae200dc00909860054013857718f6006a004c4f10046005400080050d7a00742c68008803b00744398027002a0b341a780570aed00762648027002a00041c58020802b0034278800d08b600040138d4f003a003400a83cb0d5a02ea004c00900b500b60048a78805300241e4402580120d22011c0090061004e00481c5000a0974063801305c60b2c118858d0071004e004800504ba0714063802f0c0a0b0c0b082310072162c08882b70609003e009806f0026003c00b8417000a0ed401080291f69005e00480bd0009004e13581c5000a0ec47088252801f10dc005c02704d500168aa8f3b000a009c00487690e2e09ac278800b0061001600290911a9a4552002d1550012001489a802704d613c489e8031009a0ef43fd87c50e620b34819820302b20b248934005801244d409a83bd006213c413580410009002e1de87572279002600780010012009c01040098012004c0058017004a021c07e83cd02a2008c0394025804e003c2bb40138016004a00bc00b0012004c04380fd0075004e00780271df5002e1e687208013009c0008009079a004c390800b0a1e00f403b80728027003c010400b801e0f340e940098016002400782c10675002e007801a801300040078021045e0f5c0168025079a019400487030422018403a81a90016005c04081ab006e012c028811d08d61c0c0078013055100de11780090e06009401683d7079a018400b81ab05ae008c1188001008607ec00785c702424c2415d8115008a00dc029805c806f010c0fd85c709f220743d0830a801300b4004874300ca0f343908231004a072402a81808013016401b87090de601941e6800107ae1184022804f0c36017c0358008806f08bc0328025079a00dc1bc8017035600b40058721030101961e68231045e00b4012870f246200ec0be8379002e05340d5405d81ee198479e8171227d016600083d7001e04da022c00f0431010e1e6800f004e03ec390800f0571004e06e8012807f007c0c684230205002e0db800a807b003c691403b801e37a201bc00f0bbd00960078b7e803b003c0a9401588a60032008c22302010036008800d004a08c2008c2cf0002009400c82cd004e1a540088faf02c22a447de401180320d4402c400d80321aec0008037004a117c00a92bb00861184228803b00e201f421e8167001a0d441a78261003a28640c2400d8c8200440068535001e) (ReplayFast.packedGroup 4 0xd0012006401380070006002c17182c5000e0004002800d0006002400582e305a20a1c02484e1035e08c4094802c801700040028605003d000e0008005000e0a240018287076a003a001c00700920004002801102524f5c157800700020014005801102524f5c14482c500060b8a008c007051215dc00080050022002c67a80208023001c00083b507e23dea006c461004e00340038011002a004c00d82e28027005400982c5000200140038231035e00a2009c015000e009c006828700221af403c841f051100460008015002d003601380150002001c0098f7b02721384036804700c5001e166802700220004160911b1f5a0b3c0008011058244a4003814b0f661e3400e8009056a442c69b833306a64b0400683b50009007616782c10002005400281210022001c894911b0a4e12a4885803502dd0056232800c80230044006846500290046013802300020b3c00e801080470b340008005204e0ed47b240118002008c0028001006603c415a83b51f723ef400880f480470004002807b05123cc48998faf226e00ac15a8661221a4ff441b82cd0e8a409c09483aa80170004005400f800216047d782d1059a3ef40078f7a803f00042c0801d059a160400082890026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34441 : (runProg 6 (evenMask 217) (s34441,get4 s34441 0) p34441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h38 h78 h86 h88 h90 h94 h100 h102 h104 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R Z7050 u116 116),(R u1 Z3 1)⟩,⟨Z973,Z4806,Z973,Z973⟩,⟨Z2122,(R Z5656 u32 32),Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z6398 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4008 u32 32),Z7201,(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z4958,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2329,Z5872,Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6588 u99 99),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z507 u78 78),Z4250,Z7466,(R Z507 u78 78)⟩,⟨Z1402,(R Z5135 u78 78),Z1402,Z1402⟩,⟨(R u113 Z2525 113),(R Z6067 u99 99),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z6747 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4644,(R Z7744 u98 98),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),Z5307,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,(R Z6198 u99 99),Z2753,Z2753⟩,⟨Z3536,(R Z6908 u99 99),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7080,(R u65 Z30 65)⟩,⟨Z989,Z4848,Z989,Z989⟩,⟨Z2155,(R Z5725 u32 32),Z2155,Z2155⟩,⟨(R u90 Z3001 90),Z6448,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z300,Z4072,(R Z7253 u98 98),Z300⟩,⟨(R u90 Z1262 90),(R Z5007 u32 32),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u38 Z2353 38),(R (R Z5974 u68 68) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3200 u30 30),Z6623,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z565,Z4360,(R Z7506 u88 88),Z565⟩,⟨(R u90 Z1431 90),(R Z5186 u78 78),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2543 49),Z6100,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R Z6776 u68 68) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z763 15),Z4696,Z7806,(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),Z5451,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,Z6227,Z2806,Z2806⟩,⟨Z3587,(R Z6937 u99 99),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7115 u116 116),(R u65 Z67 65)⟩,⟨(R Z1070 u86 86),Z4888,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2203,(R Z5745 u32 32),Z2203,Z2203⟩,⟨(R u63 Z3036 63),Z6486,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z353,(R (R Z4146 u32 32) u78 78),Z7294,Z353⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5051,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2377,(R Z6006 u68 68),Z2377,Z2377⟩,⟨Z3224,Z6694,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z619 15),(R Z4472 u32 32),(R Z7542 u88 88),(R u15 Z619 15)⟩,⟨(R u94 Z1481 94),Z5235,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2597 49),(R Z6132 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,(R (R Z6819 u68 68) u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4739,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),Z5490,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),Z6298,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3645,(R Z6972 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3970,Z7169,(R Z164 u36 36)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z4917 u78 78),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5840,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3086,(R (R Z6558 u98 98) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),Z4202,Z7387,(R u65 Z440 65)⟩,⟨Z1356,(R Z5072 u78 78),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6032,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6717 u68 68) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z693,(R Z4534 u32 32),(R Z7644 u98 98),Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5264 u32 32),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6162,Z2700,Z2700⟩,⟨Z3462,Z6884,Z3462,Z3462⟩⟩,⟨⟨Z948,(R Z4765 u78 78),Z948,Z948⟩,⟨Z2083,Z5508,Z2083,Z2083⟩,⟨Z2912,(R (R Z6362 u88 88) u98 98),Z2912,Z2912⟩,⟨Z3704,Z7014,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,Z7056,(R u1 Z9 1)⟩,⟨Z977,Z4812,Z977,Z977⟩,⟨Z2133,(R Z5661 u32 32),Z2133,Z2133⟩,⟨Z2968,(R Z6412 u98 98),Z2968,Z2968⟩⟩,⟨⟨Z247,Z4032,(R (R Z7206 u88 88) u99 99),Z247⟩,⟨(R u22 Z1186 22),Z4963,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2339,(R Z5942 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R Z6594 u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4322,Z7488,(R u15 Z525 15)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5142 u32 32) u78 78),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u113 Z2529 113),Z6078,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),(R Z6752 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4657,(R (R Z7756 u98 98) u116 116),(R u79 Z749 79)⟩,⟨Z1871,Z5311,Z1871,Z1871⟩,⟨(R u38 Z2767 38),Z6203,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3542,Z6915,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R (R Z7086 u88 88) u99 99),Z35⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4854 u32 32),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u108 Z2163 108),(R Z5731 u32 32),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z3007 90),(R Z6458 u99 99),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z314 15),Z4096,(R Z7263 u99 99),(R u15 Z314 15)⟩,⟨Z1273,(R Z5011 u32 32),Z1273,Z1273⟩,⟨Z2358,(R Z5982 u68 68),Z2358,Z2358⟩,⟨Z3208,Z6659,Z3208,Z3208⟩⟩,⟨⟨Z579,Z4368,(R Z7511 u88 88),Z579⟩,⟨(R u90 Z1435 90),(R Z5190 u78 78),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2547 49),Z6106,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R Z6789 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z790 79),Z4708,Z7817,(R u79 Z790 79)⟩,⟨(R u38 Z1931 38),(R Z5457 u32 32),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2815 63),Z6234,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3594,Z6945,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R Z7133 u98 98),(R u1 Z89 1)⟩,⟨Z1075,Z4898,Z1075,Z1075⟩,⟨(R u108 Z2218 108),(R Z5749 u32 32),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3050 127),(R (R Z6534 u98 98) u99 99),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4164 u78 78),(R Z7308 u88 88),(R Z377 u40 40)⟩,⟨(R u90 Z1329 90),Z5056,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6015 u68 68),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3235 63),Z6700,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4498,(R Z7553 u88 88),(R u15 Z632 15)⟩,⟨Z1499,Z5246,Z1499,Z1499⟩,⟨(R u113 Z2635 113),Z6138,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R (R Z6844 u68 68) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u90 Z904 90),Z4747,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z2029 u99 99),Z5494,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2860,(R Z6312 u98 98),Z2860,Z2860⟩,⟨Z3671,(R Z6979 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z194,Z3982,(R Z7174 u88 88),Z194⟩,⟨Z1148,Z4924,Z1148,Z1148⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5847,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3097 u44 44),(R Z6563 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4209 u32 32),(R Z7399 u88 88),(R u65 Z449 65)⟩,⟨Z1375,(R Z5095 u78 78),Z1375,Z1375⟩,⟨(R (R Z2476 u40 40) u44 44),Z6038,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),(R Z6727 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4542 u32 32),(R Z7650 u98 98),(R Z697 u30 30)⟩,⟨(R Z1657 u88 88),Z5285,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2713 49),Z6168,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3488,(R Z6891 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z952,Z4771,Z952,Z952⟩,⟨Z2096,(R Z5600 u32 32),Z2096,Z2096⟩,⟨(R u49 Z2926 49),(R (R Z6368 u88 88) u99 99),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3719,(R Z7031 u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z7066,(R u65 Z21 65)⟩,⟨Z981,Z4834,Z981,Z981⟩,⟨Z2141,Z5697,Z2141,Z2141⟩,⟨(R Z2987 u26 26),Z6434,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u38 (R u22 Z266 22) 38),Z4044,(R Z7213 u88 88),(R u38 (R u22 Z266 22) 38)⟩,⟨(R u22 Z1194 22),Z4988,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2343,(R Z5958 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6600 u99 99),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4340,(R Z7495 u88 88),(R u79 Z544 79)⟩,⟨(R u90 Z1422 90),(R (R Z5147 u32 32) u78 78),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2534 113),Z6088,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4668,(R Z7765 u98 98),(R u79 Z753 79)⟩,⟨Z1885,Z5436,Z1885,Z1885⟩,⟨Z2781,Z6212,Z2781,Z2781⟩,⟨Z3560,Z6920,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R (R Z7092 u88 88) u116 116),(R u1 Z39 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z4858 u32 32),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2169,(R Z5735 u32 32),Z2169,Z2169⟩,⟨(R u90 Z3011 90),Z6470,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4120,Z7279,(R u15 Z320 15)⟩,⟨(R u90 Z1316 90),Z5038,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u38 Z2362 38),(R (R Z5991 u68 68) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3214,(R Z6664 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R Z590 u44 44),Z4448,(R (R Z7527 u88 88) u98 98),(R Z590 u44 44)⟩,⟨Z1445,Z5210,Z1445,Z1445⟩,⟨(R u49 Z2551 49),(R Z6115 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R (R (R Z6796 u68 68) u88 88) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z794 79),Z4720,(R Z7849 u116 116),(R u79 Z794 79)⟩,⟨(R u38 Z1941 38),(R Z5461 u32 32),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2829,(R Z6256 u98 98),Z2829,Z2829⟩,⟨Z3620,(R (R Z6950 u88 88) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R Z7143 u99 99),(R u1 Z103 1)⟩,⟨(R u22 Z1082 22),Z4902,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5818,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3061 127),(R Z6539 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4174 u78 78),(R Z7318 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5062 u32 32) u78 78),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R Z2400 u78 78) u102 102),(R (R Z6020 u68 68) u116 116),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u63 Z3241 63),(R Z6706 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R Z7562 u88 88),(R u79 Z658 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5254,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2658,Z6147,Z2658,Z2658⟩,⟨Z3437,(R Z6870 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z917,(R Z4751 u78 78),Z917,Z917⟩,⟨(R u104 Z2064 104),Z5500,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2881,Z6336,Z2881,Z2881⟩,⟨Z3680,(R Z6993 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4000,Z7186,(R u1 Z207 1)⟩,⟨Z1154,Z4930,Z1154,Z1154⟩,⟨Z2314,Z5852,Z2314,Z2314⟩,⟨(R u108 Z3113 108),(R Z6570 u99 99),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z459,Z4226,(R (R Z7408 u88 88) u116 116),Z459⟩,⟨Z1382,(R Z5100 u78 78),Z1382,Z1382⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6048 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3263 127),(R Z6731 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4548 u32 32),Z7665,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5291,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6180 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3496,(R Z6898 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z964,Z4777,Z964,Z964⟩,⟨Z2108,(R Z5604 u32 32),Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z6379 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3733,(R Z7035 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,(R Z7072 u98 98),(R u65 Z25 65)⟩,⟨Z985,Z4841,Z985,Z985⟩,⟨Z2145,Z5704,Z2145,Z2145⟩,⟨Z2992,(R Z6440 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4054,Z7237,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1207 u32 32),Z4998,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2348,(R Z5963 u68 68),Z2348,Z2348⟩,⟨Z3188,Z6616,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z555 79),Z4352,(R Z7500 u88 88),(R u79 Z555 79)⟩,⟨Z1426,(R Z5175 u78 78),Z1426,Z1426⟩,⟨(R u113 Z2538 113),Z6093,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R Z6766 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z758,Z4684,(R Z7792 u99 99),Z758⟩,⟨Z1897,(R Z5443 u32 32),Z1897,Z1897⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6222 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3575,(R Z6932 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,(R Z7109 u99 99),(R u1 Z43 1)⟩,⟨(R u22 Z1032 22),Z4884,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u108 Z2178 108),(R Z5740 u32 32),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3023 63),Z6480,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4132 u78 78),(R Z7290 u116 116),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5044,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u38 Z2366 38),(R (R Z5996 u68 68) u99 99),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3220,Z6670,Z3220,Z3220⟩⟩,⟨⟨(R u108 Z607 108),Z4460,(R (R Z7535 u88 88) u99 99),(R u108 Z607 108)⟩,⟨(R Z1468 u30 30),Z5218,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6122,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3395,(R (R (R Z6803 u68 68) u88 88) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4732,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5484,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2841 127),Z6286,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,(R (R Z6956 u88 88) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z146,Z3882,Z7161,Z146⟩,⟨(R u22 Z1089 22),(R Z4909 u78 78),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5832,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3071,(R Z6548 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4186 u78 78),Z7342,(R u1 Z415 1)⟩,⟨Z1343,(R Z5068 u78 78),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6713 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z678,(R Z4525 u32 32),(R Z7566 u88 88),Z678⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5260 u32 32),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u36 36),Z6156,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3455,(R Z6880 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z935,(R (R Z4757 u32 32) u78 78),Z935,Z935⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5504,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2885 u40 40),Z6346,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3688,(R Z7000 u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4004,(R Z7193 u99 99),(R u65 Z225 65)⟩,⟨Z1174,Z4936,Z1174,Z1174⟩,⟨Z2321,Z5866,Z2321,Z2321⟩,⟨(R u63 Z3125 63),(R Z6579 u99 99),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4234,Z7430,(R Z484 u26 26)⟩,⟨Z1390,(R Z5124 u78 78),Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R Z6062 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R (R Z6738 u68 68) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4632,(R Z7685 u116 116),(R u15 Z741 15)⟩,⟨(R u38 Z1730 38),Z5297,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2743 113),Z6188,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,Z6902,Z3506,Z3506⟩⟩,⟨⟨Z969,Z4783,Z969,Z969⟩,⟨Z2115,Z5640,Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3741,Z7041,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z7051,(R u1 Z5 1)⟩,⟨Z974,Z4809,Z974,Z974⟩,⟨Z2125,(R Z5657 u32 32),Z2125,Z2125⟩,⟨Z2961,(R Z6399 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),Z4018,(R Z7202 u88 88),(R u65 Z237 65)⟩,⟨Z1181,Z4959,Z1181,Z1181⟩,⟨Z2330,Z5879,Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R (R Z6590 u99 99) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4252,(R Z7483 u116 116),Z512⟩,⟨Z1403,(R Z5137 u78 78),Z1403,Z1403⟩,⟨(R u113 Z2526 113),(R Z6068 u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z6748 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4648,(R Z7746 u98 98),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),Z5308,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2756 38),(R Z6199 u99 99),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3538,Z6909,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,Z7081,(R u65 Z31 65)⟩,⟨Z990,(R Z4851 u32 32),Z990,Z990⟩,⟨Z2156,(R Z5728 u32 32),Z2156,Z2156⟩,⟨Z3002,(R Z6454 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),(R Z4080 u32 32),(R (R Z7254 u98 98) u116 116),(R u15 Z305 15)⟩,⟨(R u90 Z1264 90),(R Z5008 u32 32),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2355,(R (R Z5976 u68 68) u88 88),Z2355,Z2355⟩,⟨(R Z3201 u30 30),Z6624,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z567,Z4362,(R Z7508 u88 88),Z567⟩,⟨(R u90 Z1432 90),(R Z5187 u78 78),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2544 49),Z6102,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z6777 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z765 15),Z4700,Z7813,(R u15 Z765 15)⟩,⟨Z1923,Z5452,Z1923,Z1923⟩,⟨(R u63 Z2808 63),Z6228,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,Z6942,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,Z7116,(R u65 Z69 65)⟩,⟨(R Z1071 u86 86),Z4891,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2204,(R Z5746 u32 32),Z2204,Z2204⟩,⟨(R u63 Z3037 63),Z6487,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z365,(R (R Z4148 u32 32) u78 78),Z7295,Z365⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5053,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2380,(R Z6007 u68 68),Z2380,Z2380⟩,⟨(R u63 Z3232 63),Z6695,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4484,(R (R Z7543 u88 88) u116 116),(R u15 Z620 15)⟩,⟨(R u94 Z1482 94),(R Z5236 u32 32),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2598 49),(R Z6134 u99 99),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R (R Z6826 u68 68) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4740 u32 32),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),Z5491,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6302,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3649,(R Z6973 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3976,(R Z7170 u116 116),(R Z165 u36 36)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z4918 u78 78),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5842,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3094 u44 44),(R (R Z6559 u98 98) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4204,(R Z7392 u116 116),(R u65 Z441 65)⟩,⟨Z1364,(R Z5089 u78 78),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6034,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6718 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4536 u32 32),(R Z7646 u98 98),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5265 u32 32),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),Z6163,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3463,Z6886,Z3463,Z3463⟩⟩,⟨⟨Z949,(R Z4766 u78 78),Z949,Z949⟩,⟨Z2084,(R Z5587 u32 32),Z2084,Z2084⟩,⟨(R u49 Z2917 49),(R (R Z6363 u88 88) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3710,Z7015,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z7058 u98 98),(R u1 Z18 1)⟩,⟨Z978,Z4826,Z978,Z978⟩,⟨Z2134,Z5690,Z2134,Z2134⟩,⟨Z2976,(R Z6414 u99 99),Z2976,Z2976⟩⟩,⟨⟨(R u22 Z261 22),Z4034,(R Z7207 u88 88),(R u22 Z261 22)⟩,⟨Z1188,Z4965,Z1188,Z1188⟩,⟨Z2340,(R Z5954 u68 68),Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R Z6595 u99 99),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4324,(R Z7489 u88 88),(R u15 Z531 15)⟩,⟨(R Z1418 u26 26),(R (R Z5144 u32 32) u78 78),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2530 113),Z6079,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R (R Z6754 u68 68) u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4660,(R Z7758 u98 98),(R u79 Z750 79)⟩,⟨(R u38 Z1873 38),Z5312,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u22 Z2768 22),Z6204,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3547,Z6916,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7087 u88 88),(R u1 Z36 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z4855 u32 32),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2165 108),(R Z5732 u32 32),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3008,(R Z6459 u99 99),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z315 15),Z4108,(R Z7264 u99 99),(R u15 Z315 15)⟩,⟨Z1280,Z5029,Z1280,Z1280⟩,⟨(R u38 Z2359 38),(R Z5983 u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3211,Z6660,Z3211,Z3211⟩⟩,⟨⟨Z586,(R Z4426 u32 32),(R (R (R Z7522 u88 88) u98 98) u99 99),Z586⟩,⟨Z1437,(R Z5191 u78 78),Z1437,Z1437⟩,⟨(R u49 Z2548 49),Z6110,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,(R Z6791 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z791 79),Z4712,Z7838,(R u79 Z791 79)⟩,⟨(R u38 Z1932 38),(R Z5458 u32 32),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2820 63),(R Z6238 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3595,(R Z6946 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R (R Z7134 u98 98) u116 116),(R u1 Z91 1)⟩,⟨(R u22 Z1077 22),Z4899,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u108 Z2219 108),(R Z5750 u32 32),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3051 127),(R (R Z6535 u98 98) u99 99),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4168 u78 78),(R (R Z7310 u88 88) u98 98),(R Z378 u40 40)⟩,⟨(R u90 Z1330 90),(R Z5058 u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2397 u78 78),(R Z6016 u68 68),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u63 Z3237 63),(R Z6702 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4500,(R Z7555 u88 88),(R u15 Z634 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5247 u32 32),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6139,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3433,(R (R (R Z6845 u68 68) u98 98) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u90 Z905 90),Z4748,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5495,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2866,(R Z6314 u99 99),Z2866,Z2866⟩,⟨Z3672,Z6980,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3984,Z7176,(R u1 Z199 1)⟩,⟨Z1150,Z4925,Z1150,Z1150⟩,⟨(R u108 Z2291 108),Z5849,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3100 108),(R Z6564 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4210 u32 32),(R (R Z7401 u88 88) u98 98),(R u65 Z450 65)⟩,⟨Z1376,(R Z5096 u78 78),Z1376,Z1376⟩,⟨(R Z2477 u44 44),Z6043,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3259 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4544 u32 32),(R Z7651 u98 98),(R u15 Z726 15)⟩,⟨Z1659,Z5288,Z1659,Z1659⟩,⟨(R u49 Z2719 49),Z6170,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,Z6893,Z3489,Z3489⟩⟩,⟨⟨Z953,Z4772,Z953,Z953⟩,⟨Z2104,(R Z5601 u32 32),Z2104,Z2104⟩,⟨(R u49 Z2929 49),(R Z6371 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3721,Z7032,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,Z7067,(R u65 Z22 65)⟩,⟨Z982,Z4835,Z982,Z982⟩,⟨Z2142,Z5700,Z2142,Z2142⟩,⟨(R Z2989 u26 26),Z6435,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z4046,(R Z7214 u88 88),(R u38 (R u22 Z267 22) 38)⟩,⟨(R u22 Z1195 22),Z4989,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2344,(R Z5959 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6607,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4342,(R Z7497 u88 88),(R u79 Z545 79)⟩,⟨(R u90 Z1423 90),(R Z5168 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2535 113),(R Z6090 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3316,(R Z6762 u68 68),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z754 79),Z4672,(R (R Z7766 u98 98) u116 116),(R u79 Z754 79)⟩,⟨Z1886,Z5439,Z1886,Z1886⟩,⟨Z2790,Z6218,Z2790,Z2790⟩,⟨Z3561,(R Z6929 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R Z7093 u88 88),(R u1 Z40 1)⟩,⟨Z1023,Z4879,Z1023,Z1023⟩,⟨Z2172,(R Z5736 u32 32),Z2172,Z2172⟩,⟨Z3012,Z6472,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z328 79),(R Z4122 u78 78),Z7282,(R u79 Z328 79)⟩,⟨(R u90 Z1318 90),Z5039,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2363 38),(R (R Z5992 u68 68) u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3217,Z6666,Z3217,Z3217⟩⟩,⟨⟨(R u108 Z595 108),Z4452,(R (R (R Z7528 u88 88) u98 98) u116 116),(R u108 Z595 108)⟩,⟨Z1447,(R Z5211 u32 32),Z1447,Z1447⟩,⟨(R u113 Z2572 113),(R Z6116 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R (R (R Z6797 u68 68) u88 88) u99 99),Z3392,Z3392⟩⟩,⟨⟨(R Z810 u78 78),Z4724,(R Z7850 u116 116),(R Z810 u78 78)⟩,⟨(R u38 Z1942 38),(R Z5462 u32 32),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2834 127),(R Z6260 u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,(R Z6951 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7148,(R u1 Z104 1)⟩,⟨(R u22 Z1083 22),Z4903,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5819,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3062 127),(R Z6540 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4176 u78 78),(R Z7319 u88 88),Z406⟩,⟨(R u90 Z1334 90),(R Z5065 u78 78),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2401,(R Z6022 u68 68),Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R Z6708 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4512,(R Z7563 u88 88),(R u79 Z659 79)⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),Z5255,(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨Z2662,Z6148,Z2662,Z2662⟩,⟨Z3451,(R Z6873 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z922,(R Z4753 u78 78),Z922,Z922⟩,⟨(R u104 Z2065 104),Z5501,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2882 u40 40),(R Z6338 u116 116),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3682,(R Z6997 u98 98),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4001,(R Z7188 u88 88),(R u1 Z212 1)⟩,⟨Z1155,Z4933,Z1155,Z1155⟩,⟨Z2317,Z5853,Z2317,Z2317⟩,⟨(R u108 Z3116 108),(R Z6571 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z460,Z4228,(R Z7409 u88 88),Z460⟩,⟨Z1387,(R Z5101 u78 78),Z1387,Z1387⟩,⟨(R u108 Z2493 108),Z6050,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3264,(R Z6732 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R Z4550 u32 32),Z7677,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5294,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),Z6182,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,Z6899,Z3498,Z3498⟩⟩,⟨⟨Z965,Z4780,Z965,Z965⟩,⟨Z2109,(R Z5605 u32 32),Z2109,Z2109⟩,⟨(R u113 Z2943 113),(R Z6380 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3735,Z7036,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,Z7074,(R u65 Z27 65)⟩,⟨Z986,Z4845,Z986,Z986⟩,⟨Z2146,Z5705,Z2146,Z2146⟩,⟨(R u90 Z2995 90),Z6442,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4056,(R (R Z7248 u98 98) u99 99),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1235,Z4999,Z1235,Z1235⟩,⟨(R u38 Z2350 38),(R Z5964 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3194,(R Z6618 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),Z4354,(R (R Z7502 u88 88) u98 98),(R u79 Z556 79)⟩,⟨Z1427,(R Z5177 u78 78),Z1427,Z1427⟩,⟨(R u113 Z2540 113),Z6095,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z6767 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z759 15),Z4688,(R Z7793 u99 99),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),Z5447,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6223 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3578,Z6933,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7110,(R u1 Z44 1)⟩,⟨Z1063,Z4885,Z1063,Z1063⟩,⟨Z2181,(R Z5741 u32 32),Z2181,Z2181⟩,⟨(R u63 Z3024 63),(R Z6482 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4140 u78 78),(R Z7291 u116 116),(R u79 Z340 79)⟩,⟨(R u90 Z1322 90),Z5047,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2367,(R Z5998 u68 68),Z2367,Z2367⟩,⟨(R u94 Z3221 94),Z6672,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u108 Z610 108),Z4466,(R (R (R Z7536 u88 88) u99 99) u116 116),(R u108 Z610 108)⟩,⟨(R Z1470 u30 30),Z5219,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2594,Z6124,Z2594,Z2594⟩,⟨Z3397,(R (R Z6804 u68 68) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4733 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5486,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z2846 127),Z6290,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,(R Z6957 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z158,Z3883,Z7162,Z158⟩,⟨(R u22 Z1092 22),(R (R Z4910 u32 32) u78 78),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5835,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3073,(R Z6554 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z426 1),(R Z4188 u78 78),(R Z7356 u98 98),(R u1 Z426 1)⟩,⟨Z1344,(R Z5069 u78 78),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6714 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z684,(R Z4527 u32 32),(R (R Z7588 u98 98) u99 99),Z684⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5261 u32 32),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u36 36),(R Z6158 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3456,(R (R Z6881 u68 68) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z939,(R Z4761 u78 78),Z939,Z939⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5505,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u104 Z2888 104),(R Z6350 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3697,(R Z7007 u99 99),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4005 u32 32),Z7198,(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z4953,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2326,Z5869,Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R Z6580 u99 99),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4240,Z7432,(R u90 Z488 90)⟩,⟨Z1392,(R Z5126 u78 78),Z1392,Z1392⟩,⟨(R u49 Z2511 49),(R Z6063 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z6742 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4634,Z7687,(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),Z5300,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6194 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3527,(R Z6903 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z970,Z4800,Z970,Z970⟩,⟨Z2116,Z5647,Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3756,(R Z7043 u98 98),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z7052,(R u1 Z6 1)⟩,⟨Z975,Z4810,Z975,Z975⟩,⟨Z2130,(R Z5659 u32 32),Z2130,Z2130⟩,⟨Z2965,(R Z6410 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),Z4024,(R Z7203 u88 88),(R u65 Z238 65)⟩,⟨(R u22 Z1183 22),Z4961,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2331,Z5886,Z2331,Z2331⟩,⟨(R u127 Z3152 127),(R (R Z6591 u99 99) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4318,Z7485,(R u15 Z518 15)⟩,⟨Z1404,(R (R Z5140 u32 32) u78 78),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6071,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),(R Z6749 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4653,(R Z7747 u98 98),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),Z5309,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u22 Z2757 22),(R Z6200 u99 99),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3539,Z6913,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R Z7083 u88 88),(R u65 Z32 65)⟩,⟨Z998,(R Z4852 u32 32),Z998,Z998⟩,⟨(R Z2158 u44 44),(R Z5729 u32 32),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u90 Z3004 90),(R Z6455 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4092,(R Z7255 u98 98),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),(R Z5009 u32 32),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u38 Z2356 38),(R Z5978 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3202 u30 30),Z6626,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z573,Z4364,(R (R Z7509 u88 88) u116 116),Z573⟩,⟨(R u90 Z1433 90),(R Z5188 u78 78),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2545 49),Z6103,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R Z6778 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z767 15),Z4704,Z7814,(R u15 Z767 15)⟩,⟨(R u38 Z1929 38),Z5453,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2811 63),Z6230,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,(R Z6943 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3864,Z7117,(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1072 u86 86),Z4894,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2212 u44 44),(R Z5747 u32 32),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z6490,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z374,(R Z4158 u78 78),(R Z7297 u98 98),Z374⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5054,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2386,(R Z6008 u68 68),Z2386,Z2386⟩,⟨(R u63 Z3233 63),Z6696,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4488,(R Z7544 u88 88),(R u15 Z621 15)⟩,⟨(R u94 Z1483 94),Z5243,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2610 49),(R Z6135 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R Z6827 u68 68),Z3418,Z3418⟩⟩,⟨⟨Z864,Z4744,Z864,Z864⟩,⟨(R u104 Z2006 104),Z5492,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2855,(R Z6310 u98 98),Z2855,Z2855⟩,⟨Z3651,Z6974,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z3978 u78 78),(R Z7171 u116 116),(R Z166 u36 36)⟩,⟨Z1129,(R Z4920 u78 78),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5843,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3095 u44 44),(R (R Z6560 u98 98) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4206,Z7397,(R u65 Z446 65)⟩,⟨Z1366,(R Z5090 u78 78),Z1366,Z1366⟩,⟨Z2454,Z6035,Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R Z6719 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4538 u32 32),(R Z7648 u98 98),(R Z695 u30 30)⟩,⟨(R u94 Z1644 94),(R Z5266 u32 32),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2706 49),Z6164,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R Z6887 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z950,(R Z4767 u78 78),Z950,Z950⟩,⟨Z2086,Z5591,Z2086,Z2086⟩,⟨(R u49 Z2920 49),(R (R Z6364 u88 88) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3716,Z7023,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7060,(R u65 Z19 65)⟩,⟨Z979,(R Z4827 u32 32),Z979,Z979⟩,⟨Z2135,Z5691,Z2135,Z2135⟩,⟨Z2977,(R Z6416 u99 99),Z2977,Z2977⟩⟩,⟨⟨(R u38 Z262 38),Z4036,(R Z7211 u88 88),(R u38 Z262 38)⟩,⟨Z1189,(R Z4980 u32 32),Z1189,Z1189⟩,⟨Z2341,(R Z5955 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3163 127),(R Z6596 u99 99),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4326 u32 32),(R (R Z7491 u88 88) u98 98),(R u79 Z539 79)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5145 u32 32) u78 78),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u113 Z2531 113),Z6080,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z6756 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4661,(R (R Z7763 u98 98) u116 116),(R u79 Z751 79)⟩,⟨(R u38 Z1874 38),Z5431,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 (R u22 Z2769 22) 38),Z6210,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,⟨Z3553,Z6917,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R Z7089 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z4856 u32 32),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u108 Z2166 108),(R Z5733 u32 32),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3009 90),(R Z6460 u99 99),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z317 15),Z4112,Z7268,(R u15 Z317 15)⟩,⟨Z1287,Z5033,Z1287,Z1287⟩,⟨Z2360,(R Z5984 u68 68),Z2360,Z2360⟩,⟨(R u94 Z3212 94),(R Z6662 u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4428 u32 32),(R (R Z7523 u88 88) u98 98),(R Z587 u44 44)⟩,⟨Z1438,(R Z5192 u78 78),Z1438,Z1438⟩,⟨(R u49 Z2549 49),Z6112,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,(R (R Z6793 u68 68) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z792 79),Z4716,Z7839,(R u79 Z792 79)⟩,⟨(R u38 Z1933 38),(R Z5459 u32 32),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2821 63),Z6246,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3596,(R Z6947 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7135 u98 98),(R u1 Z92 1)⟩,⟨(R u22 Z1079 22),Z4900,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u108 Z2225 108),(R Z5751 u32 32),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3056 127),(R (R Z6536 u98 98) u99 99),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4170 u78 78),(R (R Z7311 u88 88) u99 99),(R u104 Z383 104)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5060 u78 78),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R Z2398 u78 78) u102 102),(R (R Z6018 u68 68) u116 116),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3238 63),(R Z6703 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4504,(R Z7556 u88 88),(R u79 Z656 79)⟩,⟨(R u94 Z1530 94),Z5251,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2652,Z6140,Z2652,Z2652⟩,⟨Z3434,(R (R Z6846 u68 68) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u90 Z910 90),Z4749,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5498,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2872,Z6320,Z2872,Z2872⟩,⟨Z3675,Z6981,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3990,(R Z7178 u98 98),(R u1 Z201 1)⟩,⟨Z1151,(R Z4926 u32 32),Z1151,Z1151⟩,⟨Z2300,Z5850,Z2300,Z2300⟩,⟨(R u108 Z3107 108),(R Z6566 u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4211 u32 32),(R Z7405 u88 88),(R u65 Z452 65)⟩,⟨Z1377,(R Z5098 u78 78),Z1377,Z1377⟩,⟨(R Z2478 u40 40),(R Z6046 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),(R Z6729 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4545 u32 32),(R Z7658 u99 99),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5289,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z6174,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3493,Z6895,Z3493,Z3493⟩⟩,⟨⟨Z960,(R Z4773 u32 32),Z960,Z960⟩,⟨Z2105,(R Z5602 u32 32),Z2105,Z2105⟩,⟨(R u49 Z2930 49),(R Z6372 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3722,Z7033,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R Z7068 u88 88),(R u65 Z23 65)⟩,⟨Z983,Z4837,Z983,Z983⟩,⟨Z2143,Z5702,Z2143,Z2143⟩,⟨(R Z2990 u26 26),Z6436,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4048,(R Z7235 u116 116),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1198 22),(R Z4991 u32 32),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2345,(R Z5960 u68 68),Z2345,Z2345⟩,⟨Z3177,Z6608,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4344,(R (R Z7498 u88 88) u116 116),(R u79 Z550 79)⟩,⟨(R u90 Z1424 90),(R Z5173 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2536 113),(R Z6091 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R Z6763 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z755 79),Z4676,(R (R Z7767 u98 98) u116 116),(R u79 Z755 79)⟩,⟨Z1887,Z5440,Z1887,Z1887⟩,⟨(R Z2800 u102 102),Z6219,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3572,Z6930,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R Z7094 u88 88),(R u1 Z41 1)⟩,⟨(R u22 Z1025 22),Z4880,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 Z2174 108),(R Z5737 u32 32),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3018,Z6478,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R Z4124 u78 78),(R Z7287 u116 116),(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5040,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2364,(R (R Z5994 u68 68) u99 99),Z2364,Z2364⟩,⟨(R u94 Z3218 94),Z6667,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u108 Z601 108),Z4456,(R (R Z7529 u88 88) u98 98),(R u108 Z601 108)⟩,⟨Z1464,Z5214,Z1464,Z1464⟩,⟨(R u113 Z2574 113),Z6118,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3393,(R (R Z6798 u68 68) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4726,Z7851,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1943 38),(R Z5463 u32 32),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2837 127),Z6280,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3633,(R Z6953 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,Z7150,(R u65 Z126 65)⟩,⟨(R u22 Z1086 22),(R Z4904 u78 78),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2275 108),Z5820,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3063 127),(R Z6546 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4180 u78 78),(R Z7340 u116 116),(R u1 Z411 1)⟩,⟨(R u90 Z1338 90),(R Z5066 u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6023 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6710,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4522 u32 32),(R (R Z7564 u88 88) u116 116),(R u79 Z660 79)⟩,⟨Z1553,Z5256,Z1553,Z1553⟩,⟨Z2665,Z6154,Z2665,Z2665⟩,⟨Z3452,(R (R Z6878 u68 68) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z925,(R Z4755 u78 78),Z925,Z925⟩,⟨(R u104 Z2066 104),Z5502,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2883 u40 40),(R Z6340 u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3684,(R (R Z6998 u98 98) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4002,Z7190,(R u1 Z213 1)⟩,⟨Z1167,Z4934,Z1167,Z1167⟩,⟨Z2318,Z5863,Z2318,Z2318⟩,⟨(R Z3119 u116 116),(R Z6572 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z472,Z4230,(R Z7410 u88 88),Z472⟩,⟨Z1388,(R Z5115 u78 78),Z1388,Z1388⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6054,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3265 63),(R (R Z6734 u68 68) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4552 u32 32),Z7683,(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5295,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6184,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,Z6900,Z3500,Z3500⟩⟩,⟨⟨Z966,Z4781,Z966,Z966⟩,⟨Z2110,(R Z5606 u32 32),Z2110,Z2110⟩,⟨(R u113 Z2946 113),(R Z6386 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3737,Z7038,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,Z7078,(R u65 Z28 65)⟩,⟨Z987,Z4846,Z987,Z987⟩,⟨Z2153,Z5706,Z2153,Z2153⟩,⟨Z2997,Z6444,Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4062,(R Z7249 u98 98),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R Z1259 u26 26),(R Z5004 u32 32),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,(R Z5966 u68 68),Z2351,Z2351⟩,⟨Z3198,(R Z6620 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),Z4356,(R (R Z7503 u88 88) u99 99),(R u79 Z557 79)⟩,⟨Z1428,(R Z5182 u78 78),Z1428,Z1428⟩,⟨Z2541,Z6096,Z2541,Z2541⟩,⟨Z3324,(R (R Z6769 u68 68) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),Z4692,(R Z7796 u99 99),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z5448,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6224 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3579,Z6934,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7112,(R u1 Z45 1)⟩,⟨Z1064,Z4886,Z1064,Z1064⟩,⟨(R Z2187 u98 98),(R Z5743 u32 32),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3025 63),(R Z6483 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4142 u78 78),Z7292,(R u79 Z343 79)⟩,⟨(R u90 Z1323 90),Z5048,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u38 Z2368 38),(R Z5999 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u94 Z3222 94),(R Z6691 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z612 u68 68),Z4468,(R (R Z7537 u88 88) u99 99),(R Z612 u68 68)⟩,⟨(R Z1471 u30 30),Z5220,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2595 49),(R Z6130 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,(R (R Z6805 u68 68) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4734,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,Z5487,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6292,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,(R Z6958 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z162,Z3885,(R Z7167 u116 116),Z162⟩,⟨(R u22 Z1095 22),(R Z4914 u78 78),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2280 108),Z5838,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3080,(R Z6555 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),Z4194,(R Z7360 u98 98),(R u65 Z434 65)⟩,⟨Z1349,(R Z5070 u78 78),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6030,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6715 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,(R Z4528 u32 32),(R (R Z7594 u98 98) u116 116),Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5262 u32 32),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2672 u36 36),(R Z6159 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3458,(R (R Z6882 u68 68) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z940,(R Z4762 u78 78),Z940,Z940⟩,⟨(R u104 Z2076 104),Z5506,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2899 104),(R Z6354 u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3699,Z7010,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4006 u32 32),(R Z7199 u116 116),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),Z4954,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2327,Z5870,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z6586 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4242,Z7433,(R u90 Z499 90)⟩,⟨Z1393,(R (R Z5127 u32 32) u78 78),Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R Z6064 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R Z6744 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4636,(R (R Z7737 u98 98) u99 99),(R u79 Z743 79)⟩,⟨Z1782,Z5305,Z1782,Z1782⟩,⟨(R u113 Z2745 113),(R Z6195 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3528,Z6905,Z3528,Z3528⟩⟩,⟨⟨Z971,Z4801,Z971,Z971⟩,⟨Z2119,Z5650,Z2119,Z2119⟩,⟨(R u113 Z2955 113),(R Z6394 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3758,Z7047,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7054 u88 88),(R u1 Z7 1)⟩,⟨Z976,Z4811,Z976,Z976⟩,⟨Z2131,(R Z5660 u32 32),Z2131,Z2131⟩,⟨Z2966,(R Z6411 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z239 65),Z4028,(R (R Z7205 u88 88) u98 98),(R u65 Z239 65)⟩,⟨(R u22 Z1185 22),Z4962,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2338,(R Z5918 u99 99),Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R (R Z6592 u99 99) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4320,(R Z7486 u116 116),(R u15 Z519 15)⟩,⟨Z1414,(R (R Z5141 u32 32) u78 78),Z1414,Z1414⟩,⟨(R u113 Z2528 113),Z6072,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R (R Z6750 u68 68) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4656,(R Z7755 u98 98),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),Z5310,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2761 38),Z6202,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3540,(R Z6914 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R (R Z7085 u88 88) u98 98),(R u65 Z34 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4853 u32 32),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R Z2159 u44 44),(R Z5730 u32 32),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u90 Z3006 90),(R Z6456 u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4094,(R Z7256 u98 98),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),(R Z5010 u32 32),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u38 Z2357 38),(R Z5980 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3203 u30 30),Z6628,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z576,Z4366,(R Z7510 u88 88),Z576⟩,⟨(R u90 Z1434 90),(R Z5189 u78 78),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2546 49),Z6104,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R (R Z6779 u68 68) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z789 79),Z4706,(R Z7815 u116 116),(R u79 Z789 79)⟩,⟨(R u38 Z1930 38),(R Z5456 u32 32),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2814 63),Z6232,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,Z6944,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7131 u98 98),Z88⟩,⟨(R Z1074 u86 86),Z4897,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2214 u44 44),(R Z5748 u32 32),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z6492,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4160 u78 78),(R Z7307 u88 88),(R Z375 u40 40)⟩,⟨(R u90 Z1328 90),Z5055,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2395 u102 102),(R Z6014 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3234 63),Z6698,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4496,(R Z7545 u88 88),(R u15 Z622 15)⟩,⟨Z1490,Z5244,Z1490,Z1490⟩,⟨(R u113 Z2633 113),(R Z6136 u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R (R Z6842 u68 68) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R Z888 u26 26),Z4746,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2007 104),Z5493,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2859,(R Z6311 u98 98),Z2859,Z2859⟩,⟨Z3665,Z6978,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z3980 u78 78),Z7172,(R Z167 u36 36)⟩,⟨Z1130,Z4922,Z1130,Z1130⟩,⟨(R u108 Z2287 108),Z5844,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3096 u44 44),(R Z6562 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4208,(R Z7398 u88 88),(R u65 Z447 65)⟩,⟨Z1367,(R (R Z5091 u32 32) u78 78),Z1367,Z1367⟩,⟨(R (R Z2475 u40 40) u44 44),Z6036,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z6721 u68 68) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4540 u32 32),(R (R Z7649 u98 98) u116 116),(R Z696 u30 30)⟩,⟨(R u94 Z1645 94),(R Z5267 u32 32),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2707 49),Z6166,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,Z6889,Z3467,Z3467⟩⟩,⟨⟨Z951,Z4769,Z951,Z951⟩,⟨Z2095,Z5595,Z2095,Z2095⟩,⟨(R u49 Z2921 49),(R (R Z6366 u88 88) u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3718,Z7026,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,Z7062,(R u65 Z20 65)⟩,⟨Z980,Z4831,Z980,Z980⟩,⟨Z2136,Z5695,Z2136,Z2136⟩,⟨Z2986,Z6426,Z2986,Z2986⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z4040,(R (R Z7212 u88 88) u116 116),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1192,Z4984,Z1192,Z1192⟩,⟨Z2342,(R Z5956 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z6598 u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4328 u32 32),(R (R Z7492 u88 88) u99 99),(R u79 Z543 79)⟩,⟨(R u90 Z1421 90),(R (R Z5146 u32 32) u78 78),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2532 113),Z6087,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R Z6760 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4664,(R Z7764 u98 98),(R u79 Z752 79)⟩,⟨(R u38 Z1875 38),(R Z5432 u32 32),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z6211,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,⟨Z3555,(R Z6918 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R Z7091 u88 88),(R u1 Z38 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4857 u32 32),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2168,(R Z5734 u32 32),Z2168,Z2168⟩,⟨(R u90 Z3010 90),Z6464,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z318 15),Z4118,Z7270,(R u15 Z318 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5035,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2361,(R (R Z5990 u68 68) u98 98),Z2361,Z2361⟩,⟨(R u94 Z3213 94),(R Z6663 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z588 u44 44),Z4440,(R (R Z7525 u88 88) u98 98),(R Z588 u44 44)⟩,⟨Z1439,Z5209,Z1439,Z1439⟩,⟨(R u49 Z2550 49),(R Z6114 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R (R Z6794 u68 68) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z793 79),Z4718,(R Z7841 u116 116),(R u79 Z793 79)⟩,⟨(R u38 Z1934 38),(R Z5460 u32 32),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2826 63),(R Z6255 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R (R Z6949 u88 88) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7136 u98 98),(R u1 Z100 1)⟩,⟨(R u22 Z1080 22),Z4901,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2241 u99 99),(R Z5752 u32 32),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3057 127),(R Z6538 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4172 u78 78),(R (R Z7317 u88 88) u116 116),(R u104 Z394 104)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5061 u78 78),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R (R Z2399 u78 78) u102 102),(R (R Z6019 u68 68) u116 116),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u63 Z3239 63),(R Z6704 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4508,(R (R Z7561 u88 88) u116 116),(R u79 Z657 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5253,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2656,Z6146,Z2656,Z2656⟩,⟨Z3436,(R (R Z6847 u68 68) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R Z913 u86 86),Z4750,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5499,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2880 u40 40),Z6334,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3677,(R (R Z6992 u98 98) u99 99),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3992,(R Z7185 u116 116),(R u1 Z206 1)⟩,⟨Z1153,Z4929,Z1153,Z1153⟩,⟨Z2313,Z5851,Z2313,Z2313⟩,⟨(R u108 Z3109 108),(R Z6568 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z455,(R Z4212 u32 32),(R Z7407 u88 88),Z455⟩,⟨Z1381,(R Z5099 u78 78),Z1381,Z1381⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6047 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3261 127),(R Z6730 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4547 u32 32),Z7663,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5290,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6178 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3495,Z6897,Z3495,Z3495⟩⟩,⟨⟨Z961,Z4776,Z961,Z961⟩,⟨Z2107,(R Z5603 u32 32),Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R Z6378 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3724,(R Z7034 u116 116),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,Z7070,(R u65 Z24 65)⟩,⟨Z984,(R Z4838 u32 32),Z984,Z984⟩,⟨Z2144,Z5703,Z2144,Z2144⟩,⟨(R Z2991 u26 26),(R Z6438 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4052 u78 78),Z7236,(R (R Z295 u78 78) u102 102)⟩,⟨Z1201,Z4995,Z1201,Z1201⟩,⟨Z2347,(R Z5962 u68 68),Z2347,Z2347⟩,⟨Z3182,Z6615,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),Z4346,(R Z7499 u88 88),(R u79 Z551 79)⟩,⟨Z1425,(R Z5174 u78 78),Z1425,Z1425⟩,⟨(R u113 Z2537 113),(R Z6092 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R Z6765 u68 68) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z757 79),Z4680,(R Z7768 u98 98),(R u79 Z757 79)⟩,⟨Z1891,Z5442,Z1891,Z1891⟩,⟨(R Z2801 u86 86),Z6220,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3574,Z6931,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R Z7108 u98 98),(R u1 Z42 1)⟩,⟨(R u22 Z1031 22),Z4882,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u108 Z2175 108),(R Z5739 u32 32),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3019 63),Z6479,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4130 u78 78),Z7288,(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5041,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u38 Z2365 38),(R (R Z5995 u68 68) u99 99),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u94 Z3219 94),Z6668,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u108 Z604 108),Z4458,(R (R Z7530 u88 88) u98 98),(R u108 Z604 108)⟩,⟨Z1465,Z5215,Z1465,Z1465⟩,⟨(R u113 Z2576 113),Z6120,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3394,(R (R Z6802 u68 68) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4728,(R Z7852 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1944 38),Z5481,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2840 127),(R Z6282 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,(R Z6955 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,Z7159,(R u65 Z128 65)⟩,⟨(R u22 Z1088 22),(R Z4906 u78 78),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5828,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3068,(R Z6547 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4184 u78 78),Z7341,(R u1 Z414 1)⟩,⟨Z1341,(R Z5067 u78 78),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6024 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z6712,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4524 u32 32),(R (R Z7565 u88 88) u116 116),(R Z669 u78 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5257,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2669,Z6155,Z2669,Z2669⟩,⟨Z3454,(R Z6879 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z926,(R Z4756 u78 78),Z926,Z926⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5503,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2884 u40 40),Z6344,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3686,(R Z6999 u98 98),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4003,(R Z7192 u98 98),(R u65 Z221 65)⟩,⟨Z1168,Z4935,Z1168,Z1168⟩,⟨Z2319,Z5865,Z2319,Z2319⟩,⟨Z3124,(R Z6578 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R Z483 u26 26),Z4232,Z7411,(R Z483 u26 26)⟩,⟨Z1389,(R (R Z5116 u32 32) u78 78),Z1389,Z1389⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6056,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3266 63),(R Z6736 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4628,Z7684,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5296,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z6186,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3505,Z6901,Z3505,Z3505⟩⟩,⟨⟨Z967,Z4782,Z967,Z967⟩,⟨Z2112,(R Z5607 u32 32),Z2112,Z2112⟩,⟨(R u113 Z2947 113),(R Z6388 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3739,(R Z7039 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3820,(R Z7079 u116 116),(R u65 Z29 65)⟩,⟨Z988,Z4847,Z988,Z988⟩,⟨Z2154,Z5707,Z2154,Z2154⟩,⟨(R u90 Z2998 90),Z6446,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4064,(R Z7251 u98 98),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R Z1260 u26 26),(R Z5005 u32 32),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,(R Z5970 u68 68),Z2352,Z2352⟩,⟨(R Z3199 u30 30),Z6622,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z562,Z4358,(R Z7504 u88 88),Z562⟩,⟨Z1429,(R Z5183 u78 78),Z1429,Z1429⟩,⟨(R u49 Z2542 49),Z6098,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z6775 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z762 15),Z4694,Z7804,(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),Z5450,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6226,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3585,(R Z6936 u98 98),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7114,(R u65 Z66 65)⟩,⟨Z1065,Z4887,Z1065,Z1065⟩,⟨Z2189,(R Z5744 u32 32),Z2189,Z2189⟩,⟨(R u63 Z3031 63),(R Z6484 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4144 u78 78),(R Z7293 u88 88),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),Z5050,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2375,(R Z6000 u68 68),Z2375,Z2375⟩,⟨(R u94 Z3223 94),(R Z6692 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z618,(R Z4470 u32 32),(R (R Z7538 u88 88) u99 99),Z618⟩,⟨(R u94 Z1478 94),Z5221,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2596 49),(R Z6131 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,(R (R Z6808 u68 68) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4736,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,Z5489,Z1990,Z1990⟩,⟨(R u127 Z2849 127),(R Z6294 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,Z6969,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3902 u78 78),Z7168,(R Z163 u36 36)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z4916 u78 78),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5839,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3082,(R Z6556 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),Z4196,(R Z7361 u98 98),(R u65 Z437 65)⟩,⟨Z1355,(R Z5071 u78 78),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6031,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6716 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4532 u32 32),(R (R Z7643 u98 98) u99 99),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5263 u32 32),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2673 u36 36),(R Z6160 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3460,(R Z6883 u68 68),Z3460,Z3460⟩⟩,⟨⟨Z941,(R Z4764 u78 78),Z941,Z941⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5507,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6356 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3703,Z7012,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4007 u32 32),Z7200,(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z4955 u32 32),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2328,Z5871,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z6587 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4244,(R Z7451 u98 98),(R u90 Z501 90)⟩,⟨Z1394,(R Z5134 u78 78),Z1394,Z1394⟩,⟨(R u49 Z2524 49),(R Z6066 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R Z6746 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4640,(R (R Z7739 u98 98) u99 99),(R u79 Z744 79)⟩,⟨Z1783,Z5306,Z1783,Z1783⟩,⟨Z2750,(R Z6196 u98 98),Z2750,Z2750⟩,⟨Z3531,(R Z6907 u98 98),Z3531,Z3531⟩⟩,⟨⟨Z972,(R Z4802 u32 32),Z972,Z972⟩,⟨Z2121,Z5651,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z6396 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3759,Z7049,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34441 ok34441)
