import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 909804095509299212) (lf 57349)) (node (lf 10773348921001831055364) (lf 927847087293972544) (lf 13288128560) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 8265123225404600696878) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 1004423674591936554) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209028) (lf 3227973) (lf 945837291111645204) (lf 79791760605869320014209028)) (node (lf 1053944578863022218) (lf 1135043458626453624) (lf 8117450201319434911804) (lf 1053944578863022218)) (node (lf 59929625501773) (lf 8265105220901695832128) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941613) (lf 12617244732) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3309929) (lf 8707755005684329529380) (lf 1220629)) (node (lf 133603213631667) (lf 1117005965339246608) (lf 9002956974950468698186) (lf 133603213631667)) (node (lf 133605092925651) (lf 1564767) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 15838576735) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832607387) (lf 900827138058944536) (lf 936842186350592042) (lf 14832607387)) (node (lf 9224227824150619963546) (lf 819747496258879528) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 860280997248581652) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 891787499989942280) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335435) (lf 3522847) (lf 107761535320076) (lf 1335435)) (node (lf 127005875314855) (lf 927851487487967304) (lf 1062970465587003440) (lf 127005875314855)) (node (lf 40136939708425) (lf 954863182198439990) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 122609640030256) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3457357) (lf 114359142055956) (lf 5033517067)) (node (lf 7315365937) (lf 954855485616750608) (lf 114361826410556) (lf 7315365937)) (node (lf 100949364644900102929465358) (lf 8043708267617806041160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 990899676537126980) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235077) (lf 3506553) (lf 765703199339659302) (lf 117108257235077)) (node (lf 134152365310100) (lf 7895963151853741735960) (lf 14764802140) (lf 134152365310100)) (node (lf 46734814781461) (lf 1004406080123928584) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295481) (lf 630578718380752904) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 990895282853150860) (lf 1008898686447255592) (lf 7674755355251759988778) (lf 990895282853150860)) (node (lf 2072765) (lf 9150449844055423057960) (lf 2072765) (lf 2072765)) (node (lf 68725718556749) (lf 1062930883168428052) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105595) (lf 8707529812508821061644) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 134149814779916) (lf 9463472261)) (node (lf 31338833174537) (lf 123158389325900) (lf 103361072824376) (lf 31338833174537)) (node (lf 110514207752328) (lf 9298023806540972556346) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449927751) (lf 1004418177570586674) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301739535) (lf 3293523) (lf 765702100364902436) (lf 5301739535)) (node (lf 96218744414351) (lf 1116988373152940048) (lf 9002902928456405270596) (lf 96218744414351)) (node (lf 1712209) (lf 963886874261880908) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 990900776048754758) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 95668450910254) (lf 11140530214) (lf 14429905047)) (node (lf 855784546461073558) (lf 9150422813661565763608) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134705007206549) (lf 1004392886252634124) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255135803) (lf 747672308692598792) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826971) (lf 1008913530592428078) (lf 936846584397054000) (lf 1826971)) (node (lf 1153027620231151776) (lf 9298113868637915480104) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778327) (lf 990882084351082532) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 6936723446222775697420) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 6936741465019331723284) (lf 11208302727)) (node (lf 92919873962120) (lf 1008922875703066708) (lf 13959299128) (lf 92919873962120)) (node (lf 1053955576127045770) (lf 8043681241621995257920) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13282196222757367775272) (lf 122609103093816) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 82209907429036952849072136) (lf 3277149) (lf 846766893926121508) (lf 82209907429036952849072136)) (node (lf 35737416572945) (lf 1116998268757737488) (lf 9003002007648207601732) (lf 35737416572945)) (node (lf 12396644407632368042000) (lf 9150593980134220103758) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104933028083) (lf 14094426194) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959644171) (lf 13086851088) (lf 801734195516145706) (lf 3959644171)) (node (lf 1531963) (lf 981868287690899480) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 909804096918732812) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68726792364093) (lf 9127264264) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1843361) (lf 864793393975787578) (lf 936852081955274800) (lf 1843361)) (node (lf 97926681079912863791333380) (lf 864786791067549742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005126304) (lf 105014769418282) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17248821441) (lf 76969572433932) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155655) (lf 3457297) (lf 1062926485121597452) (lf 155655)) (node (lf 1368103) (lf 963875884313002048) (lf 990902974870536240) (lf 1368103)) (node (lf 118210990497927) (lf 7379562420672666271798) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 1099000916034355242) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 3162439) (lf 1098959680723943444) (lf 92919001325701)) (node (lf 3288686605) (lf 864774695634010128) (lf 7453376421863937851452) (lf 3288686605)) (node (lf 51132458639373) (lf 9298140903429819285568) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 1062954528037240892) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981044251920580612) (lf 3285391) (lf 8707773020082839044132) (lf 10182981044251920580612)) (node (lf 12685041813) (lf 1117009263874179088) (lf 8707854105766852788298) (lf 12685041813)) (node (lf 133605361377491) (lf 860268901815189512) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 16375513183) (lf 16712130803) (lf 16712130803))) (node (node (lf 12684894349) (lf 954870333587488792) (lf 1062942977796014122) (lf 12684894349)) (node (lf 68723839311931) (lf 9150404808059149271080) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029609626) (lf 860290892853379092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 9127657480) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 108861046964236) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 1008916278633300040) (lf 11945836594) (lf 6715398561535624495238)) (node (lf 57729796874309) (lf 8265096208204882935862) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 120952655151152) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3440975) (lf 129752305074196) (lf 13624254603)) (node (lf 7315169293) (lf 1116985074618007568) (lf 120958896275516) (lf 7315169293)) (node (lf 114912858300559) (lf 9150539933640156676168) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753462198480) (lf 1062957271447494724) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1237015) (lf 3375485) (lf 93469628776486) (lf 1237015)) (node (lf 31339772796951) (lf 7084333434206809341976) (lf 16375513192) (lf 31339772796951)) (node (lf 64327672045589) (lf 945860934235734024) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515496) (lf 6051198663690790535176) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 778273) (lf 878301994572759086) (lf 8707800044979138199594) (lf 778273)) (node (lf 516151) (lf 9150485872852442087464) (lf 516151) (lf 516151)) (node (lf 15101305051) (lf 1004406082002976804) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 738667308461096972) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 7231862348601457147924) (lf 10000375941)) (node (lf 26940786647049) (lf 138551552344140) (lf 936856480001851448) (lf 26940786647049)) (node (lf 50033081294923) (lf 1116994970222952506) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 990896933328093234) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 3408215) (lf 93469494558756) (lf 11745222791)) (node (lf 1071961176664260750) (lf 954863182198259728) (lf 8117477227315245695044) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 1135023662652096588) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315731) (lf 1004418179181199434) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330428900450345598996) (lf 92369915805712) (lf 103365233573926) (lf 10330428900450345598996)) (node (lf 9076653868811560468630) (lf 7600923333064909127704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 860285394758287372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980598971) (lf 6936741458422261956616) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564815) (lf 837769597188259894) (lf 103358120001584) (lf 1564815)) (node (lf 581699) (lf 9150566937645734903848) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 1099000915631702052) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 6567806579146423091212) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 9002776801278559600660) (lf 11208417415)) (node (lf 1400875) (lf 981902379597906006) (lf 1098993765584617528) (lf 1400875)) (node (lf 51132727140427) (lf 927847081589702720) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742763) (lf 778296) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570207763) (lf 3440993) (lf 1098968476816965668) (lf 5570207763)) (node (lf 63225878470707) (lf 954873077803057168) (lf 114362497499206) (lf 63225878470707)) (node (lf 15101206729) (lf 9298140914424935563348) (lf 15101206729) (lf 15101206729)) (node (lf 16443662549) (lf 1004423677276291154) (lf 16443662549) (lf 16443662549))) (node (node (lf 1532059) (lf 119857706909712) (lf 936842186350526506) (lf 1532059)) (node (lf 32439015923739) (lf 9150512885654113337368) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 12818939916) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 7305757404690416893960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1335331) (lf 107214866579514) (lf 1062952873400696880) (lf 1335331)) (node (lf 117111478853765) (lf 8043645202929371578414) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 882798991828877354) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 909804095509233676) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 7674692288364302270476) (lf 1204357)) (node (lf 56628540137479) (lf 1008911880586788928) (lf 114356189265968) (lf 56628540137479)) (node (lf 8486466157489772093634) (lf 8265006136212335362102) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8929278100447367282850) (lf 105015977410608) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756688309476966532) (lf 3424585) (lf 7453367392674450538516) (lf 756688309476966532)) (node (lf 7315218469) (lf 1116976278524854288) (lf 8707755018878469062716) (lf 7315218469)) (node (lf 100344827939109294114897932) (lf 927851479636213832) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 891820484734795844) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876947) (lf 3277173) (lf 9002947946860493013028) (lf 10268876947)) (node (lf 16443138197) (lf 1008926169741606928) (lf 13959495760) (lf 16443138197)) (node (lf 8929188018558074372242) (lf 1004396184519131144) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 1099000919389798492) (lf 16577880279) (lf 16577880279))) (node (node (lf 14832279693) (lf 783718705078321192) (lf 7674692304856976687146) (lf 14832279693)) (node (lf 12953559227) (lf 7896044225443127574568) (lf 12953559227) (lf 12953559227)) (node (lf 53332555817037) (lf 909808494965243924) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056879) (lf 6272559594774731063308) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 8117477196528920117260) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 113260637044812) (lf 129754318340146) (lf 8486322024707295297670)) (node (lf 12101532530700077023240) (lf 9298140897932261146678) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16443547813) (lf 134155384815664) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624369291) (lf 3211601) (lf 1098959680724336660) (lf 13624369291)) (node (lf 11068532865973654683660) (lf 864786790262095888) (lf 990895279094595644) (lf 11068532865973654683660)) (node (lf 113813078204559) (lf 9150593976835685220424) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181819088) (lf 909835989198389318) (lf 17181819088) (lf 17181819088))) (node (node (lf 10268893331) (lf 3539325) (lf 846767993437683750) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 7084369463003828371480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 14966390792) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754200477940) (lf 738665108900970504) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1319067) (lf 900827139535339566) (lf 129753781469226) (lf 1319067)) (node (lf 1564855) (lf 963862685006004264) (lf 1564855) (lf 1564855)) (node (lf 139103322218709) (lf 909817291058266148) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056383) (lf 7453223273088327909388) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 747678905225494548) (lf 13221666949)) (node (lf 57727112224777) (lf 981897981551394894) (lf 1062957271447273528) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 9150539925943575281722) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1108016365720617126) (lf 1062972119552196658) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 26939175837705) (lf 3359067) (lf 90163711967268) (lf 26939175837705)) (node (lf 4362477615) (lf 1135009369000722448) (lf 936856481612562500) (lf 4362477615)) (node (lf 44535388905489) (lf 1117012562409111628) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 990902975072010314) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 100066497314832) (lf 107763280150566) (lf 88520954912905)) (node (lf 31339772715033) (lf 9150449835259330035736) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761367) (lf 846753702135431180) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 8707628889501600137224) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214797329) (lf 107214598144054) (lf 115454224302128) (lf 2214797329)) (node (lf 1630403) (lf 9298275998224501112872) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600452128) (lf 12819152934) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105597) (lf 7305676342096147333132) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1122313) (lf 3408193) (lf 936830091722620948) (lf 1122313)) (node (lf 7181131819) (lf 1008926174237950042) (lf 16375513144) (lf 7181131819)) (node (lf 59928551710789) (lf 1116998268757835840) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 12818645048) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3539297) (lf 846766896878944292) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 1135017065582231568) (lf 13288407110) (lf 11289920813158002606098)) (node (lf 63227757764691) (lf 9150593984532266614870) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114405) (lf 1099000918718709842) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627467) (lf 136352529055760) (lf 1098971775351783466) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 9298140881439586730008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 1004423672578670604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 8707709954294892953608) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 417827) (lf 981891933633462330) (lf 936856480001851440) (lf 417827)) (node (lf 8412670170696942895236) (lf 900815588086579246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1004413778987139114) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 76972793659404) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 846753702739410956) (lf 1204359)) (node (lf 100617059377319) (lf 1135012670153392192) (lf 14764703792) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 7822320307239519846454) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 122608700391472) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812294652502148) (lf 3260747) (lf 111060607123476) (lf 900812294652502148)) (node (lf 4094042149) (lf 864783491727163408) (lf 8117477222917199183932) (lf 4094042149)) (node (lf 44535523139599) (lf 1008916274136842312) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958063) (lf 1004418178778546244) (lf 1958063) (lf 1958063))) (node (node (lf 10268876933) (lf 3375481) (lf 129753378816036) (lf 10268876933)) (node (lf 16443023509) (lf 7084306412609045069848) (lf 129756465823826) (lf 16443023509)) (node (lf 51132995625029) (lf 860285394489851912) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 5460866824533992112136) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889287708812) (lf 107213658619944) (lf 7674728333653995716650) (lf 990879889287708812)) (node (lf 16980091067) (lf 7822284270745919422504) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605901) (lf 14966489108) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007711) (lf 7231790286609372577804) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630618117) (lf 3440941) (lf 8707800028486463782924) (lf 4630618117)) (node (lf 22542605918217) (lf 117660831105100) (lf 909830483788398648) (lf 22542605918217)) (node (lf 114912455598217) (lf 7600923351756606799930) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 1004410480989077554) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167521805) (lf 3162451) (lf 91270471270436) (lf 5167521805)) (node (lf 91276186993368266130636814) (lf 954858784151683088) (lf 7453376426261984362564) (lf 91276186993368266130636814)) (node (lf 8191291231262545068174) (lf 981897974504865868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 13289119814) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 3441023) (lf 1098969576328527910) (lf 12282159251)) (node (lf 100617327796375) (lf 7822239225953552613400) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 1099000913752653832) (lf 117112149942421) (lf 117112149942421)) (node (lf 17181909236) (lf 7674584199774221926408) (lf 17181909236) (lf 17181909236))) (node (node (lf 1826977) (lf 927848737299611694) (lf 9003074050948594499626) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 1134999473396219944) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520916) (lf 11006369828) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958111) (lf 8707601870102859120652) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 91269397528596) (lf 4764803079)) (node (lf 57728185999369) (lf 1135020366734786638) (lf 1062958370958917688) (lf 57728185999369)) (node (lf 129206509461643) (lf 9298276008120105762874) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282196222757368004680) (lf 107764957872184) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 82208726765350394861289480) (lf 3490139) (lf 90166933192740) (lf 82208726765350394861289480)) (node (lf 35737416622097) (lf 954868679756480528) (lf 13154189380) (lf 35737416622097)) (node (lf 101553310987325458780586000) (lf 1135043453861691468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 112434676557187077582389332) (lf 1062972121162809418) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84122707067016) (lf 105564055535632) (lf 11140923430) (lf 84122707067016)) (node (lf 66524816023593) (lf 8265042148516679974936) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116164807) (lf 1004410478438940684) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 74773770403848) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509830161) (lf 981891933365026870) (lf 129749620293680) (lf 6509830161)) (node (lf 46734412161093) (lf 7084387489496965791790) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474257) (lf 105014769352746) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249018081) (lf 765688909446594572) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 1062930883168043028) (lf 40134926082057)) (node (lf 129205167022219) (lf 1135026965952036954) (lf 7305793462074738245692) (lf 129205167022219)) (node (lf 59928551710733) (lf 9298086860234290741312) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 891817742196850748) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013756563) (lf 3309923) (lf 882795693897973796) (lf 12013756563)) (node (lf 16308953267) (lf 136347495530512) (lf 115462277578826) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 9298276025712291807322) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549845) (lf 1564776) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684845205) (lf 878297595049787416) (lf 846770192461004842) (lf 12684845205)) (node (lf 138001260109995) (lf 7895990182247599030312) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439131) (lf 1098983321835044876) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653533) (lf 882780300735184904) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1466531) (lf 1135014320964337722) (lf 107759119401008) (lf 1466531)) (node (lf 47834057990151) (lf 1008901980485681198) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 12819185706) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 97865930522636) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3375377) (lf 936825693676175372) (lf 90117)) (node (lf 11342749829) (lf 927848738507571264) (lf 108858631045168) (lf 11342749829)) (node (lf 127007486189767) (lf 9298140893534214635566) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 105014769811498) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325703) (lf 3260741) (lf 9932570644) (lf 92919001325703)) (node (lf 8633913991695749628042) (lf 756688302966505488) (lf 882808888037507132) (lf 8633913991695749628042)) (node (lf 51132727140365) (lf 9150548936441364922432) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 14966816828) (lf 8389501005) (lf 8389501005))) (node (node (lf 46730922074131) (lf 3342697) (lf 7748542328248197529636) (lf 46730922074131)) (node (lf 133603213598867) (lf 1135020364117164048) (lf 120959835799626) (lf 133603213598867)) (node (lf 118211795902611) (lf 12818645087) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 15839518828) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747853) (lf 89620398833688) (lf 11408965674) (lf 10805747853)) (node (lf 9224227823600260169882) (lf 7822239234749645635624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 105013292957716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 114358336749576) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597579) (lf 3178789) (lf 8117450174931155845132) (lf 1597579)) (node (lf 127004935774343) (lf 954873085252239432) (lf 1098999263142838320) (lf 127004935774343)) (node (lf 57729796874311) (lf 1008906378532192310) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1564720) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3490125) (lf 115458653700116) (lf 9597722763)) (node (lf 7315267597) (lf 963862685005709328) (lf 936852083566051388) (lf 7315267597)) (node (lf 100949364644900102929432590) (lf 8265069196502723313736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 1004423676336767044) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295441557) (lf 3539321) (lf 6567806593440074252326) (lf 14295441557)) (node (lf 134153036398740) (lf 8264898033328603856920) (lf 129757136912476) (lf 134153036398740)) (node (lf 64327135158293) (lf 882810539452432392) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 6936606350433440595976) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 270363) (lf 1116999921246863400) (lf 111062083518506) (lf 270363)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 105181121531399715726983244) (lf 860280998322323492) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105591) (lf 9002677717688710758412) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 8707854071681992327180) (lf 10000343173)) (node (lf 57728185999399) (lf 136352529055820) (lf 1062952873400696888) (lf 57728185999399)) (node (lf 114362699792520) (lf 9150485882748046737466) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449927719) (lf 12819251250) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301985295) (lf 3342675) (lf 6936741473815424745508) (lf 5301985295)) (node (lf 131403384971431) (lf 1135002771930857488) (lf 7674755369545411149892) (lf 131403384971431)) (node (lf 44535523156041) (lf 981901273039798348) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 1004423676470984774) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 107215269134371) (lf 91266444886054) (lf 7896026202252887867526)) (node (lf 1107989974220161190) (lf 9297996766251510611992) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704470204565) (lf 860280996711710732) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 6936723444023752441864) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237135) (lf 1116999921649516590) (lf 11945787440) (lf 1237135)) (node (lf 140750441922720) (lf 8265105207707556298792) (lf 140750441922720) (lf 140750441922720)) (node (lf 778319) (lf 1004423674189283364) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 91268860657676) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 93468420816916) (lf 13355786375)) (node (lf 92919873962120) (lf 1008922877850550356) (lf 990906273405468728) (lf 92919873962120)) (node (lf 1053962173196812426) (lf 8265042170506912530496) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196222757233557544) (lf 122609640030264) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 82209907429036952849055752) (lf 3318163) (lf 11006312484) (lf 82209907429036952849055752)) (node (lf 11215908654132681310224) (lf 1135012667535654928) (lf 1062957271447568452) (lf 11215908654132681310224)) (node (lf 123709085573321) (lf 8265105231896812109908) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712114419) (lf 14093639762) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107389979) (lf 113260637044752) (lf 93462246850602) (lf 6107389979)) (node (lf 33539064487979) (lf 1008889885857775640) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553951382) (lf 1004417075508805644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419804) (lf 74773770469384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12953329817) (lf 878307492936286266) (lf 945859281344233520) (lf 12953329817)) (node (lf 97926681115941660810297348) (lf 7600923345159537033262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564843680) (lf 860290894329774122) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162371) (lf 846753699786522636) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 1098955282677432332) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 963877535526600768) (lf 1062960569982206000) (lf 30239724216359)) (node (lf 127007083520135) (lf 864791189114060854) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990851) (lf 105015306240048) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3227975) (lf 7231970434992514236436) (lf 110511187370117)) (node (lf 7315267627) (lf 900803493189845008) (lf 7674737350748855124028) (lf 7315267627)) (node (lf 59928551661581) (lf 9150593972437638709312) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371817700) (lf 1098983325056270396) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1243039678052057092) (lf 3482023) (lf 114360215797796) (lf 1243039678052057092)) (node (lf 16443220147) (lf 1135023662652096528) (lf 9003002010946742485066) (lf 16443220147)) (node (lf 120410953375891) (lf 860277697908342792) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 16376389748) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832377997) (lf 981891931351760920) (lf 7231970447087142141994) (lf 14832377997)) (node (lf 8389107771) (lf 9297978760649094119464) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 882810540257738772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 129751499767816) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3326245) (lf 8707754992490189996044) (lf 1089541)) (node (lf 8486322024707362447522) (lf 1008916280780783688) (lf 103366038880306) (lf 8486322024707362447522)) (node (lf 44535120437257) (lf 9150539923744552026166) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 12818645040) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3457359) (lf 134150351650836) (lf 11476787339)) (node (lf 7315365901) (lf 1134999473395925008) (lf 12617318460) (lf 7315365901)) (node (lf 131405666967751) (lf 9298113886230101524552) (lf 131405666967751) (lf 131405666967751)) (node (lf 17181819116) (lf 1062972120760156228) (lf 17181819116) (lf 17181819116))) (node (node (lf 3691192343) (lf 3391869) (lf 8707628905994274553894) (lf 3691192343)) (node (lf 31339772698647) (lf 7379481339386699038744) (lf 134156257230956) (lf 31339772698647)) (node (lf 64327135043605) (lf 1004418174752014344) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 81372987424776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 778263) (lf 837765199141748782) (lf 115460130095146) (lf 778263)) (node (lf 516143) (lf 9298059825442386935848) (lf 516143) (lf 516143)) (node (lf 139103053766869) (lf 882810541331480612) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 6936714439023520940044) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074117765) (lf 3326257) (lf 7674584206371291693076) (lf 11074117765)) (node (lf 57727649128485) (lf 954876383787122766) (lf 945863679390810168) (lf 57727649128485)) (node (lf 99740291233317385855918146) (lf 1135009369000869946) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781959) (lf 1004423675128807474) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706439) (lf 3424599) (lf 765702103586127908) (lf 13892706439)) (node (lf 1071961176664227982) (lf 1116992771199516688) (lf 8707773037675025088580) (lf 1071961176664227982)) (node (lf 44535523123217) (lf 981902372551442508) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 13557555274) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428900450345598984) (lf 107213658325008) (lf 846767996390572070) (lf 10330428900450345598984)) (node (lf 35737953558569) (lf 7822284261949826400280) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098995421161226388) (lf 105012756152332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315739) (lf 7453250292487068925960) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826959) (lf 864791194952532022) (lf 107756703383600) (lf 1826959)) (node (lf 614467) (lf 9298140890235679752232) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 91263693422630) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 765688906225369100) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 81367618945044) (lf 13355901063)) (node (lf 3959808043) (lf 1008923975214694486) (lf 14764703800) (lf 3959808043)) (node (lf 59928820162635) (lf 954868679756578880) (lf 59928820162635) (lf 59928820162635)) (node (lf 7181262891) (lf 1826872) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570453523) (lf 3473761) (lf 7231970443788607258660) (lf 5570453523)) (node (lf 63225610002451) (lf 981894675969933328) (lf 936857581124190278) (lf 63225610002451)) (node (lf 123159329751240) (lf 9150593983432754987092) (lf 123159329751240) (lf 123159329751240)) (node (lf 139104933028069) (lf 115461539561554) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1794203) (lf 119859854393360) (lf 11408900138) (lf 1794203)) (node (lf 94902964506261946789871642) (lf 9150539907251877609496) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398278219) (lf 9396019212) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 7674692286165279014920) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 927843788759089210) (lf 1098981670956531760) (lf 303139)) (node (lf 1026937276696404162) (lf 8265006131814288850990) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 942183) (lf 1004410480452206634) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 936825693676109836) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 7748479264659274694668) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 1008913531800387648) (lf 14093533232) (lf 88859811120685952419553314)) (node (lf 7896134315035445444742) (lf 9150449851752004452406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 122608163455024) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3162443) (lf 107762072190996) (lf 900803497552822404)) (node (lf 4093992973) (lf 783718697226534928) (lf 9002902924058358759484) (lf 4093992973)) (node (lf 1695823) (lf 954873077803089992) (lf 1695823) (lf 1695823)) (node (lf 1958123) (lf 909834883244310596) (lf 1958123) (lf 1958123))) (node (node (lf 117108257235091) (lf 3309941) (lf 115459727441956) (lf 117108257235091)) (node (lf 12684927125) (lf 1135026961187029008) (lf 134154378182736) (lf 12684927125)) (node (lf 8929206032956583854226) (lf 105012487651336) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 129755190755432) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832607381) (lf 878301994170105896) (lf 103365502009386) (lf 14832607381)) (node (lf 139101174472891) (lf 7379562412976084877352) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057755) (lf 945837291984273428) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 666609713886167052) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 8707773006888699510796) (lf 4630585349)) (node (lf 1384489) (lf 113262784528460) (lf 134152364916786) (lf 1384489)) (node (lf 114912455614661) (lf 9150593966940080570422) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 105015306289202) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3244369) (lf 747687701855387684) (lf 13624500363)) (node (lf 11068532865974057336844) (lf 900815587817930768) (lf 8707854098070271393852) (lf 11068532865974057336844)) (node (lf 131405532717199) (lf 9298276015816687157320) (lf 131405532717199) (lf 131405532717199)) (node (lf 17181802704) (lf 909835982755938374) (lf 17181802704) (lf 17181802704))) (node (node (lf 10268893319) (lf 3359103) (lf 882796790993518630) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 7379517368183718068248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 105012488110088) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754200477940) (lf 738665109437841416) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1319063) (lf 95668450983982) (lf 134151828045866) (lf 1319063)) (node (lf 1564847) (lf 981877083783921704) (lf 1564847) (lf 1564847)) (node (lf 15101305045) (lf 1004413778584485924) (lf 15101305045) (lf 15101305045)) (node (lf 2023663) (lf 7674584201973245181964) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 747678905762365460) (lf 13221798021)) (node (lf 31339370061833) (lf 1008919577168183374) (lf 1098986069003108408) (lf 31339370061833)) (node (lf 99740291233317385788735498) (lf 8265105217603160948794) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755017) (lf 1099000916571226162) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 44531361882121) (lf 3391835) (lf 846766893926055972) (lf 44531361882121)) (node (lf 3288719377) (lf 900825483422728208) (lf 115461874925636) (lf 3288719377)) (node (lf 53331750395921) (lf 1135026961187029068) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329415253) (lf 1004423676739420234) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 720660063086346376) (lf 107214597963792) (lf 9002893904764476096550) (lf 720660063086346376)) (node (lf 66524279136297) (lf 9298023787849274884120) (lf 66524279136297) (lf 66524279136297)) (node (lf 12617996332616565440534) (lf 1004406080392364044) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846119099) (lf 74770549178376) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346521) (lf 927848737836482614) (lf 458800) (lf 4362346521)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695200) (lf 11140849702) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 7453250294686092181516) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 9932505108) (lf 22541666230281)) (node (lf 102816082649227) (lf 1008926176385433690) (lf 129749620686904) (lf 102816082649227)) (node (lf 42336231399437) (lf 1135012667535753280) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 129755190755384) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3162467) (lf 8707709969688055742500) (lf 14161191059)) (node (lf 11289920815357025861650) (lf 113254932774928) (lf 134153707094086) (lf 11289920815357025861650)) (node (lf 47834460741651) (lf 9298167937122211463254) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114389) (lf 14765514844) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698111115) (lf 138549404860432) (lf 801734195918815274) (lf 14698111115)) (node (lf 103916399648939) (lf 9150593950447406153752) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825607806998102042) (lf 105012756545548) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067180221) (lf 7305793433487435923464) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1351843) (lf 1008908582051905594) (lf 945863679390810160) (lf 1351843)) (node (lf 1026937276495052932) (lf 8265042160611307880494) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 936842187357421610) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 1062926485121531916) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 8707709956493916209164) (lf 1335431)) (node (lf 96218610196615) (lf 1135014321366990912) (lf 852016) (lf 96218610196615)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 108864469516336) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3342667) (lf 8117477200926966628372) (lf 1138699)) (node (lf 3288637453) (lf 900812289282998288) (lf 909830485801779260) (lf 3288637453)) (node (lf 61028197556295) (lf 1117002666804346952) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 13154902084) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253525) (lf 3408249) (lf 134151425392676) (lf 1253525)) (node (lf 103366039732372) (lf 7379454317788934766616) (lf 134154512400466) (lf 103366039732372)) (node (lf 64327672045651) (lf 1004400582565707784) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 6051162634893771505672) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 990895282853200020) (lf 927848736896958504) (lf 107763548586026) (lf 990895282853200020)) (node (lf 1581245) (lf 7896071247040891846696) (lf 1581245) (lf 1581245)) (node (lf 53332555767885) (lf 990896931314827284) (lf 53332555767885) (lf 53332555767885)) (node (lf 974959) (lf 7453151215494289850380) (lf 974959) (lf 974959)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 120955675049996) (lf 2483200005)) (node (lf 57727112241189) (lf 119857706909772) (lf 936852081955274808) (lf 57727112241189)) (node (lf 114362699792580) (lf 8043645209526441345082) (lf 114362699792580) (lf 114362699792580)) (node (lf 7986815079) (lf 891817741525762098) (lf 7986815079) (lf 7986815079))) (node (node (lf 9463480452) (lf 3195219) (lf 747687705076613156) (lf 9463480452)) (node (lf 91277957943850287122169870) (lf 963865983540641808) (lf 7674737355146901635140) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 1008919572671742028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 13288333382) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3473791) (lf 801731996895559718) (lf 14429642899)) (node (lf 135801968418983) (lf 8264961083723387158552) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319253) (lf 860268902083624972) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056315) (lf 90169080578056) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 954870335063883822) (lf 97860293378096) (lf 1269911)) (node (lf 96718788228421268288176160) (lf 8265069178910537269288) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1826911) (lf 12819136548) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 9002749775282748817420) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 9002758786880050085908) (lf 4765048839)) (node (lf 92919941079177) (lf 1135020368882270286) (lf 936859778536783928) (lf 92919941079177)) (node (lf 129207314768011) (lf 900825483691229248) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196222757368004648) (lf 122608700391480) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 82209907356971112272592904) (lf 3539291) (lf 1062939679261065252) (lf 82209907356971112272592904)) (node (lf 4362477609) (lf 963875879145439248) (lf 129755526299716) (lf 4362477609)) (node (lf 12396576851988690042896) (lf 9150539936938691559502) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13724918087124272316500) (lf 1099000918181838922) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 87971199107208) (lf 107215269134352) (lf 129753513033766) (lf 87971199107208)) (node (lf 66524816023577) (lf 9150485864056349065240) (lf 66524816023577) (lf 66524816023577)) (node (lf 118211661586583) (lf 891817738975625228) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 1062924286098276360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6510092321) (lf 1008913531129298998) (lf 134148203675696) (lf 6510092321)) (node (lf 55531042086981) (lf 7822257252446690033710) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 122606955397162) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249018049) (lf 8707628891700623392780) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 1098959680723877908) (lf 79791760605864921497911300)) (node (lf 837765199679471754) (lf 1117015865977405536) (lf 7453367414664683094076) (lf 837765199679471754)) (node (lf 51132727140421) (lf 8265096213702441074752) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250155) (lf 1004413780195098684) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161240211) (lf 3178857) (lf 8707745998485074772004) (lf 14161240211)) (node (lf 12550824083) (lf 138546787221520) (lf 8117513259410799607882) (lf 12550824083)) (node (lf 102158438020455122562727954) (lf 9298276029010826690656) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443547861) (lf 852063) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832328853) (lf 837759151089598488) (lf 882798990016839722) (lf 14832328853)) (node (lf 7010609527555859234970) (lf 9150368779262130241576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139083) (lf 1099000914021089292) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653501) (lf 7453376393276635529224) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 900827140743299136) (lf 1062957271447273520) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 8265069182209072152622) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 11409285162) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 846753699786588172) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3408145) (lf 9395699724) (lf 155653)) (node (lf 15369314469) (lf 954868685058244672) (lf 945866977925742640) (lf 15369314469)) (node (lf 113812943986823) (lf 837769591349788726) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 1062954526829281322) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3293509) (lf 81370840236052) (lf 110511187370119)) (node (lf 3288686629) (lf 783709901133381648) (lf 8707746011679214305340) (lf 3288686629)) (node (lf 59928820162573) (lf 8265123235300205346880) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590604) (lf 1004423675799896124) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1243006692703223812) (lf 3178861) (lf 111061680865316) (lf 1243006692703223812)) (node (lf 8929061901273685835922) (lf 981901273039798288) (lf 129755928952906) (lf 8929061901273685835922)) (node (lf 133605361361107) (lf 129755190755423) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 16375513151) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894357) (lf 107212584878104) (lf 990885382684344362) (lf 12684894357)) (node (lf 1548349) (lf 7896026211044618059816) (lf 1548349) (lf 1548349)) (node (lf 8191345281055680184474) (lf 860285395295158292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 936823496263729160) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3195173) (lf 8707745985290935238668) (lf 1335443)) (node (lf 127005875364007) (lf 963880284506996808) (lf 134148204068912) (lf 127005875364007)) (node (lf 44535120453641) (lf 1116992771199696950) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 778288) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3359055) (lf 120956211920916) (lf 10403029131)) (node (lf 4093943821) (lf 981877083783626768) (lf 115461338054716) (lf 4093943821)) (node (lf 114912858300615) (lf 9150512912042392404040) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040960209) (lf 107764958167108) (lf 16040960209) (lf 16040960209))) (node (node (lf 1220741) (lf 3187075) (lf 765703199876530214) (lf 1220741)) (node (lf 1499191) (lf 9150341748868272947224) (lf 134155183489116) (lf 1499191)) (node (lf 64327672045637) (lf 1004410478170505224) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 76974940848136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270359) (lf 1135014319756378152) (lf 114360618450986) (lf 270359)) (node (lf 532543) (lf 900812289551695912) (lf 532543) (lf 532543)) (node (lf 123709890978005) (lf 122606552743972) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 6272631652368769122316) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 1062926485121990668) (lf 11074084997)) (node (lf 57727112241161) (lf 138549404860492) (lf 891820483057057848) (lf 57727112241161)) (node (lf 114362699776136) (lf 9298059835337991585850) (lf 114362699776136) (lf 114362699776136)) (node (lf 6912794663) (lf 11946156082) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3424597) (lf 7305676355290286866468) (lf 11745222795)) (node (lf 855780147877691534) (lf 864791188308672528) (lf 7748542345840383574084) (lf 855780147877691534)) (node (lf 53331750412365) (lf 1008922871206674508) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880275) (lf 108864469794886) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 138549404860483) (lf 1098969576328593446) (lf 1253401)) (node (lf 1107989974220161174) (lf 7379562404179991855128) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098999269653364932) (lf 765688908842614796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599019) (lf 747672311913824264) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564823) (lf 1135002774548742190) (lf 97863514603568) (lf 1564823)) (node (lf 1597507) (lf 9150548923247225389096) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 105014367158308) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 8707610877302113878028) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 8117333085738890510356) (lf 11208351879)) (node (lf 11342758024) (lf 1117009268907638868) (lf 114356189265976) (lf 11342758024)) (node (lf 8634058124478159274122) (lf 9150485886046581620800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 516152) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3375457) (lf 90166933258276) (lf 1204243)) (node (lf 1466419) (lf 109956263641104) (lf 1098986069003403332) (lf 1466419)) (node (lf 14027448521) (lf 8265123246295321624660) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 14966997074) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269907) (lf 113262784528400) (lf 846770192460939306) (lf 1269907)) (node (lf 33539064487963) (lf 1116976278525280280) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568553853078) (lf 945832893937762316) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419772) (lf 1062924286098341896) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15100813465) (lf 900827140340645946) (lf 12616958000) (lf 15100813465)) (node (lf 97926681115943859833552900) (lf 7822284274044454305838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1004406082405629994) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 882782497342357516) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 7231970430594467725324) (lf 1106053)) (node (lf 30239321546759) (lf 981890282822516800) (lf 1098989367538040880) (lf 30239321546759)) (node (lf 127008023109831) (lf 7600923349557583544374) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 12818251824) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111941) (lf 3260743) (lf 103364025614356) (lf 110512261111941)) (node (lf 4093992997) (lf 83567984181264) (lf 108864268189756) (lf 4093992997)) (node (lf 100344827939109294114947140) (lf 9298167925027583557696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1099000917242314812) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678253408260) (lf 3178869) (lf 936838889426518052) (lf 1243039678253408260)) (node (lf 12013838485) (lf 981902372551442448) (lf 9003074068540780544074) (lf 12013838485)) (node (lf 8929206034056162730178) (lf 1004392885984198664) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 1062970465587028060) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832607393) (lf 1008913529116033048) (lf 7305757423382114566186) (lf 14832607393)) (node (lf 8389140541) (lf 7084387486198430908456) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 891817739512496148) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 134149546344456) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 872488965) (lf 3162407) (lf 7748542315054057996300) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1117002671837872200) (lf 107764085456946) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 8265105215404137693238) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 129755190755376) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3490127) (lf 990873288862040084) (lf 13624270987)) (node (lf 11068316686594471133196) (lf 819750793317302288) (lf 129754989428796) (lf 11068316686594471133196)) (node (lf 114912858267791) (lf 8265105225299742343240) (lf 114912858267791) (lf 114912858267791)) (node (lf 15973843152) (lf 1098986074036666436) (lf 15973843152) (lf 15973843152))) (node (node (lf 5838675991) (lf 3416479) (lf 801731996492890150) (lf 5838675991)) (node (lf 30239992635415) (lf 9150368770466037219352) (lf 1099008059235991656) (lf 30239992635415)) (node (lf 12544200348022960848916) (lf 12818907144) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872528070710259417144) (lf 6125057697579801018376) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 778255) (lf 864786796906020910) (lf 120957688315946) (lf 778255)) (node (lf 1581247) (lf 927833887450169384) (lf 1581247) (lf 1581247)) (node (lf 14832853205) (lf 1004410480049553444) (lf 14832853205) (lf 14832853205)) (node (lf 2056431) (lf 7231862344203410636812) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3162419) (lf 90169885884436) (lf 13221601413)) (node (lf 31338833158153) (lf 963883583041880142) (lf 13153894456) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 9298086856935755857978) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 105015306682418) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892968591) (lf 3490135) (lf 8707628904894762926116) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 864793387331960848) (lf 9002920942854914785348) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 1008923970718318668) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 13556768842) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428900450345582600) (lf 95668450738192) (lf 8707709970787567370278) (lf 10330428900450345582600)) (node (lf 35737953558553) (lf 8043645190834743672856) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 122604942196748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315707) (lf 93467615510536) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140627507527822) (lf 878307492667850806) (lf 111055640920112) (lf 8191210140627507527822)) (node (lf 680003) (lf 9150593959243499175976) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 91265840906278) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 6936741460621285212172) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 882786895388868628) (lf 13356032135)) (node (lf 7181033515) (lf 1008923977362178134) (lf 852024) (lf 7181033515)) (node (lf 44535388921869) (lf 981890277923455040) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 120959097602104) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3490145) (lf 7674692301558441803812) (lf 10134659219)) (node (lf 63225878437907) (lf 1008916274136809488) (lf 115462009143366) (lf 63225878437907)) (node (lf 1728595) (lf 9298276022413756923988) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 1062964968028889170) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627475) (lf 123156241842192) (lf 93465468076074) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 8265105198911463276568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626072694859) (lf 14966423564) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 103363220307976) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 319523) (lf 927848738104918074) (lf 891820483057057840) (lf 319523)) (node (lf 954873085387358340) (lf 9150449847353957941294) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 942187) (lf 891817740988891178) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 9395634188) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 103363488743436) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1116998271643877440) (lf 990907372917112880) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 9298023804341949300790) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 107764957872176) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812293645844612) (lf 3195211) (lf 882786897804951572) (lf 900812293645844612)) (node (lf 7315365931) (lf 819747494782369808) (lf 7748542341442337062972) (lf 7315365931)) (node (lf 44535523139655) (lf 963880277192048712) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958119) (lf 1004413780731969604) (lf 1958119) (lf 1958119))) (node (node (lf 1220755) (lf 3342709) (lf 120957285662756) (lf 1220755)) (node (lf 16443220133) (lf 1117015860944044048) (lf 120960372670546) (lf 16443220133)) (node (lf 8929206034056095482002) (lf 74773166424072) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 134153237332072) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832607373) (lf 864783498371137576) (lf 846770195413827626) (lf 14832607373)) (node (lf 1548475) (lf 864783492532666408) (lf 1548475) (lf 1548475)) (node (lf 51133398294605) (lf 12819005460) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007735) (lf 666609714423037964) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 9002920912068589207564) (lf 1409392645)) (node (lf 26940786663461) (lf 116561319460940) (lf 882808885621522488) (lf 26940786663461)) (node (lf 110514274869385) (lf 7379562422871689527354) (lf 110514274869385) (lf 110514274869385)) (node (lf 1099008066820014244) (lf 1004406082942500914) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7453250302387237781643) (lf 3260753) (lf 6936723459416915230756) (lf 7453250302387237781643)) (node (lf 1433647) (lf 95662612267024) (lf 1062952873401057340) (lf 1433647)) (node (lf 131405532684431) (lf 954876376337989708) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 945864786217418822) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 3383707) (lf 11140464678) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 819738700165857304) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785941) (lf 1062954524547579912) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712122612) (lf 6936714436824497684488) (lf 16712122612) (lf 16712122612))) (node (node (lf 1319055) (lf 107214061273134) (lf 9003001993354556440618) (lf 1319055)) (node (lf 1581121) (lf 1008898681950797864) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 945846088077295652) (lf 16980386013) (lf 16980386013)) (node (lf 2023647) (lf 90169349013516) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3326259) (lf 7231871355800711905300) (lf 1105927)) (node (lf 57728186064937) (lf 1008919579315667022) (lf 936857579513495608) (lf 57728186064937)) (node (lf 129207314800843) (lf 8265123232001670463546) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500754985) (lf 105015977410616) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 44533509398541) (lf 3440987) (lf 936838887815643172) (lf 44533509398541)) (node (lf 35737416622121) (lf 105558217064464) (lf 945863680867319876) (lf 35737416622121)) (node (lf 53331750363153) (lf 1117015860944044108) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867093) (lf 1062960575552520266) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720660063086346376) (lf 102265520603152) (lf 114360350015526) (lf 720660063086346376)) (node (lf 66524279136281) (lf 900803493458673688) (lf 66524279136281) (lf 66524279136281)) (node (lf 12618104422856248672278) (lf 882810539720867852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 936823494652854280) (lf 2072701) (lf 2072701))) (node (node (lf 6509830169) (lf 954870335600754742) (lf 120952453529648) (lf 6509830169)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095471648) (lf 14966636582) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050817) (lf 7674611223571009454092) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 990873288056373268) (lf 40133852274697)) (node (lf 129205167055019) (lf 1117012567442522202) (lf 134148204068920) (lf 129205167055019)) (node (lf 59929625469003) (lf 8265069192104676802624) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943819) (lf 882810542942093372) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3195235) (lf 7674728330355460833316) (lf 12013723795)) (node (lf 12550856883) (lf 116553870311440) (lf 114362765934666) (lf 12550856883)) (node (lf 50033618214931) (lf 9150593986731289870426) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664461525) (lf 14764728412) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698373275) (lf 138551552344080) (lf 97867943788586) (lf 14698373275)) (node (lf 103916399583387) (lf 9298275989428408090648) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 1062954524816015372) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 7674728314962298044424) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 1008913531397734458) (lf 13153894448) (lf 1368227)) (node (lf 1630279) (lf 9150485876150976970798) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 945860936517435434) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1098955282677366796) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 9002857861673805905932) (lf 1597575)) (node (lf 127005338443943) (lf 109962102145096) (lf 15838576688) (lf 127005338443943)) (node (lf 44535120453701) (lf 9150485880549023481910) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 122609103093808) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3375437) (lf 8707773011286746021908) (lf 2885787659)) (node (lf 7315267621) (lf 92364077334544) (lf 8707773033276978577468) (lf 7315267621)) (node (lf 43435743043599) (lf 1135017065582264392) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 13154115652) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295441557) (lf 3424633) (lf 1062939679261524004) (lf 14295441557)) (node (lf 134153036513444) (lf 756688305382555672) (lf 9003002015344788996178) (lf 134153036513444)) (node (lf 51132995624981) (lf 105012487716872) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 6272523563778688778248) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853200012) (lf 954870334661230632) (lf 7674737340853250474026) (lf 990895282853200012)) (node (lf 16980123837) (lf 8043645199630836695080) (lf 16980123837) (lf 16980123837)) (node (lf 68725987057749) (lf 105013293416468) (lf 68725987057749) (lf 68725987057749)) (node (lf 974943) (lf 81373255860236) (lf 974943) (lf 974943)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 9396092940) (lf 4630683653)) (node (lf 31339370061863) (lf 119859854393420) (lf 945859281344233528) (lf 31339370061863)) (node (lf 936859236700815496) (lf 8265006138411358617658) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047274567) (lf 909832140035276850) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3227987) (lf 9002758795676143108132) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 981880382318559248) (lf 108864805060676) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 1117005965339246668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 14966898758) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3506559) (lf 846767993437749286) (lf 12282159239)) (node (lf 135801968418967) (lf 9150404799263056248856) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 860277698176778252) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 738665112659066888) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269903) (lf 981891932828155950) (lf 846774590507466800) (lf 1269903)) (node (lf 96718788228421268019740704) (lf 8265096200508301541416) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 794719) (lf 11006631972) (lf 794719) (lf 794719)) (node (lf 1827007) (lf 6272640659568023879692) (lf 1827007) (lf 1827007)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 765693303735009300) (lf 9597689991)) (node (lf 92919873962120) (lf 963886881576763476) (lf 13556596792) (lf 92919873962120)) (node (lf 1053962173398212802) (lf 7600959383852160712768) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282128667113555558440) (lf 108864469516344) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 82209907429028706310520840) (lf 3195229) (lf 1098968476816900132) (lf 82209907429028706310520840)) (node (lf 3288670225) (lf 981890277923356688) (lf 134153572876356) (lf 3288670225)) (node (lf 12396644407632502292496) (lf 8265105228598277226574) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13724936101522781798484) (lf 13960208464) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 87971199090824) (lf 109964249595920) (lf 134151559610406) (lf 87971199090824)) (node (lf 66524279021593) (lf 927825091357147160) (lf 66524279021593) (lf 66524279021593)) (node (lf 135804116066455) (lf 891789698409218060) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 97865662087176) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319065) (lf 1135007172595253302) (lf 882808885621522480) (lf 1319065)) (node (lf 97926681115943860034904130) (lf 9150422825756193669166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1013431976714698912) (lf 860285396771553322) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105569) (lf 9002776796880513089548) (lf 2105569) (lf 2105569)))) (node (node (node (lf 79791760605869319544422404) (lf 3178821) (lf 97866467393556) (lf 79791760605869319544422404)) (node (lf 1053944579064422562) (lf 1135030262339436640) (lf 7674728343549600366652) (lf 1053944579064422562)) (node (lf 59928820162629) (lf 9150539929242110165056) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 1004418178241675324) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161436819) (lf 3211625) (lf 7674737337554715590692) (lf 14161436819)) (node (lf 16308986035) (lf 981897974504865808) (lf 945866979402203210) (lf 16308986035)) (node (lf 102158438020456222074355730) (lf 105012756471820) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513108) (lf 1826920) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12684845197) (lf 878304192119652376) (lf 891806189405798442) (lf 12684845197)) (node (lf 9224227824150620029098) (lf 7084369471799921393704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 860277698713649172) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 7674737322161552801800) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2751766533) (lf 105564055633984) (lf 1098986069003108400) (lf 2751766533)) (node (lf 98531217785703672605851654) (lf 9150539919346505515054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 14966669354) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 882782497342423052) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3440913) (lf 76972793724940) (lf 286725)) (node (lf 1026913085091496068) (lf 954870336271843392) (lf 13556596784) (lf 1026913085091496068)) (node (lf 127008023060679) (lf 7822257256844736544822) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1098983323848310826) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111943) (lf 3342661) (lf 1062930883168108564) (lf 110512261111943)) (node (lf 4094042155) (lf 819738698689216528) (lf 9002893916859104002108) (lf 4094042155)) (node (lf 59929625468997) (lf 9150566950839874437184) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980484331) (lf 105015977771068) (lf 16980484331) (lf 16980484331))) (node (node (lf 1243039678253408274) (lf 3244397) (lf 8117477209723059650596) (lf 1243039678253408274)) (node (lf 12685041829) (lf 1008922871206674448) (lf 134153975529546) (lf 12685041829)) (node (lf 120410819158163) (lf 860264503768612872) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 16376127604) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832378005) (lf 927848735823216664) (lf 93465468141610) (lf 14832378005)) (node (lf 4362575931) (lf 8264961092519480180776) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675162) (lf 105013293023252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 115457848393736) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3260709) (lf 9002893890470824935436) (lf 1597587)) (node (lf 127005338427527) (lf 981894683016511560) (lf 1099008059235991600) (lf 127005338427527)) (node (lf 57729259986953) (lf 9150512902146787754038) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1826864) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3408207) (lf 9932963860) (lf 11476770955)) (node (lf 7315365925) (lf 1008898681950502928) (lf 945859282820808764) (lf 7315365925)) (node (lf 131405666967755) (lf 8265096218100487585864) (lf 131405666967755) (lf 131405666967755)) (node (lf 17248919761) (lf 1062957277017636932) (lf 17248919761) (lf 17248919761))) (node (node (lf 1745045) (lf 3219847) (lf 6936741474914936373286) (lf 1745045)) (node (lf 31339772796967) (lf 6715398552731947221016) (lf 15838576744) (lf 31339772796967)) (node (lf 51132995510293) (lf 891817738707189768) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621024313) (lf 8707493781512778776584) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 270351) (lf 819750800632234030) (lf 936842187961401386) (lf 270351)) (node (lf 516155) (lf 7600959370658021179432) (lf 516155) (lf 516155)) (node (lf 139103322218715) (lf 1004400584444756004) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 738667307924226060) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 9003074034455920082956) (lf 13221568645)) (node (lf 31339370061861) (lf 138546787221571) (lf 909834881834975288) (lf 31339370061861)) (node (lf 1663051) (lf 1008908577555447866) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 14966734898) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706443) (lf 3359063) (lf 7674611236765148987428) (lf 13892706443)) (node (lf 1071961176664260774) (lf 900819985864507408) (lf 111063828348996) (lf 1071961176664260774)) (node (lf 44535523155985) (lf 1117009263874179148) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 1098987173548294214) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 107212584452112) (lf 7231970444888118886438) (lf 31337759285257)) (node (lf 1107989974220062870) (lf 864774696439644184) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990909030104334484) (lf 76972189679628) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599003) (lf 765686706665242632) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826967) (lf 1135014320159031342) (lf 1062947375842476080) (lf 1826967)) (node (lf 565315) (lf 8265123222106065813544) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 1098983323445657636) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 765688905688498188) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 765693307493105684) (lf 13355835527)) (node (lf 11342741640) (lf 1135023667417153620) (lf 14093533240) (lf 11342741640)) (node (lf 44535388921925) (lf 9298059838636526469184) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742795) (lf 1564728) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422724115) (lf 3408225) (lf 1062939679261130788) (lf 3422724115)) (node (lf 32439284424723) (lf 927851479636181008) (lf 9003074065242245660740) (lf 32439284424723)) (node (lf 15101206735) (lf 9150566961834990714964) (lf 15101206735) (lf 15101206735)) (node (lf 16980549875) (lf 990907373118521426) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269899) (lf 116561319460880) (lf 882798990016774186) (lf 1269899)) (node (lf 67624059232307) (lf 1134990677303197720) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798001593970114710) (lf 1004418175020449804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 7231970428395444469768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15101075617) (lf 102265520750650) (lf 990895278289027120) (lf 15101075617)) (node (lf 125908377215173) (lf 7896071250339426730030) (lf 125908377215173) (lf 125908377215173)) (node (lf 942181) (lf 882810541734133802) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 891789696731316236) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 7453331359479384997900) (lf 1138821)) (node (lf 56628540153895) (lf 981891934036115520) (lf 13959299120) (lf 56628540153895)) (node (lf 118211393151111) (lf 7822284278442500816950) (lf 118211393151111) (lf 118211393151111)) (node (lf 1597603) (lf 14965735472) (lf 1597603) (lf 1597603))) (node (node (lf 110512261243017) (lf 3342663) (lf 8117414150532183326740) (lf 110512261243017)) (node (lf 2885984269) (lf 1008889885857349648) (lf 891816087292264508) (lf 2885984269)) (node (lf 100344827939109294114947084) (lf 9298276011418640646208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960527) (lf 891820491177246788) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268876947) (lf 3195253) (lf 8707800041680603316260) (lf 10268876947)) (node (lf 16443138213) (lf 1008923970718318608) (lf 120960238452816) (lf 16443138213)) (node (lf 8043744303020015894674) (lf 860280996443275272) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 1062972122370768988) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684796045) (lf 1135014318682636312) (lf 7453331375972059414570) (lf 12684796045)) (node (lf 12953559227) (lf 7822257249148155150376) (lf 12953559227) (lf 12953559227)) (node (lf 53332555817045) (lf 909832138022010900) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 6051198665889813790732) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 111060070252556) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1135017070347386952) (lf 11946229810) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 8265123229802647207990) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 134153237332016) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3178833) (lf 9003001981259928535060) (lf 11476885643)) (node (lf 11068532865974057385996) (lf 837765192095219728) (lf 134153036005436) (lf 11068532865974057385996)) (node (lf 131405532717255) (lf 8265123239698251857992) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753462198480) (lf 1099000917779185732) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5838921751) (lf 3506557) (lf 91263223595046) (lf 5838921751)) (node (lf 65424633258007) (lf 6863008534118911098904) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262509764628) (lf 9127583752) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140754200477940) (lf 6272631650169745866760) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 86441664369572614215221262) (lf 878307492130979886) (lf 11409358890) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 954855485617045544) (lf 1564859) (lf 1564859)) (node (lf 16980353243) (lf 909832139095752740) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 7305649320498383061004) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074183301) (lf 3195187) (lf 8117306064141126238228) (lf 11074183301)) (node (lf 57728185999397) (lf 981897979403911246) (lf 107759119401016) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 8043735281518988918842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 1062954527366152242) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837190347636870) (lf 3539287) (lf 9002776810074652622884) (lf 927837190347636870)) (node (lf 3288719401) (lf 900822184887795728) (lf 114362363281476) (lf 3288719401)) (node (lf 53331750395977) (lf 1008926169741606988) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 14966931530) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 107214061027344) (lf 7748515307749944885286) (lf 84122774184073)) (node (lf 66524816023607) (lf 8265006119719660945432) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653250196) (lf 860290892316508172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846250203) (lf 8117333079141820743688) (lf 16846250203) (lf 16846250203))) (node (node (lf 1318945) (lf 900827140072210486) (lf 114354578456624) (lf 1318945)) (node (lf 1614019) (lf 9298167911833444024360) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695248) (lf 882796792805621798) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050873) (lf 7231889365801174908940) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 909808493555744788) (lf 7305658333200028598407)) (node (lf 3959775243) (lf 1135024766928781398) (lf 15838576696) (lf 3959775243)) (node (lf 51132458688581) (lf 1008911876090331200) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 122610311200824) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3514795) (lf 103365099356196) (lf 10403094675)) (node (lf 11289668611578869858322) (lf 1117002666804314128) (lf 120959567364166) (lf 11289668611578869858322)) (node (lf 50033618231379) (lf 8265123247394833252438) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582645) (lf 1062972121699680338) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111123) (lf 123158389325840) (lf 1062942977795948586) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 8265123213309972791320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 990868890211549196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 846751503716155400) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 352291) (lf 954870335869190202) (lf 909834881834975280) (lf 352291)) (node (lf 1026930679425286276) (lf 9298023799943902789678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942115) (lf 909832139498405930) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 990868890009862156) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 8117414146134136815628) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1116999922857476160) (lf 1098993765584617520) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 900819986133090358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 107758515421232) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812294652502150) (lf 3244363) (lf 7748542319452104507412) (lf 900812294652502150)) (node (lf 7315218445) (lf 837761893560287248) (lf 111063291478076) (lf 7315218445)) (node (lf 61028331806795) (lf 981894675969966152) (lf 61028331806795) (lf 61028331806795)) (node (lf 1958095) (lf 1004417079266902084) (lf 1958095) (lf 1958095))) (node (node (lf 14295408787) (lf 3252619) (lf 11006705700) (lf 14295408787)) (node (lf 16443220117) (lf 6715371531134182948888) (lf 14093713490) (lf 16443220117)) (node (lf 1744981) (lf 122604673695752) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1099008064269221996) (lf 16577781943) (lf 16577781943))) (node (node (lf 846764701211852940) (lf 900827139132686376) (lf 8707709972986590625834) (lf 846764701211852940)) (node (lf 16980091067) (lf 7600923341861002149928) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605909) (lf 9932890132) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 6936642381429482881036) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 114358605185036) (lf 2483134469)) (node (lf 31338833174565) (lf 117658683621452) (lf 891816085010481208) (lf 31338833174565)) (node (lf 114912455614601) (lf 864793388137316410) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 882810542271004722) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3342673) (lf 7231871364596804927524) (lf 1155085)) (node (lf 26941189349415) (lf 927837185984806928) (lf 1098981670956892220) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 963883575726948428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 945864779774967878) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429659287) (lf 3408255) (lf 1062940778772693030) (lf 14429659287)) (node (lf 93696104730988573316399126) (lf 7600878297068635340824) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470319301) (lf 1098983321566609416) (lf 134704470319301) (lf 134704470319301)) (node (lf 17181909238) (lf 7231862342004387381256) (lf 17181909238) (lf 17181909238))) (node (node (lf 1564833) (lf 927837191689322542) (lf 1062942977796407338) (lf 1564833)) (node (lf 35738222010417) (lf 1116985074618302504) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980353237) (lf 1004418176631062564) (lf 16980353237) (lf 16980353237)) (node (lf 2023615) (lf 738667311682322444) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 7748380189865518874644) (lf 2617319431)) (node (lf 57727649128457) (lf 1117005970372755534) (lf 13288128568) (lf 57727649128457)) (node (lf 120410416439435) (lf 9298167921729048674362) (lf 120410416439435) (lf 120410416439435)) (node (lf 57731273269289) (lf 122608163455032) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 44533509398537) (lf 3473755) (lf 11006246948) (lf 44533509398537)) (node (lf 26941189333009) (lf 927847081589604368) (lf 120959433146436) (lf 26941189333009)) (node (lf 12396644407632502292552) (lf 1135030259721961548) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68727329300565) (lf 1062960569982378058) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 87971199107220) (lf 107214866432016) (lf 9002956955159259398182) (lf 87971199107220)) (node (lf 35737953443865) (lf 7600959361861928157208) (lf 35737953443865) (lf 35737953443865)) (node (lf 12618104422856248573974) (lf 882782499154460684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084845) (lf 9127198728) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4362346513) (lf 963877534855512118) (lf 6979780656) (lf 4362346513)) (node (lf 1613893) (lf 9150404811357684154414) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450596896) (lf 1004423674323501094) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105593) (lf 93467883945996) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 81370840170516) (lf 40134926016521)) (node (lf 129204361715851) (lf 1135026963804553306) (lf 1099008059235991608) (lf 129204361715851)) (node (lf 51132458688525) (lf 9150512907644345892928) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 1004410481660166204) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3260771) (lf 107763145932836) (lf 14161207443)) (node (lf 12282388627) (lf 123151745384464) (lf 8117504252211544850506) (lf 12282388627)) (node (lf 102158438020456222141603906) (lf 9298167939321234718810) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549861) (lf 14967079004) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094669) (lf 783715955561054232) (lf 8707664936990316838954) (lf 10403094669)) (node (lf 138001394393259) (lf 7084333443002902364200) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 1062926485121916940) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 107761266884616) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1400995) (lf 1135009371618508858) (lf 990899676335603760) (lf 1400995)) (node (lf 47834058006599) (lf 927837185985052718) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 1004418177033715754) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 6936777489418304241676) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 7453367388276404027404) (lf 1204363)) (node (lf 100616656707719) (lf 109964249628744) (lf 16375513136) (lf 100616656707719)) (node (lf 57729259987013) (lf 9298059833138968330294) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 115461539381296) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3391821) (lf 9002920916466635718676) (lf 5033271307)) (node (lf 4094042125) (lf 927833887449874448) (lf 9002920938456868274236) (lf 4094042125)) (node (lf 100948774286038799349235726) (lf 7822347338732888768584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 14966882372) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876933) (lf 3449251) (lf 1098968476817358884) (lf 10268876933)) (node (lf 134153036513428) (lf 7822176175558769311768) (lf 1098993765584797778) (lf 134153036513428)) (node (lf 64327135158341) (lf 860290892048072712) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393785) (lf 630578717843881992) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 990895282450497676) (lf 963877533915988008) (lf 108863060230186) (lf 990895282450497676)) (node (lf 16980123837) (lf 8265006128515753967656) (lf 16980123837) (lf 16980123837)) (node (lf 68725987057741) (lf 1062954525352886292) (lf 68725987057741) (lf 68725987057741)) (node (lf 115457138689183988937637950) (lf 666609717644263436) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 129751768203276) (lf 4630814725)) (node (lf 57727649128487) (lf 123156241842252) (lf 12616958008) (lf 57727649128487)) (node (lf 936859236700815496) (lf 9150449853951027707962) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047274535) (lf 945860937054306354) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 3277139) (lf 765702099828031524) (lf 3154255887)) (node (lf 91277957943849737030778894) (lf 1008901980485435408) (lf 891820485338775620) (lf 91277957943849737030778894)) (node (lf 8781650092016033906830) (lf 1135020364117164108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 990900782491205702) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3539327) (lf 909818389160460326) (lf 14429642887)) (node (lf 135801968320663) (lf 7084387477402337886232) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 738667311078342668) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 8707601867903835865096) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564827) (lf 1008901984982138926) (lf 882803388063301680) (lf 1564827)) (node (lf 106115624304800) (lf 9150539916047970631720) (lf 106115624304800) (lf 106115624304800)) (node (lf 778331) (lf 14966620196) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 747674507178983436) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 765693304271880212) (lf 10134560903)) (node (lf 11342758052) (lf 981901280086278228) (lf 1062960569982206008) (lf 11342758052)) (node (lf 981897982089117834) (lf 7822320312737077985344) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751456828358694338600) (lf 111063492804664) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 82209907429036952849072140) (lf 3244381) (lf 97867541135396) (lf 82209907429036952849072140)) (node (lf 4362477585) (lf 1008911876090232848) (lf 8707854102468317904964) (lf 4362477585)) (node (lf 12396644407632502259728) (lf 8265123242996786741326) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13724936103172250566740) (lf 14966980688) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3959644179) (lf 10939367440) (lf 1098969576328986662) (lf 3959644179)) (node (lf 11511308769138242289688) (lf 954846689524023320) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1108007568553951430) (lf 909832137485139980) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329235005) (lf 882780298319167496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1581217) (lf 1135014320695902262) (lf 909830483788398640) (lf 1581217)) (node (lf 97926090784102505085681668) (lf 7379562416274619760686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 1004400584847409194) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105537) (lf 801717702841729036) (lf 2105537) (lf 2105537)))) (node (node (node (lf 79791760605869320014209030) (lf 3195205) (lf 882786895388934164) (lf 79791760605869320014209030)) (node (lf 1053937981793255562) (lf 1135030264486920288) (lf 107764756545596) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 9298113881832055013440) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 12819333180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3260777) (lf 108862657576996) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 1008919572671741968) (lf 8707809069770579001418) (lf 102816619585683)) (node (lf 120410953392339) (lf 107764958093380) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 15839256684) (lf 2023543) (lf 2023543))) (node (node (lf 14832328845) (lf 878307490654584856) (lf 909820588183715882) (lf 14832328845)) (node (lf 9224227824150620029082) (lf 7379517376979811090472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 738671709124853780) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527037) (lf 108860778528776) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6778331173) (lf 107215269232704) (lf 936857579513495600) (lf 6778331173)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 990885382885965866) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 891789696731381772) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p36145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49341e392670a3e13e407580e924520c348414905878e026c00f86130bf217dc48289070fca1fac449888108a20f742b485170a3e4ed29dcd3b9105b4f44938882d0bf617e49f290e327d24934023802927de4f2c9f653ef8d6e1ae493380fd24514fb69f290e327d24934315926f27da0a448c153ed905a4f9487193e9249a4fb4841803b03d6184c10088230fca21342fd85f9008e00a407285fb0bea0a041b082f305f648a29f6d3e521c64fa4926862b24de0aa480282a7031e48fa9f4d3e927a249c42fc85f527de208c3f288b927da01040219005210611cc244852b24ba49ac9d18462a7db4fbc41487f1110a209c3f6881127ca438c01f83c7105a4f4493886130bf617e401480e527da420c29583e30212106c0a28092a7e34014239925ca7db039441487f1110a208c3f288b9078e4f44938861301e203cc91492670d72147c27c83e30aa24fb29f7d3e521c600fc0f5861327994fa69f290e3007e0f1c0f593d124e2184c9f7804321064fa49d453efa7ca438c01f81eb105a4f4493886130bf617e401493ef27d322143f8882927994f9641685fb0bf20114014862d24de18cc92693d124e2184c9f49005091600e49f293ef878e4ea41f290830a3e03cc93353e58c5a49bc2fd85f9008a00a407292710bea21f43f2884d27ca0c1c91481f10d720bcc1b08281052e460a9f6c5f90be6106c20f93eb882e495a9f4c04501754f9e0ee8156a7cb48fc316926f0542474a9efc8830fda204408553bb8cba18fc8a0482d905a4f7c91f93bb0c66493401e93e38626420a9ddc82d27be48fc2fd85f51cce39ac8718037200a4f8c8c193bb05014f8e41693e127b34f6493753e18c5a18ac871803f24994f7e41693df21c600fc926862b054e49ba9efc82d00be01747338e6b0c66493401c803d200a420c9eec17703060732416c82d200a4f5e00680baa777017c02e818906ea0732416c82d27ae438c31693bb24dd4f6e48b8906a7b30a2c8e953d780c245040f6861304760802416c06324ae015400c93d7249a20b49eac63321c520b602a806324ae208c3f2882d00c245040f6863d047608549ea9183056e474a9ebc8290fe2221441187e5111218f41e493d124e2184c2fc85f7083e0ffc1f185510a2e147c2889266a7ab17d42fd806324ae18f4030914110461f94416805503da08ec10a82b504fd4f4e3ae86dca7a318c48718629279f49bc14e91d2a79b4f2c100534188364d029e5c24b23a54f26238848b24ba02a480253c78926129492b863d00b20ff29e2d26b0aea499a9e1c7ed12221b729e0c2a921c54efe38c814106894eee15191d2a7630a5c147926f0c5a438a9a0d341277649729a0d26d27624d0443e87e511260f1c2f9809b0046005c20f9257082a124c227866b0cce460c93780a70c5a4014871829b23a54ec67338e6b007200f4019900521063d8405293b0a6834d0493886290c6249bc9d9d3b921c54d061e3861307ca145c2fb8023003e399c73593a90a4a147c841926b24ce144c0b9934124ae10849d98f61276240129a0c0230bee007c28981730a2217cc00b8e671cd610542ad80c726814ece21093b31ec14eee9dd9257083e49b29ded2670aea144a9ddc5f30046005c20a84a524c210a493653b985220aa48c180a720094ede01180170926125420a9256a76b144c93353b382e6005c00780931cce39ac0a8814f039a02ac8c1828923a54ec600b800f01464eac04953af878e4ea484183dd07c2149401c926b275b064480253ab82a2053c0e653a98c4600f429583e4a74f148c074810aa74b1c640a08562a74715a42ba9267079a1adc07484faa74324ac4968804a73f042c9cec827273724244085399809a0fba490c81b11de24829cbc6970d5d4e56339861100460a029c9c69905954e463a385868133026414e829b1e4d026678d82a31e7d025e04c800d012d4e0e2e285e28d670f4c9c146ad8d5a1e9435953838cfa02cc2304007800e00149c140ed81de03b40e6538f8aba1c6a9c6c12720e54e2e426892512194dde9bb882ca7131a8c25d538787660b229c2c5cb0d4612fa9c1c6b905e14e0609a81529067172c25d47f58fea20ca9bfc92511254df63f28888a6f7001c000863f04294dae003800526d54de64449377924a23ea3c6c7d10f19228648588a0a6cf0f3c9b3537588ea47da9b9c137039922fe3f688bea6e318f41fe536f8cbe4db63f488fca6d70d8c35c82f290a31fb4428482f905e249c4275369924e20ba9b3c62f0a860fca162c3b305894d96492882ca6c7038c9b0c8eb1013242c404535f827604fc014535d827a04e4014535b826604c401443c1875a0f029acc74702d6161a9abc0bf05b203829aac683091f02e4247535380da08ba9a8c3a507754d3e9a68fc7055245ba9a6c29d05360a147ed534ba232435c1518fb4a6930a8c1449196a68f493428c9266a68b06cc0dd819ca4bf4d1492f848b248d4d1623c847324a14d0e0bd9341830e073299fc1f5003a1804118533d836a06f40ce533b883e10b47bf53398f521e840b4837e95ff133c26884c315fd4cde3d487a71e53019403481cc9e3301341f9402da66e3c6401680311f1d3c6699b8f29006e3c6299bc02f006a00ec78d533585560a8414a8fc6a6670a5415082a7217d4cc6998903f09124c8a998c48b090e40ea997c1db0771) (ReplayFast.packedGroup 6 0x4c76178815d10f942be85792e10a424c72a14c3c7007a04249ec83e28a231b342884b89971250a28abc3d5079e152a8a9c5c90e2a101c2b2505ba0b6455c2909152a87347f483d8521242d50de0f281568a2303f428854358fa22044a0a8610a86716f43e685d311da4d42a18c3d30cfa1842a17c601003a08ba1bfc3af06fd50b602280610121304e0f285de9713304c1ab834d1711304e5d08351182550ae02983f2a8532cf4592834b16a1509ea0981dd0376066aa12c0f30a25508e00a801d01215086a0a9418a83f0064048541da226146487b541b860a00a4139817107015066030822ea82f171c2e4850ca82b193432487be85e307c4178541383ba054aa08c2a105563e9aa07c74906fd20463e88810a81b0f54288540b96660d2c5a254098c5a081aa03c63d00b2197c03e940592021ffe47187fea6871edc3da9342a80702fc15e4381875e0e02a00c3af0e920e029ffc16903394ff633e80b305010b2e1d982caa7f70eb40ef83bea7f34fe47ed8fcd0516406a7edd335050e3f6a9fccfc71fc60a547f95349853e4d229f9c6190cbd410e16386a18d421a7430843df878e0f7a2f1c4e90fba178a818d03125b2109c95e5031885a108497847e1a00a051c7ce43c38fc20f0a811d03127e6408c2389042a7e740c49f9846f20494fde216861907c54fd60f9834504614fce23a9031a06640c4243901ea7e31eac3d08736a7df04dc2b152df88ee11cc96f53ed80724fa29f5c1b1037605529f4c61f07c922164718884a7c706c40dd815a9027238c40953e186ba1b6a9ecc887102b21b440a53d580a6081a9a9c64f26a54f463f081e707810e7e1cf93cf8faa0f021ddc7c5074a076c1c683baa79b1f1c1dc53c9878e11f430f83e0909b0f442e585c908310576492884c82b305640d9815ca78f03f428a433387520cca9e2c7e910fd20b61d2882ca77b00cc1f053b987a2019c0668418a76f4b3c2459036a76b012c10353b38152117a9d8c02902ca07329d7c86f107f24d441f53ad826e056a9d1c7450e861842103c1f3040d08b60fa822ca71302a4230535383ea4d4a9a0c3ad0fb60f0a732c3ad0785291e2e580cd2711241e054846289770f4416584bb00da1062482c74b0a0a161a47ec5bd03b620b42ea88ed90ee224e47788ec905b076c1de4817809203b4014436f8e82058c1b748118d261efa3fdc5c50b66177a3fbc5c7075e1d4c3df41a180a20fba0cfc19f036206823f8c52b27c9080630d82008fdb01ec3f5c8250fd3249c3fd47e58d321aba31dd26d0c76438c3f2862b279d1f963f68f610c76438c12881eb1022184c10087ed1ec2493421693d110221f9492e83cb24e2184c41487f1110a0f841f1847308de14ac3abd00524d60644841463b8fda3d8440b863a8e731d243df47358e721e8c39a463b8c5a49bc7348e6527a249c43f68f610c66493421688110fca497423886670796184c1f0887f0fd223f444087eb120e20b493086130cba198c342863b0c721c8c3ad87570f3e24cc3fb88e50b9e08145d284e9176920b631984c1088a08145d24811806600c49ea924c8fcb20449e892710bf217d43f283c707920f34926925724ce18ac937846308c215d42bf84a524d649843ad8481148e1f443c247e58fca4934319862b21c649bc1549005009a20b2444c1eb040120b640880ba8fcb20442fc85f50fca118a40bc25723a51f96482926b27a249c444988110fda3d84216882d10fa1f9444483d70bf217d42f98461278e4984222847b192615142a784ed0b0213fc0808c95102e015402c93ea902f0f5c3f693d124e220447b0842d105a21f43f28889278e1114249887f0fd21fec2fc85f326e2495c40b8417025a01b403e82452281205e3f68f610bf217cc7338e6b1cd2495c2a984170962231c035806d0fee07348a08817039e09140a4807c920b4f44938889310221fb47b0842d105a21f43f288b911120f5c2fc85f5120a4e8c8418461278e4984222934108fe4eb29a0c5ad1925241640885f90bea118a449c52b0a4a147c841926b24ce03cc9a0482d8c2617e42fa83e30a4a147c9e284628fdb20b43f6924d0c5649bc31993b28fdb20b43f6925d102302cc0549183276240123f6c82d0fda4014053918311264f623f6c3d727a249c43f686b9245211cc408926f0c6a0c1c155923e8fdb20b43f6926f0c56493448293af2306029c05993f0a75f1fb493788938c5a224c87153418bf217dc28b851f277924163f6881124dd224e14291d29023184c9e89271105a18ac9269341275e22143f888290c5a438c0f593e127991fb641693d124e2184c9dc90e30c6649349e49341275e21f43f287ed24ba02cc0549183052e40123f6c7ed0cce20b49dc90e30c6649349e483c70136005c309889311e6113c249890524ae18f42f881ef1022460c91f80a705564012482c5f90be610dc20a481183e20c1c91447ed8cce20b49dc90e30c6649349e483c701364f4493886130be6498421489050d0a1d7491f88110fca224c3f6844f08764eda408c633249a0f1c9e8927110fa4ea49f147eda7a249c43098667105a4ee48718633249a4f2421489050d0a1d7491f875b24d60f1c04d801f002e17e42fb85f3112622e4228844f0ad2124c20c93b50a26145c29a83dd2106220c01e87ed10220c1c91493e581ce042a9dac5510c66)) (q (ReplayFast.packedGroup 6 0x10c2a43d3e9012951de34c9386a89f1a8c9c342bd8d220af2a1cc707025e10842ab42b18d060ac2a1ad40b2871508645f8882a837070c0ad54118ed2501e48888e6a8074d8407041e7875a079a9fbc8f511c94fb60ef8e64a6c7076426980b926c617529f4c05d00be07329e6c7ef103d4ef60f18e64a72b005c04853718c4651aa9abc4010ac94cbe2588418a5bf030407050438d320b1a7edc3b328ed2e260fa9434962f07e4a0d44bb876612ea164c1f50591069638181a4927f0ecc821493d884e501a49dc1f5284124e614f8fda8ba71f242e9493583ee4e5247ec3a511f924b62e2944e8adf16fc2b7492b88f24b7a493c48b27d9204601993f68e8b1d1440843f387a60fca492c2a72821247e1d59402922f2c5c5c4490b874a4f32477c3c727d1238e1e393bc91b30f249b8420183d608023f8c03d0fe10bbe0f882ee877b0e941de42bb87560aea229c3cb08a521ee0eb93568bab16f42ea43fb87920fea1ffc3c907fd0cd61d48334842f07b410b421383da084a10ac1ed04290af61d582bc85730eac15c444f8796113a19bc3a9066d0cc61d4833086db0e9c1b642bf87560afa179c1f105e513e61d2932e87730e941dc43e1878e0f821eec3c707b90f961e383e4879b0f3427c43fd87920ff227bc3cd09ed13f61e684fc8ae316fc2b844a18b86128240ec87b103921e643d887890d721ec435485d90f621720d7c8ef035d228e47788a2915b23bc456486d91de2362405c8ef1015206e477881a801721b4005484b90da212a415c86d10552006436880090ab21b442a47ef91c61fba460c8e3118122ae48588aa9087242c421483b921620ea462c91f1189232e48f88ca9123247c4484911925a24aa469c92d11a5227e496889e90c724b44314837925a20da47ac93511e91fce49a87f291a324d446848c7926a231a452c9351149218649a886090af24d442b490992122442470c90911c1237e48b88de9167245c4594897922e225a458c9271161217e493885e9043249441047e3924a1f8a45cc92511711e7e49d879e926f24fc3cf4933926e1e7a47cc93d0f3d23de49c879e91eb24cc3cf45f191ee17c2479c8f50be1208647985f0903f23e42f841af903e06ba40ec821035d1fce40e81ae80171fcc00547ef8fde002a3f3c7e700151f8e3f1800aa90b014429f948086d70e9c1b54371874e0dc22b9c5bf0ae515562e085548aa717042a945578b82155a24fc5c3093d128e2e184a2889b0f2c226445187961142225c3cb089513ee1e684faa8c316f42e945cf8b7a173a2e8c5bd0ba151461e79460a723171c9c8544783b65142a0cc25b283151161d79446a85b0f3ca2245e38b8a178a1e1c25b2859079e0f383c2982717146094f19879e3c62a15c3cf28554fbe2e493eea86307dca18540f875e503aa12c3d5284920b63e6882ca7670f4c9d953c78d9a4f1a483c3d3120d4ea61e393a88ff707843fd436f874e0dba9c4c3d3271106861e781a0a7330f3c9cc49058b8e24129c9c3b327254d662d79358858f0ecc16342cd87660b3225fc5cb097d09ee0fb827a84ff07dc13f427d83ee09f2a41c3d31e310fc61e783f087df0f3c1f745838b8e160a1f6c3cf07d952061e783f287d70f3c1f5446587a6119222fc3d308bd11761e9845c8973172c25c44b78b9612da25ec5cb09790d0e1d88342868f0ec41a3434987620d22286c3d50a190e0e1d7838286fb0ebc1be437b875e0dea117c1f5045d08ae0fa822a846307d4118428183ee0a0228ac3d50a29143e1ea850e845307d4114441787a2105a2b3c5c90acd15962e485648ac717242b1434187620d021a2c3b106890c160fc8304850707dc141441987a2106220ac3d1082910461e8841088270f44209446187a61182231c3d308c5144e1ea85128abf17242af45618b9215821dfc3ad077d177e2e285de8b17171c2c545878b8e161a2c2c5c70b0916262e385888bbb17142ee45db8b8a176a2f0c5c50bc1516e1e8945aa85f18b49da541787aa505a9fec1f727f9183e307942e873f077c1cf53a58b924e929dfc3b1277d4d9e0289366a8ff1a64358547d80ca08b2a3dc14928f323a440cc91f10310b26114822f0c920b22a3bc0f301da4fbc9dc5475807a0f8aa39d3d907c5233647788cc90b3247c42c547180ca0732a37c6990d5551b60b48196a8d71b6c1f19469910a244a82dc0e72851415682a905aa8cf077c1e054659026244aa31c64d0e61518631583f2a8bf1a1c3448610a72305cc9c8545d80c201b4220545b80da193c20c545983f21d243a18304a8af0324062802887c70f1c1f15455802a17e410354538c02007411654518b7a1f342e9544f8b62177aa26c5170a22502ea0585230a3e424aa05d0a30a564b4a82bd05728162c6c1a68b7ea8170d5ca05514f8e8e16bc3c45057968a30241a88b928a230f542885055a0aa415c295914ea0ab148c28f9054a89704dc8a9541983e60114a0c94498be6081a96ac52b0a464b520d2c7c90b8215bc27788d111a624d449688e51192174c0d28554a867076ca19456f82c61d04277856ea88f1d241be45d78b7a175aa22c04707e1510e34a86930c2151061d8813506812cc6474891d923e247258bcb3128822c641a78b16a8830d6c1aa8b7c96630d741a98359166150fe030943d80860242a1dc471091640d29eac63327a9) (q (ReplayFast.packedGroup 6 0x328c2638aecac0f13041f796072c22582cb0796178f6206fc29b853d0b0d58461f796111de611a4765561587620eccb09c64f00da08c2b08c53d2c1f13043d481b72706581c3db872f160258367338f070e4a3be29cec03b028e4e72b05c3b10766117422f96098bfa005c11856078f7607241d883b3097a100c2028230ac0b19c44835603886a50b2b00c4a50d650fee31e83faabff15d448355fd80c6105aafdc0a10cd61142af9c62f2be557e61d883b3075a57de5e98355165157d636086fcabe714f478c55f1875e0ec4af7c0fd0d9a0c12af6c04707dd57ae16882df158157a657082d317d9579e1d783b32bc54f861d783b329e50d4635c80e706a20bc4429815d102624349f0810886a30d441a9810928ca1b6aaedd5db111157960478444abc7029c13d539d82124e7410055e18c5e50b2aefd39d1111577620f863d27e5576e36d8909104d57660239480abaf1b04a1255d587620ecc0308228aa43139ca9055d3874e1cfc47a55d183ee07d416355cf8fbe4ef2ae6c7d70d55540e3659502ab971cfc3b455c98c5e4e62394c7030e51571e34086aeaa0f030ca8355c5826e0552accc7a30f661aaa61dc5b3187630f2620c703025a155a61dc5b7188216b461d873d0f8a30dc2c686d12b8a1a0c3b19599125d57162698accaacf076406095670bad078e0f183beab8701f43f5c7eb11111bb63e786ed0e65557e3e2955eab831f142c985d4a5ef164422484c525ed56fe3e695bcaa4b07642669524ab7b076426a85d6866b1c1c0978334ab7704b43818554ab731e8cad655b7849a4362adac59319a156cead995b521ca09248eb55b584ae094486855b39ea63d8c1258f32ab631cfca0855af8bae569442e88f0ab5b4d7401482f7068956ae17d837e902f029c0fb8816ab53012c13355a78fbe3992a6ec35529b956961aa812b0e0a0cd29e0d3c105520a8c86c53c19fe20a747db5331a7823f8414e8fa8a047402414d90e69257408c4959331258d4d2e9a595a505520a747f655a5a43a0a6c81f55a3849e486aad0c1410acd567e39e9410ab3b07540a5559b8e061caaa6ec12b29b903ee0b2819681ef03ec07b81ccab33224c2e755978e7e52aaacad305207e11cc96d559389fe157aac8c4392a5d53763e481d529b9563e0b48395032d33860f085b30bb92c066708b15098a2c02670c4d3098e3382ac6c7c70e7a1664a76558b875e05a40e6552981961a5ca94558982d20e02ac3c7a10d61561608e8154ab071a8c06684bcab03434c7f1828f22c955560979554aaff0e1ca5bc26b296d55f621a8266aaf70614076549384d60e1c3a0816329260dc44318870aaf3029cabbc67304fd4ebe9d782baa8030e64a004ae783b6524a41ac26b070e0abc41a883b107e21d415d879126a1133e26284d3099e2b9a9ffc5b503c24ffa090d36101bd044e0898121005155d60ec94d101c155ce27f8562aae3015c10b55598d465562ab7c67b050155b639e8768aad7010c049556982720d02ab3c4a1115623aaab2c165022e0662ab1c59d03aa557aab0c1410ac9557ea3094070ecd50463e29410aabb515c165555b87aa0f4c2c25559819a0b2aaabc169033555563838332a9c7291c9fe944e9153538c45455538f421e94aa8c5892a9f06f4419554d8f461e94aa3554b837a1622aa4d36d11e5550e10c82c7058a1eccaa1554784325516165954383860d1aa27c0cd289d55069b6887eaa7f07842ee553d816609faa9dc1e10bc554e60269450aa0b0ebca82553780864fa40145535a55e4234295927eaa674fa40485531a80e5182a97c04707d954b63258416aa5705ac2d4819ca923076ca485529880a12f2a93c4010875549606080deaa4753541f145e18fa61782a90c7dd2705547e053869304fd547646388e50bad1b1e363871aa92f1f4ca4b551b82ca059c014551984120992a8bc1370ac951e61c394e8914f234c453540182d250020a6c5d728f20532a8ac7a30f561e2aa89c7c7071a53a27f7cfef1fca11bc7f45511914a1282a87c26b22c9543623991faaa171c443df55098892541e34884a0aa0b1d341bf95038d8e1efaa80c691057553fe9b68824a9fb21dc44985d6a9f753ec244847723dd53ee8fb8473241153e60ee815aa9ef02fc16c80dea9eb1eb41c054f38ce609f2a78c29b1fa94dce2e49372a9df1f7c35854eda6a21da4a75c91110e153a60eb82df01725262a73c119021e00a2a72c26b06e1538e4658556a9c304740ac54df89fe4fbaa6ec5d728f2052aa6dc2c505961a7414054d98296206440354d7911253564158886a9a701d407194d1a6c2175aa67c83f100553363a084490ae1532e1dc948b029553269ae8346a98f030c25154c58982176aa61c7530b1553060978556a97f04d41a254bd9f663f541428feaa9770b6405f9499a6a2526406f43038e9a05b41818382a9730aa47ea54b782c61d041b854b582c615c2a59c1b503860552a58c135068d52be030822ca95b09fc1c154ab8f8a167c3419411a8221752a54c62b07d517860f085b50bc1529e0f09382a94b05ac2c454a38c9e105aa50c73d0ae1527e3bf854ea93b077408e8198a93705d43a98588a933202c43b54978b6a5222a4ad351056620ec43a54938f9a4d42a48c7cd26a223b42ea548f826a055aa46c7470b11522e40d8876a91307842ef443187ee) (ReplayFast.packedGroup 6 0x19a4b0a8d271af208cc9f98d13120222141f1852b1a120c4c68fc2871a3d34666ce8dc51a1e19a4b0a8d27005600f46848d7904664fcc47d815d061a0c4c68c936b1a3d35e61d883b3289208aa693c41f085a349a68ec801120637146bc8033007a19a46848d1d0632581c9f982551a2535e66ce96151d4a38fc1198d791c7e08cc40089032c4e3674b0a8ded1c363ad618a8e79850e39e26bcc801110e0f8c6bc8eb51d8e14942958ebf0322363275ac8011206589a6bcc9031af2378470682891a9535e66bc96271bda0a2470d4ea587620ecc7524d799ab635e439295dc9d4b17cc102822a9c9b17f43454e3f87620ecc114800d040d36761d783b1076609f4b04827a9a17342c752861f1e2636749f08e029b3b342c75286231e2a58547628dc51a66108401985e71ce234cc0e283af036e0ec41d6830f062a0c647268e871b3a054c1b1814701ce2cfc59782f30696214c3ff960a9a17185430c86171d4e3ab470a93e11bce0c546854dc584b65752685c2871ce9301604e8c051a16186c30c8daa9a173a943138dc4980b3be46e8809d1b760bb43d487b7180a1c7439886290dde58ac685962b2c2a0ec41d9803f111220949b68eb500e238fc31b826704553ad6334865a9c7f00fc4448daf104a349c9b6842d27e530166e88dbb05da3014b1483c7007e38fc4448829104a22149b69611102214ac292851f0da25854b17863d1b1a3afc75a95f103260c72b17c42d0da258b6b0693f2ac230bb46dd803f1c7e2224412936d2c2a19a432d865d0e4a107c72e4e3f87620ecc1198251045208acaea80170be617f41d783b30506343c1468d1f07421a2a685d6151d1e18f471f8d0a980b374404e96111d36585460256119ba236ec17683b10766584428b962d007e0f8c443882b111208cc128822b2baa17cc2fe8d370df21a2ab16c09d1ba23ab431486f92c5a08cc12895d51a4558b66e89615013a3a3c31e87f91a170ec41d988890062348c34580611a1558466e8809d1b760bb4b159611120620ac444803f00763ab46c593e1062e379c1468e74ac5708cc12782512baa3472b08d6112c53027474d56119ba236ec1769615007e2224414888507c6589c76393e11bda58446c68317051a39e2b08c6290a42149c75a8ebf0d825842b13c63d0cb958961d783b12c4703c41825621825a566cb0fc921029158761a58c2aac3719c49c456198c5258463be86fcac1f242436d505b8a56416a6d7c03f1b5e2222b05c05900f9581e69b87251a39570e01d8147049a570aa91c0d100f53b7636080f30a76503276ac2511a7700c469d4e3fa9fe196a6d7c82526da57726b9d5231111357e02c814700f915462a8887e9a771fe41004d358c7a1fe2696c0a70505301620f8eb88cd358541d883b30c6e18f411880611a4d0bb63dd87a90d550bae33483c703e20ebc1d8847101420f8443e88210fc60bb41758c049a1717f411848cd8cfa02cc1414493919a23e204ecdd12c2a027430986330c5e18ac1d983b10be608ac119823100c20ebc2fa8017050617dc00c83051a16015477c8eb9075e0ecc1418df91b76109c0188f0703de18f41e48d2d0402208c9be882111b219ac334849308c23b52696c6b91c85342e69a8d0b0522343a04ec09d0f761ea4696804707de0ffe21c86b0813b02743d483b10f6e0eb403883ff1a76365439b8e67028e2d1c59a834f16c934ee03883ff26ce1ea43db872f07620eb4733960d1a0f2d9436cc6d918491ec600894808db30d341aa8c7087ff07140db815500a234eca40409d9ba21ea41d887b7075a02746838d3b07fe1cdc48b8e6687ff374468387b11a5a02741ff83ef1a0e1b646b98d9500b208cc20d8ef91e0e18f46af86171afb240c32e4d7380b2106c28b85370a7a585c6ca8ef91de63b840748d5f111e230c46c84932c163b2c2b584fb0d76390c18782669abf00bc119880100fa051c7334d49917e22323d8cdd12c2a3ae236cc09d07fe0fbc20d85172c2a4d9ca4285391d7206dc3d485df037e1ec42c387b70e5e08cc77c8f071de63b8431e86b72c1a185c32f88ff12121b642cf859919e934f601882009a7707140db95849a0f357c04e83ff07de10e476e4a87950e0d3c54443ffac2a0ebc1d883b3001a003c008802b00a2011c029804d045208c411985fd0bfe18dc1828d071d720ebc1d9828307fe35f23fcc8250aa34db432e43ff9a5a0ebc1d8830507660a0c69d84631a92027c6dd83ff084e3be21ffc1eb00b20f241d783b1060a1fe49be87e307fe03a407385510a2a38fa69dc5172c2e390c6dd80e7273e080444486251e29341e1d783b3050635cc6ad8d071a7a34ec213805908c20804249882326fa236204ed615075e0ec41d9942b29020fac006800f002200ac0288047009a08a411882330bfa17fc31b82831ad23ae404e8d7d9afa0a3c6c0409d9bf20f2404e8daf1a5937be46088289b5f106c6dd8059075e0ec418281eb0ff24df43f183ff01d2039c2a8940d1c7d1fe63fc80b900f5357eb0a83af0f7607241d883b3098212f4b03942b29020034007801100560144023804d045208c411985fd0bfe0a0c23083051a7611b46a4cdef051e36ba69dcd731a76356c6a48d5f1a0e34f46a183c903e2039c02c80a104021fbc4145607898207243dd9615097a1ea40db960707d24e0c267c4cf15fe)))) (q (q (ReplayFast.packedGroup 6 0x382e2b58cc29027148c35b80e91b56011c01586251c164e9c40688131172244c27d86dd051e1d5434586730ce23d3c2b58f4a9c2319cc3454e0b8c4a148c074802b274e1adc6d583eb101a204c45c891309f61b742b487552a7616e2703c7150c21381633884609b8f011c6e38e03808e014c79d4df584fe17f41164de18cfa118a6e2c0471f1936ae026805300a218bc3158dab1b8a148c8208dc50a46446c6e282a90a464caa6eec16b0b7137662dc8dd182d6162a69ec2511a7936ae6cd8dab1b8b37147d08f8f053a3e4a6e2d0a9055241326cfc09f0cce367a6d5c02b1b8a36aa6e3c2a91f1534de69b8d2c9b8b371469bcd371225371630986b70db61c9431d4daba08236ac99547e7a6d21f9a6d5c2a92235367e23c844e9b374f049934d8f902a04226c3c7ab0f46361637b87869aeb1c64ad04d4f8822106403184449a530e649ff4d27a8420f925edd36910492f562ba9424841f36ec691820f1d362f545ed8d751a9d2f6e73f803f0c4e371441488131c86365428b93e497ab3a6c1078dbb1a460c846b48627007e145c6938829110a0f945ea81951b362f6c2378de71b1d2f56af38bd51c85349e3138d2897ab00fc02a8e67064e08dc073805517aa01546e88df897b7366c2438d9e841f083c74d4bd597aa208c44485e70bca0bc4417821297ab4d940ae8d26841f371c6dd8d2317aa35a2106c1ed041a083c9e64bd597aa2f6c2938d9497b706547794bd597b6579c6ee8de100aa0ec41d983ad064e2f5460782d11bb12f6e5ed8e429b074e7c4444bdb9b062f6c6c282851c5d2f6e0738627007e0f1c02a81ed075e0ecc35c8d871112301c106820f04162f6c13782712799361e41488130fe1360e1428d829b0b37d46d58d8500aa301c1938d869b57189c01f80551b56039c6038327032a042c736939b08de220c1f24c07875e0ec41d98c0704d62f526d5c627007e01540ca8e331c9208dc2378dab111137d67018e3d1b1e039c313803f00aa37d472f4e038522379c727805507620ecc71682b717aa0c9c7394df5821608dcaef4de78efe379a6f6c0eb0d7613ea6e3ce7f1b8e35a26bac28d054e350c9f08d749b8f371c6dd4de78c52378e338868a9b8f0a346e34dd1856e388a6e3d5e71bf1371602a8889046a0a34af38dd89b5720a444283e49b3b1cac1de88791245362e0ae82f09b0317d430286fc9a9715ac27d4d27842617ac1784d239a4636ec1838d271ad2579c6a58de3054237626a5cd3305163842699c2871c45349e1878d231a9634cc6938d75060e3a24af38e05050e38b2693cd2727c257c418683071b1636046fa8de1007a4e9c35b852b1026244c36d87251c05362e6c58e55050e38326c5cd8b1c22015415b86d10f521edc1d983ad0e623a1c3928d8dabd62fb26c5c2871b06387c01e852b0d6e03a471587250db651940854d279a46349c311861d1b5634ce753830727c2385473a82871bcd349e6918d270c3e34cc6a5cdc71e2e0c1c9f08e8b1c5e0a1c7034d33861e36ea693cdab061e3ab2691cd230c4e3a6a691ce9b1a4e348caf880551b2a3bac6998d4b046a38aa6a5c03f1a9534ceaf88eeb0a4203a401f8055075e0ec478a86c3060a39c40088019046e22244148813110a04241f18145028e106c0498d329a5300fc69488889b13007c00880ba9a5334a402a4d798f061a2a6a5cd4b11110276215809c9a9720a469bc813274d34b629186b727a534a611a82371c19349e6b483092c4a18146938df9051a39fa593c34f06b62c9a693c3af076634b2691c1fb2be2015411d863f1a4600fc69383112c4a1ad41008827104a24249b68d371a5210b432e4d3780aa18fc6a5962c9a5334a469b96071ab7147c36d4d4b883e106c02a820904be352a6aac7250db5352e021809500c63ae2693cd951a4600fc02a823b040257c47708829102603a4290810a9a4735541768d1f1bce0a1470a4d1f875e0ecc3398d2c9a3b15ac2284d0f8c7a343a68cc29d05223762689c07b280a1972687c4230cb9342e16894929a131b04a064c05911253541f04bdd801a23ce00b80ba8cd330241aa8c64813b00cc1f193c500f5015604e8dd100aa3012175c2590066221c43f880126da01f41aa93f280ab3be46858dc52c2a3674684823300aa3a3c69182eb11f624040ae87ff084e379c70a8e5917ba00bc6c583191d5a0c341898e3726d639d2175d6151d1e371469184270c7a08cc685865c80ab34241198d9d1b8a58541d783b10766349c68e86690066344c02a8e5d1bc23834687863d00b202ec00b801f015208c472f85f30bfa17fc1828e3305d639cc34583a1050e395202ad6151b8a349c68e8d090cd2344c01983c7046636741d783b1076623cc5ee8ded03de346403e808100aa03441188d5b0bfe18dc05d8eb5003e02a476383051d621c9471d866b27e61ae4aa44d19828e36341898e7897bb1ea43db80592c1601ec0a38bdd0e620c646c08315050e36225eec14507660eb416f82d32bf22fb2479c033078e0ebc3d487b70766386c6ec863d2c1607bc0a38d8306321cc47178725061a0c4c9f98e0b1c224db435c836311e609b45ee4d1384063422687ce5d1c1a352c02c95229a130ec41d98229001a35e2334cd9d1b8a343c3348d13062a347a334cdc507620ecc69b96070cd2003410182288cd334646ce8dc51a1e) (ReplayFast.packedGroup 6 0x35b44449605105222141f083e31eba382428c8ef69c133ba42378ec89c0314ec73a4df19dfa092c1278e0e9baf18ac9cc4d7b8c36092c32e44658b8e172c05484649ae331246cc4d538db623fc32d4c499aa606446244d67883e3a7a6a9c6df1ad9353631f82b7064e084a67dc56b1cc131266d486df1b321ebc3d3831319f6312418c87891a9a0c4c77e87a70f6a39b473d8edb0ebe1cc4730872519b1353618981b9038206743d387b50e620c4c3d78789189233ec31681fb1dfa38e434586050ce638046a68eef1c6238226a6c5c70a4a35343928eab1cae15ac3af8cd29a9b049c6634c4999f60c4c77e87af0f4e07043da8e8506320c343c48f1106fe1cc4737872518920e2c66c4cfb862618b477e87af0f4e33ec1e58d4d1ae2375c6f8942f06320c3411987891e22392c737868b0c2e1ae439286652a92196a6a6c31906261ebc3d3878919f611bc77e87b50b8e1cc471c8d591aa635ec6a68f2b0ebe1c946b3856b19f138e6316868b0ce638e4751c1272a7133ee73683131dfa1ebc3d385c50f6a171c7698e7b06321e2476d87311cc21d7c3928cfb0b2233e2627c56b189d39de3dc87a70d6138c61438e309c730c4c0e087af07023bf43d387b51bd63a8c73b8319061a3abc39887891c72396c3af83630e4a316276cc5331cf1384e31f863d1ba93796aa083e08dbf1b7c6edce6d1b511b7e36f829b1c4d36a63dc87a70d5524d6319942a8dbf3b647818f0f0da21b7c6cc8535126a369414f81931b5124d63d781c10f6a013c189862d040e0c341bf86cf126a379414f82931bb5379670982891bc924d63dc81cb0ce609f449a821d05953c3e6cc86df0f721e9c3558f5d1c620a7c7778193063236a2777cdc906263a3276cc7b90f4e1a043554ec3885a238a75fc63f00ae091410a4e878c323a1a175c42d05d53aae77887251cc53a5633982809d0f0f842148ede8a6b14d473a4e5183b61f341de88ed288d334620f83e2913317142e3853d27864f1236fcd9911323bdc36f8ecf1ca23cac3d387b50e5e11dc2e38ee50ad63342728c8991dfa13d67288f0a87f313d41fc87e29cfb133406095748dbf3a7c3da88990f4e1cbc77b8efd1e161b7c728c7251cd538d676f8e218b8a172c2754dd58b92172c6ea945b1d791b7e36f8f0a9c0317242e38e868dbf00e430c85c50b8e149475f8883121238042a28ce719d6164c36f4e018a4a18642e485c701e6145435a86da9bef0144a284df183d607c46e1830d1c95375e2e485cb0c7e18f46eb945b1d85226644c8d9926ce3bdc6f887af1bee380470ace791dc9380628c8e149bef11dc73c80b70f5e17140dc81c10b8e3a642b58e15199e1674669819d0efe3aac18c82a91b5937c673c80b71d923b4c74a84890a323bbc76c85c5037207042e38cc3198a164c664877f0339226644c8d989bbf15ac6f648999dee3bf428b85430a7638d46ef8ecf0cd637c474c856b113137c633584770c3200e41f2887d26fe347418c8db7050a38826efcdeb1be237dc7008619007215ac7a7887d117237b41888dde9c6b14ec2a185171c6a394473e8e991d2a3a8c2b586671133347444c88bf1bda0c4471c4e7d9cfa0aa418c8dc29cfb0f1c493887d26fe39f47674eef85520c646d94e7d8cce347415483191b6d394677e8ed91e1e3bbc75584730ad6186401c83e510fa22e46f683111ca138d629d85430a2e3bf471a83191b5a370c6db8db30c3200e475f8da78ad621f445c8ded0622369a71acefd0a2e150c29d80370c360a949e98e771d0a39f473d856b1d7e21f445c8ded062238d29e9c6290efe38429e6d3df07bd4f1e2e385cb27652036406810aa78b57cc0dc81c126ce065a9e1c7810b714f062879417003217fc42653af96621cb23f8c8150fe14e7e09681d50f8a51eca30536b8f5e1e9c2e285c70b7206543c34fef8a6e39e23f5c7eb2c153e369e188829c9b17cc7264f5d8efa17142e385410b713d6e31594849e9f11cc1f24f4b887257b2795c5391ce93c5e30285149b1f363c4434f158b8e172c059867d08c93c4e1d087869dd7171c2e5845f08ba003c2fa94809d8f1e442ea4ec58b92171c7394ebf89120f9275cc12703353ad61a2834705f23ac611086109d5b1be43d787a71d4f0e843c44ea581865402747c0c30d224eba745c42d084e3a7c75e8413082200342f983ee9d1318143454e8781e6145247fc90911fd39d62e485c71ce939e636094169ceb03cc2874e7387aa4f1a738c87f26da589a736c5c70b96397e338845c9cbb018c2094e598f8a1db272ac75302ea0e02003c623121a244c0ae8885000e0f8a727c7c70e7a53b2724d4fb1fdd38fe3958b3128c138f60fa81f304bd38ee03694a29c67139425e4e2f8b7a167436a85d316621caa716c397281d380e29b942c9b8b1f5c39b47398fa21ce26d5c2570cb9204e701828f10260a947168047001e3d3414083731ed9204e7178dc50c4a204c71686b71b56011c00782a9051e38ca71bc361050138ce28b8f5d1e9a0a041b082f302ba243436e87550d163e2a717c051008e03a47954e2d9c060aa4023828f05363d6c02386731e8d347604f84771a3938ae1478f508bdb17b427d4e1f917220326e3c8c110a5204e4098dc69c2b13b42c68e149b8f011c0288f2a9027371c6e288131c05386e3a385829c2b160c2b584771985)) (q (ReplayFast.packedGroup 6 0x57e606a8fb4abd7445c11f90b8abbf1f240ea85d6abb71314ac250fba23a440420f90faabaf12acaeac06d082956de0f29382ab4b4474ac38f3ea9f7003ca7d55a19e7643dc21090feab3f1e943d986f10e61027606b809ca997074ca6554db86ea02bca6d5587884e4402ac2c1d329f94ebe0ed93aeaaeb029c1625567832a153aa3dd47b0bad558e1fb8556aac3076ca7e5549a88e23b427c54fd8f9a53f427c5405a80a01eaaa0c5b10f0954ae392932aaa5303dc28a53098b32112498455238f4a1ecc39753afa75e175aa8ec21929612cc659885d6aa1305a41bf5501a01e11c4806501b88e6406aa7fc0a70175528e3828857294553ee00b8092a9ef4b9c9868473208d53b602080ba894f129c9c454d780c610529bdc63f0852197447d890126ca22149bd83e0a9ab057417954d38aa20f82879d0f305420a7c7dc50f39f560a8c87954cd81ce2d9aa5dc8f52947246439554999c6e21f225dd3b9097505360ea814c906b0b4441a54938f5a561aa3ac1d129a551ae0eb9498a5771c4495d4d558c2e35526a6c23f1a99194e01f86529c5f1f0c7174d378c3a34daa32c5932b3d512626695669b5f18646d7542d8f8a558aa15c1d7297524eeaea893aa6d70b4c9b5541780762222232c51d08c9179e30c85e68e730ebc39c53ff818654229f2c16329994f4e0eb94f68ba716f42e953c18c4e4f02788c13d1e21380e3178e029c671a5c71953c783c254aa9e2c1e52759249e1e3892690230f1c40844f98f9a13e2624c101189114ee29d95d6a7871394a9453598b8e4d629e0c03f07c1464614c828523214e7621190fea6d70b3c4a452eb82d20e0a761c6191d854b46ad9824704aa3cf25d6cbad099a2ed295fc57508c54aee306860b26be00a420485649b87186401f8dc2a15b1c64ab04afd8b5a2bf27f7c70506653e162d4953e9f03029c051938695fb13fc7be4aeb95fa32bc57584cd19413df60b5858695fb2bf426a84cb19bd2bf658884c915f93de60ee95849eeb1ecc3d686cf28853dce03584129ebb06ec0d981989e9f191c20a4f2b80ce073257fcaff1e562bdc2658cba9e5713542648af29e23087c1a34f0f84a63bc612c95b69ddf0304266849e9db73b6c77780d301ae3fb2777cf2501aa3d5a76dd20f1f06034481b4ed38a4a14ac8564ec99dde3b2476d84271da53b267778ec91eea108c7bc4eef9de23b6c7778ed29de33b247b94eef9db610bc95d4ed39da64b4276dc42b1db53bae20f842921f93ba60738d1c9db710b421092ea9da710bc21292be9d933b247c2841f1ef93b26214841d1f01237e46f88bc9d5716f42e08cf09d0b1a541184e798d361842737c7ad106523f63e688fc9c031b0c37e457d816215f42314db7814e0a026d5c7a50f5a1e126c1c7db2779359e3a482f5072e0dfc0dd83409abf1bcc39a4d4b869e0d345b94d418f92566a5b3c6b905e1195e3e481d52a3a56ea2f3c41f28e907ae0dc81c103d6179c6b686df020222640cc45ef8b262d9a2f3c1eb009a18bca4081eb2be63bdc9e38ecf1fde3b942b5862f1baa145c2a18d9901d2572432b841b1dbe3d2c698802f0bde179c30a861b09f63c0c6df88c3285e20041198d5f1cd517be0f5862f1baa57cc77b93c71d9e3fbc772856b0cae3b7c7a58d312b92106c2f789011c2636ac71346578b8e172c32b45ef83d63fbc77285431b3203a428b95f31dee4f1c767856b0c5e37542e385cb118211942f78d411dbe195e24a86569a8301341e48f4b1a62016401787ef013602ea232c0e91a9507ae6ea83c91c26171c2e58d671d3e18646c186df1ae236646a08e011b6e35b46df8f031dca391c0f5803f0d761194410887d07c211c4720d3b31d9d1196332866708ca3b3a6dbcd83062236626c1ce9f0c3237546b3802d007a0f8c443882b1b063904762830f1cde03a46db8201049e398a737c02d0c3250a2720cdd51b063a7c0168d670c3250a40728e6f01d2039c7204e6f8b92171c70ac6c10a29360e74f802d1baa359c30c803d07c621fc9b68e130cb219741ae8e6a9a3b00ec6c147b184b602522f6c56b0bda347232bc469197100b601686571d3e14ac78546578cae145c70a4657805a148474f402d8a2e00b42fb862f0c66505c32b8dc90a4636da32bc02d0a2e17dca0b862f1d0a18ac9b58d6d05523c0a081c3450782245a016c7b9005a145ca1684390f4e011ca2886a8805b145c6ea85c90b8e39bc73c8f19005a1ec4287402d805a34ac29188991a7100b6080802d0a2e3bac6df8059084e0f2430d82510206582c3f488250cad040e128861b03d6040c44488230fc63b3c04f8d6c9d0b3a1478885231dd13a16294851d1de139e628b8e851cf23bdc2948f0a9d0b3bdc28e8ee49cf700bc6af4e6f8a2e50aa730c5c90b8e4f0272bc3990f11392e128861b273a0024ae14e3782ba07c441082f30cca38da71cc61b049635eca7f88889be34e1c118465784a2222232ac03d07c621f40ae80e705e25694a1446538bca17ac329946b07c61954a6b46538bca17ac32986572bb5370e12788889b4f18142fb868a9ae700fc6b94d419b3235c436f8efd0b8e38046f88db71a8258149b38f5d1b6636b46e1861908de14646d383dc9c63029c13f4e0f8496094468b4e098a3211bc7054df19be236649b38e9e9be337c477e861b1b32380436f85c7007e) (q (ReplayFast.packedGroup 6 0x2b825bdc7a50f661cdc5f647658f8a2dea38fc5cd0d2e1a6438f876505be0b44b4d4a9389922f7a3b2c6972a821c7c34c876505a65a623b2cbe3099a2ac238fc71f0d32550416e96868e3f58c40ed82d105be1f242e685bd2a820f9c34b86990be61a343d98a93040a592c12f808f010608c4a5f85d705ca0bd447288e7155e24441c395610e3e567c561471f90c21cfcae9836d0e3e0a2c3b256318f9255041f386970d3217ec2fc85f30d1a1ecc549963105a62b5c102964b0186097c0418089041208c4ad694bf05ca0bd4566826b057e2114420889310c6175c2e781a3039e16341b583850236059c0cd56318f922ac45f1964b018201c4b2d80b917c158a60b58198ac230e2439f95d58daa1d9aad2c893115a173ca83858f088e587c56e40cf819e0732acfc6892d2156165ef82df156555061f387a527792dee2cf85ce859f2dec16e82cf15812dee5bd82d3155153f62fa8205269950b6055827ea69b58ec8155265a6224b3c20f92e8914f4f9445393fea4ab162c0dd8566a05740acb1848a9825e22a28d3c38d2ac146761c6835b12154406314872ea1f70d6cac248a987ee1c1c454502b850a0a748d84f518e4a4c42775d26524aa107c9244e2f8b3e0754a9843e787ce1a649a68e2f05a2567c5604e2f87ce4d34b42959f15c10f9e9a6968d07ce1a64775902b05a22b0c34486ad1c5e13a47a88ab2a0573bac9a6968d07ce5a1457186890d5a38bc2748ad31ea308141f3968d0d5a13a426086970d3217d42f98f51053a40ac88094d729f65644a7690faa20358a404c502b8d5a1a642fa85f300e20984aeb96111c62366c21391009dd71a64b42934d150a0f9c3d287c31dd6074c168835b071a2ad41dc868310e2244431a87fb15713baeb46968507ce4d34a9d869715ae2b54569868309863bac1028f51ad1a1a642fa902b1ea253ec13f9199a9da3e927a8c0991e7e38c41428f509dd75a34b42934d15aa1a5c56b8ad309861a642fa85f30c5a18ac352919929ae53ec775827f050a46748d351999d925754130502b80e21ab434c85f50be60984aeb95a5050a0a6c8cc8e31205518d63e186d50c694d36b4683e72d0a1a642fa87ad0f4a0b7c1698b29040a567c5f6942d17de1a2437b8d85072e1e140ca827d1f4b4d347d2542d8d322f8405c869717c6131c06081d10d1a1ecc341953b17be01d406d88071006201446588a5113e155c25184a117ce0fd42248be9219a564c5f250cd8b4239661ec84909c5f1bd4aa043e7ad0a1a64b4996970d325a14b498a850d2e07541f382d1156a2fecacf8ac106b653f41c2838d15861a246c243e78d325a14b498a8503aa5a3434b85f50f5a1e9456a9699040a567c570968f11ce244471786ad09d60f9c56c8e5915c61bdc6c296330f0939662cd86830daa39641c28299050e43cc71890cc9c5f5a1434b8ad70d322ac4061868d150a0754b46959f15c25a3c47288a509460fd4473889f040a17d4340862b0d121a94571859f08762b4c7758ec9050a0a6ca7d849104fe107c8d3479583aa38bc36a879528595a6e5fd8ab4ad332b5c2628ad4ad2f2b7cb4ac2d1157d2a1654282d115115a4eb42968d0d2e1a6416f82d316522fac5f181d101821334102959f17da5a3c475880917c202e406d807104cd587e2d794a497f72adc2628abe97f3587c3954bf797ee2fe42638bfa97ef13342698bf6ad2313ac356568f8f92175ab46c6992d175a14b44cb7715265a1e16d82cf15612a4e5bb8a9305a22a625bbc2dd05be0b4c5bb5199a36218ac35291a7085a46621a4c14106915a161cd93faad071314acb56818b9a134c5d65531aa623962b3fc12f0aa959f60388260a19f433c1448fbaacf759ec7d482851f9559ee14d8289218159e63e2859d28c122a645484a2acef0a64b3ac29f1f693bae775910cace71124963519d9dd60a148ce841f233159c610c825e9dd73bac87a4557825a155ab37c2f51c5959b60958feeacd716242c1816f281956be3e495aeacd3568414296468aaf0fdc3818556ab5f0754ad7533b8b6a3a9a818d031267553ae48594eb2ad9599e79c90f5085a4432b32c4c92ac103b607681428c6b16843b643e787ce1bec31a525f81f20732490d25f20123ff4238900091df11c4477414b82962484395566382820d1ab30cf1d1fa2109c7ec565f807e2222815d0451e4e109c815565d83a25192b2dc1d90bae4d869b080daacb34c9c81e848b25b1595e1ec92daacab13bc98d565389824e0a6c2c7ad0f4a36129dcd45b27720b12b28c41501920b12b27cb5518b60d6c64d564d86e60c82b1fc0412c7e0104a7f82c4a4ef1f2ca65500ba0160a8c93b564b840a099ab24c069045d591e8188f4cac5b49cc7b2842d24a13e967d2962cac8b1a0ca32539da2164e7488b5643815202eab20c047012543ee8808d9b083e43ec1518faca2033ebc1519100ac7f031405d563d89de195ab1dce31269558e62138faeac6f05d41c1563580da08b2b19c195269558c688c828b219158be0ca9488ac235844ad2828b2196109c862562da19a0a247dc562b817655d60629574a6ef18fc75f93770cb958a671896119e7e0a2c7974fa585460a2c7d255418f5a1e94aa0560ba65611c496e56098e0a38ba99dcf8926763ddaa6dc1bd29b60b1284ac4e308893b4e84a8ed32161581e3d287b30e6d) (ReplayFast.packedGroup 6 0x253430896bb155e0e1c27c887310b25994ac2808f04ce0994101820904620cd400b801925762aea17ec7a5277a1a644998abf0d261a541f389ad0c221b9cb5d8bd915261a645e9870507520db4558869717c6133406087c90b7a1a343d995852b7a0bf44728137114a23d4251874107ea2fa4284856692671a4c34a86990f4a4ef41f382d305a25a5c4ac895b158a184437396bb159a24cc549c08f04ca08c403684430d4a3c4a499c7050d2e2b5c34a869312b6256430887c90b7a0eac3d6868d15a61324b648adb2a822b64ad288f90e825ad456e42fd95622f8c5e98be517d62a4c5f141a38d261a5434c87a50a024ef41f387b31b1a068c55f82fd28f65a9c30842fd8f4a14049de869907ce36340d18abf0d261a5434b87ad12664cec71e86112d660bf4275808f04ca099c1188313002e4faca5649338f4a14049de86991b1a068c1b686970d1a24cc99d94e109d54cee1f386930d161ab25f2d63117cd24ce3e485bd12660afc5588bef17a62f645f281d90e0a574c2ce88e50ba524ce99d82df03b624ca99dcab117de2f4cb668be4a613077408d942703360224041816502ce00a40f981f906352afe4d782df129d24ce5618aad2c122ae21b6cabf05be2dea15fc2df069e2ab20d1c6930d2a1a641f387b305a60b444ad8b7b15c62564308947b158a1c1434b8ad701861f242de86950d2625644ad861107561a643d6868d2d965abc566826b0e7e1e7c499884310c60afc1b68371064e068c0b1960915ba206c56c51a185ea38b48cec1bb06894646b1d854aa1db1c947c450cd8462097a834ca1313fe13145014a85a0ce41a4392905e900f46448768287218d18d60fb81f9141a58dc4f045018a021a64b428557950a0b4c16f8b288a031a648d0968507ce363428082d305a2155c56f895912b6510c57186970d261eb456a868b0d065afc569863515b20facb2b463595aa2b5c40d85b315ba1174984455787ce0b4c168895912b6510c34b87ad03aa2b8c56b8ad52d321a0cb4788e511ce229448893ff15ba206cb65863515b1140634986950d2e36341f387ad0f66201c4a78ab1129a2b0ca21838d219a2afc55881d315864674438891110e6232c1c68ab70d162ad4b5f86832b0a18d42ab8ab90a022aea866c35b0f2a552455c859310362af2403c6930d2a1a5c6c683e70f660b7c4d689af28864cec5f58be301822fbc0e88be10d16131c34180b92d7e2f7c03a80db100e2014465889f0aae43345f3850117c94cee6c6868d0d2e0b7c5f184cd01822fbc3e196c111ca229425188eb1012239c44f81d107ea1a5c16f8be3099a03045f78be10b3e1a0c05c849101b60f5c2108071088256128d0c69907ce1eb434696d10d2e36348d096b705be2f8c99d8b7b0f9251245f084470892587c5f4533b935a26bca2187ad0f4a4ceab5bd1a10d325b446c6869707ce2adc4a78ab1129a510c1ad96b72d2e5aec55783872bb62ad2b5bc35b0f96074c4a6894f28861a5c55b87ad0f4a1b9cb5d8aaf156a0e1c1dc887710de21b443096b7157a169cb5e8784a3431a64b6883e70f5a1e9416982d112b2256ca2191a115be4cee373933aa3430f9c16882d312b2256ca21869715ae1ecc3dd87b90e8a1e9437396bb159a19dc13583a11e26453c3528ad52d322b7422e8449234136366c682d305a22b82b68c39d0f4a519ab67c4c529555b360ec96088cef19dc13e553d8cee54f2b65c38b2a122b329a4d34905420a1c8c45349a2f20a2c9215331a6924fe2811d331204554261ca9508ad3b0c1c133550985fa542240dc5ad2d391b3e37386ce82933fbc42d88571126206c48c85d3029214a43954d4f9a9e10eaaebc6472bad550634a86970f66550409b964b0aca510c00d8414a9c3023ca7056c98186132445456c78efa1a2ab62c1f503e60972b61c5090d9d5b060ec84cd0bad5afe27486acad7b1a942ed56bb872e5ace34987ad05fa5aca5fcc12b0e0a2fe2753c6e51d4d5ae60d98562ad6f11240b1874106de15cc27682e51ee924162d58904ad6b14249ac56af82d20e54b5756b3ad5e0df4b58c17104fd5abe34987ad06fe0e040fc82fd04fe008ca2156ad82360562b55c169072a5aa617a837ead4f07d40fc83429e271eb43d28f12ad4b1004a7e4e798d3e39e2b51c6d10a955a8617e837ead3f1f0c36a872aa0374a7480d9284ad3b14147be53b1a6b64ec2b4dc43704cd4f16a8b94d72789558e0979562ad2705a47165691a4de493424590048aab24742aa86d12b355a3610c82f906855a1e3d287b30dc61cc2280c5012cb7158c2af813f0829592e1ea83d10abd58ee0fc83d50d9a1842b19c2f906891556383812f0f5a1ecc46588590aa951ee17c94be86030c041bf4657825a195cacd852328f5132e2659631818222a2af5d5eb2b3f092cacf45558aaa555427682e50d9d567e11a9158aa8314049f7472d8e061cb2a7ec5010abd4b4696882532b652b0656082df05a25a5cac2934d83ca178a560cb7b03ca178c38fcbdf05a62b4a1f3cac105be550434c9689040a1a64aa0871f2d2e1e941f381e527061a942fa934c96ef0f641fb92bc95831a64aa0871f16f60f9c56094fd16ed2deeb4b82d317d52dde5bb968715312b060f287a50d4a4e0a38fcb7b05a20b7c38f86990f4a1ecc39b8ac096f71c7caa086990f4a1ecc5bd82d30e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x598ab1ac64f2c69129e33a84a6adaf109c73843f987920fe2604d6d72de2302463856f186960d646124c0986a6302a5bfcb7f2de20d4c1ac8c08ade330741a58c64ab47192434c94ae9e9f568c86b44ab89563d3ab76d6ed049e090c85c56eda22e08dc8ac54b9a2a208dc87b510fadda11f4242846b203d3d8e7b194b9221e31c2a5cc35906ba2d1a8a2d2d7207611cc98150e9a28a08ec874510f86ae2d9285dc045281140e6a5c90bb20720a3c88756ef8476301288ec67508b93cfe88e8f3f20895bb6b76846d08fe4b2ab76d02508ce40cab75d2cf2dd3122481b56e780c63d3ab72d03725ea11cc96756e3a1ae486c11d9134adc31074214928eadbf18acaf656cd80c2494a98fc7ad0f66159c0dd8586980b189c01f8c04a1634c7c29090b09fab119c7ea507bad9a41ec292906cad9b14a429391fca69f4d3cb6651a986b22dca85dd4b923512e0e1a78b82986742ec1a5835918655b76324822a96ff2e4c5d4834f16fd5b6e5c98ba906b62c6ab6cc2f5288952e6b6c829129715b667d98297218d5b5e5db8b95069e2e02b5ed6d72d794d3e9a790c9052e3ed2b6bc29705523cbab66d1b1207e0a3c88c53919e4210b47fe50bb99160d4c6085089973e2e1c1a78bcca1034054877828f232541fe9c88e049ec72c745db835b17293d0683f90890a3e4202799c0e90a4250a2796c24d1e823cf479682431e653d067a0824f046e3d127a0cf411ec50936b6682590482093485d526986720c6a929c64904593d0611d8f40a497492c295852124d1492e929852324951fb611c87ecadab45ac148921c9eb347d490f852b20e53cc67ac824f1e615b4e35b86dc9e875b4c7b78f3504763d0ab69d6d321e2091485a56d3847209448a556d1a40247d42108f56ad7748047ab8427243547c67ab921b048a44d27aad6bb1eaa484421691f0ad9b438c11c9140ad971bdcb654d858f5a1e943c38d852d971b9ca2156c9a28249b41228f609ed75b247b78f6708523daab64d6c9085e10b493e56c9a50610ac95156bd9e3a0a4478d4b37869e2cda79fc28f236d38ae7938e2b1e7d1fb602b87eca69f0a449a756bb9eae10ac8fa56b5a09a051c87147ed80621fb444450a18d9a4282999c6211111480e90091f5083e486a8b7d16f2d6947fe8ff91ed23f2107490151ffa3e247fc20f9210a2df4ccc8b7828d21b55ade8b2829723d14cd6149933522dd5ad68b291e90522434ab59c35b16c55ac63d687a50f0e36143738e78ad5f09ac7e7565b83e6080c0144c0d86aa3032ac2c39707013bae775842908464912287c0f70a1d352e3d986472cb622a259dcd4b2b0a0d6c59d56a5a402486c8fa8daf21ad5a667f690d7051e45aa367c7ad0f661b3a59ac34f06b62cd2b4bcff10e4a3fd2b47d21923ea481c7049212a3db108c21491ecad03474cb2bd21b0e4a487ab1bc1db2c631f342eb88ed15cd36763e5871d0e0a352c6ce4eb5ad4e3ad2758d6a70282598cb198eb0a81f5114b58940eac134abc39292aaab7b0f441e78440ab4b03f42a54abd957a0c12acdd3e5190d56166a58c32aac724d4220555f88e6496aaa0c08f04c92cc63e48b311a8151c60dd81c3016a4d6aa24c6d50b3a557a5aec4cd16b94f1602d8216a77b049c0cf53af92de270416c8a1295831f2c560533b89d2176a989d2611ea33d4498952e983b25a3a95dc1db0bad497e0478f78a4ab24443b1519d811e13aa556c26704be020c11847bb8f761ee45569471046146469b085d4a14303f42894f9d899e2bfc5724f83826a2ab27bfc2f5233a0dfa7bac04101252a1e7ba8a8706b60d545624f7595c22a441a68aca97cf1f2c9d74b0389922c0a5f2c7b32d4a39e25acc0f30a89231e7c188c724c12cbe3d687b324a92b6e59f834f165d2b0e82680371f392b063e18c8c957f495c936841f24992af63dd87b901ea497a55dc03f0076424a55cc7cb07712ade80a929708e649fa558c64708312ab60348e8495272a4c556842f08463dfa556cf89084a4bc2549cf8325d2109c98849339e2256b2496d2ab24fe10b47b648cf9f064b3c2169310918f051c85048a98c8e104242ecb5906b632c2346c35b194915562a585b88a131b0c8c845018daa4b82265c67508c1130e05280a303990cd6b408335153d068e34c81a30a021e949de96888947014429c948086db410414491b2866b131454e42fd80ce105215fc5211021068e3d28501277a0f9c3d986990d2a1a4c0d18d8d057e5a9c19a82d105f90cd61f386930d2a1eccb538699066a0bf655f82fc866b1eccb5386930d2a0f9c169895b05fb51ec30842bf866a1a643d293bd0b9a2b0434986950d2e1a3417e83a505be0b4415f87cb155a2afc55b894d15761c1430885c3025e558c2aa88cf118e23dc42e89190666566c17286d11eea0db4561873d2d3e2af42828ab886db1a6434b8ab7066a2aec1fb81e50bc61a5420887a5125a2ae455a83eb07b2491217ec6990b9a2b0434b868d05fa2ac45e98be309962f9a17ec6990b9a2b0434b868d05a62b5c5628adb01860bf4454433583ca178c34a86970f664f1217ec4c315a9068e34c87a50a024ef41f387bb0f5a1ee43d981a31b1a0bf4a58836d157e0cd21b6c7b30f761eb43dc82d305a2256c19ad47b17110bf634986950d321a5c3d293bd07ce24cc1b68abf05fa0b7c15f8aad156e) (ReplayFast.packedGroup 6 0x100465d8cb519723bd42d38cbf0daa536465e4913879e06b478485c30b8213042c684830dba52a44478cc12e2e32d2447c5291b2d1b762e185bf0b8216f42a486dd111e28dc6668cb71996176c20185052aa622563388610911f170c2df840109fe32e236ec5bf0b822f522d2c1ad1e1216fc2e084c108860fbc1f581a1001e145c36e85a50b1a120c5ea85488dbb204c27b88c3112a36f22d2c0b70b7e17042de86dd192a326464b84ff0b4a3b9a36ec6dd12260fec14d888f105634f468a49139a7e36d46e0846d2ebe36c236ecec11aba3adc236975f1d651b166f784f68cd70fec6a484f68b57034c26c44df890635da226d72f1d3a3c047848617035a1304226847f08f6119c26f8ecd0c2e16ec1e986712c0a4e2434586970fa2590c009802b00960124a10820f2e1e381c2d595ff0d923704308864b1afd16ae2e085bd1dce364c2d385ab0a56338a26fc5bb1ac233f46b786710d161f443aa87830ee2354433584df0d8a1efc34c953d1a8e0a1c6a246c58d6a1b146b2851f09ee1b7446089128cd71f4467e85bb0b8216f434a87bf0c961c5433584bd015a118c95f85a70b56359428f8ce28cd7170c2e085bd08ba169c66e44df87a650c43088d4503e60a3469f444d9e12170c2de84d70c2e170c2df88af11624dfc43f83e10056000c01c844d1d9a590c6b544538b8616f406a84de8143170c2df80a10cd6114a703c68b0d2e1f443a387bf0e22381ab97c1ad083610a42178e9d1ddb57b469748b78b8616f426b88b7112b20ac69e444b8b8616f4235844b09ae22c444a41ad9dda06b2b8ec7d72e3953663ec971c9ddb18ac26086ac9c5312146b54da18b8616f4bac4bd5992a13fc64b41ad9d3a3c24bb38613035a2f5477a847b0a4a36841ee4dff917213da6d0c87f11623c046c8c5c30b7a5dba5eacbd508f63bd26bfd5832af237fc1428e2897ab5d9c31693c11b79194e06a8e24835b5d9c30985c30b7a06b423f80392e5e0f820d6c1ad1e125d9c3098d6b0ca6147ca1084f7007a22fc44183dd08fa2f5431681911b412f560c88d7e8ca706b4329862d1b79194e78497671ad616342fa865308fa119c77646538b8616f4bb586130b8616f4329972f07b9194e2e185bd09ae17dc2fa86130b8616fc45788b126fe21fc1f08003089a194a0d6cefb1e125d9cbb881ac8ca72f546c841ada782119c309803f284217d46b581911b2200fc2e181a9035606b42de852b07c6194c443887f1c72205441588b12eda5d7469e84df29b20362bb8d76708fe4f02bb7c47d09ad36466c895ff1b255db6295810697ab145c2928ef51dc62f54766576bae5e4ea2bb1c5bf0b7a5d8abb4c47d2781508628f83e3284213da776cf0d1aee3b5caff8eec89ef16fc2e086b709ed5d9e74e88df88523bea2d1c5bf0b821adc28d85a311be13da2d1c5bf0b7a1d6c28d85a2aecb02a401457638eb6168abb0c47d1e015d7e33892bea78717042de84c12a7e29ac9e146338c660fba400c0a3015220ca225c5c30b7e199c225407b80f6200445b43fb8b8617041fd575d849e505abadc0f300515d666488c990fba4e5ababc5c30b7a22ec45884d6a7874f0c01453c18b8616f49e0575581ae1fb2ba9c6bb05e155c647d962685d718fc02b887d05d64d94ab857518fb2304a3d8c04500c21ec27cecf9d099e32642668c90ae9f19dc4668832ae9b0ec438787beae530b7cb94574b8d3204326f0c0b31bc15b8e03696e28f1b0e843c65749836a12f2867d0cf05360a147ee57478026008405d4f299e5208c2ba2c6070bf21a2aba1d0212052107c81e56e38c9e1052af5d5eb2dc55d0638a8564aadf0ddcab7573f8d324e4cb98d731058d5cf600b80c5045e4e4a364c6c90d8a1efab9dc7110f7e1b242b357398c560fbab9bce050d665cd60629386ae6714c4a545731818a0a029e0d3c12e5f5cbc26b4b5596aa2b940398ba489c31384b97c8b311015cb635f86bd0f7d5cae39e85970ec55ca60eb9727871a4d42b92c115024a515a735c1d705be0e1c9a84c5399e60e2462942bd81860af2733ce6b1cce07329bcc6910416247a46cc87310ee232c4498c412d82589c9bc88d8ae471c2c3848610a9170d5ca4557218fb64fb2b8fc7d728be1c2437087308b6316c42ed571d8e1a1cbab8dc40126ae070c25e571989ce1a5c3ee86b0a91701cc170959d291620b2b8bc40108855c5626086b0ae2710dcb8057118042118ab87c7d10e8a1efc3a3890681031c342b2407f8102000403f570d872a5622b85cf57243610b48fa57098c961efab83c63307e122a671d82cb0d4622a2b81c7d90bbd043e08c810f0766515c0e6816729cd4b56ae8802928ae01841654ed3ae064b547694e158a9e38542a3570583ae4d42b81d0b125c941ee2ff82fca0eb41ec8fb92230a5641d2b80c06301295bfe8fb92150a4241d21f6c05107d95bf633c845cadf71eb43d086aaadf33a94a8388ad1089543e1c3950eadef07ac77e56f58fb24e0a086c7d70d61041e0868005020d344e02c861504ae18f42138d12ade706d49c956f185865b328b6cff1051e45b2696c61d1a5934de01a8d369a17076c68541a58b1e0692560c7c9158156163a49584ac671c4cb19568d8e265a32b36c3552cd953f638894fca98f1a44a63547b8e2651ea40dc74b103554263a69508ac3f1d1cb0f56638e32)) (q (ReplayFast.packedGroup 6 0x103c0da81c3096a052c9c185bf0b7a2c4467a866b0b5632ba335c70d26ad052e26085bd0b7e028420784b511be19ac6578401019a300458881c9036a06f42dd814b2896223c8568f29185e14ec6e995c50416023c5e3474b88765764221414b8a2e0284368879d0b7e06a40d587930b7a2dbc4898c2f06aa052c06b8d9d0e95244e6ba90a1277d19ae25a866b11bf103c0da9652896b103c0da84c12706103c0e485bb014212d4b9685bd098215fc58684b707a6244c26e88df1175244e20784b50afe2cbc2608b0d096e15d422a8715014216f464a89130c5e10ea64ac51717a92f961e980a1098228dc45d4bd581423bd423d84831d3a35ac3179482965f12d4260840f0afe223c586c7ab0ab222ba2bfc1c9038616ec26087bf0afe0f442068401014216f426084dd089a28ee31486a88aff159c2bf84b6896b103c0e187b3096a159251bc6dd0c5e12062408a3a8af716ec2408a370f7e15ec51dcea108fa3c3251bccff08fa3412240c47b09023aa21f8c62f07e2004c3084a1d8d3e103425e474ba7da3212207c697081e02842dd84c1106612f4471840d0e961a0444ac4c1272d1d3e31783ea8e970f4c0508f010c5219c43a546dd87a618a444a440f8a2e02842dd85bd09821a5c41984bd07a61154200840d11be0fac20786dd1e02238c308943103ea0b3450e8de91b9e1d3c4df82b71c2d1d3e2ed85750e9e586250ec5bd09820f64a538a2891c75cb43608a368dbb1a5c26084bd0802237c28b83eb081e11f436e440f898212f4207840d080220cc22a83d3014216ec2de8913143a18444718a378d7a07142b14a1d8b7a004c51f8a1d2a42079404988b492270f4c36085750c22176c51f46dd897a100428b86dc91bf02843178e9d014218a478084c108fa237c6d0446b814218a4317846b1dae119c75448e3889a1efc419871108aa1842235c46b08fa3a4a470c7a50f465c6a46ec5ff0c06103445d48bf8d2e12da028c051290105be0b7802888b713fca7e95930ac21eac38a81bb26be184422d858a917739e425b84bd08aa070cba08610916f3a7420e8eba916b3a742158d2e916706ec0e18e6f0b1522c6bb08e9c915f06f4258858a911f15842af81c30f6612f2446c7dd11171304a53474fadea1c34b5c474bae2218422d8c7d30b6102860508efa8ca7194c65746dd87d63a72362c5bf0b7a170c34b8cde8cd716f42df8653962216ae2688cce8b4f12dc25c87b30b4b070c2b344d989b232b22d1c7470b1514c625b84b90f5a552a282c5830b0a1eb4aa744f782ea530a26eca2912da134451f44d989a2333226bce9308f63b42251c46708d23a82229cb2f096d11363a5874f0c21112e34b8832880b17042de8ccd195a134458743fb8b76192c68187be87e702c423141ad8f6612bc2b340f389021214a40804d1add028678480a101e606b42e185bd0982101426c844b0946113477a83f307f6222c45984d7090a114c74e43f39d223acc29883f307d6011c221444d89b2170c2de848109ae22bc9be844d1d75128e20284d91e1202840798e9d09ba128c77a44d988463aea202cf09014203cc2028e9d09b23bd426ec4810b463b8a26cc405035a128c20d842f1dd9128e05081ad1e12170c2de8ee3290a365c29184f7117622e4458890d09ae34b42428e81032a35aa202cf09014203cc0d68e9d080a12042428ef508a713646b5440588a63c2405080f31d3a06b42028d6b09463bd426cc5311e31128e78480a101e63a7402681ad0b8616f425188dd1162135c20d83ee880b114c78480a101e63a740d685c30b7a101469796030a2e14c477a976311ba22c432984dc880b3c2405080f31d3a06b421788b7080a112c6de88b51d9a014c47084a31dea14c41f944a3911e5d8a229cf09014203cc74e81ad094503ce30b842908fa36449e0844b115e22c49be887f089a4ea41ee93c911c6147c01580391ad63b341e980a91b7a3aec6cb8d2f1dc607cc07980630051113621183fa880b170c2de842f0b550286b97844d1e02114c05095391ad5028678480a10a621362050c517079e06b478484c1080a011caf684351dea35ac75d83fb111a222c45f889709ee3b8c28295832af237ec0508ecd2c0a02a428384ff27851416260850508d2586c76645058b8616fc2828cb8880b0f3c0d68f090b8216f42608ef51ad601349cc844309b214e436e84691d9a58140548e050a0e13fc202802919c229aa26cc5171dc61adc27b88b9121a35547344453ae5e113478081ad1e12170c2de84c10b4e1694029893507de145c22184531dea34bc241891301a614e426c8ee31bfe22ba229c9350a2e3c242988ee309ee22ec45884531c49169e1e781ad1e12011caf69481086a145c2d386c51dea14c475d866b1dc51b160d685c30b7e17042de84c10b1a120c2a48505147632e46658ccf17ca5d242ee45058b8617042de850509fe28dc6668cb70bba39e4ba445a7835a011ca4085171e1252142d345a5ae5e113478081ad1e121694a428df70a2e169e29c8ef509065d5c27b8ee28b4b5cbc2268f010b4a3c2448985a70a2e34bc77a8dbd0a6234f43628ee28b4f5cbc2268f010b4a244c0d694812952169c236800f1a5e034c5868e051d992c3677a85c10b7a100458785bf0b8216a458645a79e1216fc2e085bd0b4e333466585a91de9169e2e185bf0b7a) (q (ReplayFast.packedGroup 6 0x106c05086290c6218bc2fa814b0b8616f49c481ad19760284314862f0cd506b66bb8d3f2ed2355a0d5c14b0b8616f42358cba8353028431785f30296170c2de8ca3116e535c45a414b814213040a586290d59052e260814b0f4606acb2581a911ba238420281ad0f4a1e8405085bd07f613fcab9840f037611542c386110a7a5d9c51441ab835606b40a580a107e20fee3eb87d10df90fc60a584050b8216f466683f1035606b45358a6d03521304aa984550c221e8405084d902d63df409385370336379c24043f18356170420285bd14d629b40d481ad02961e943d080a1098214f4299840f08aa18441f8976719590fc62608403087506ae20285c10b7a0284314862f116233320d4c14b0fba16fc2e085bd19de06a41fd8c2f277e42849d241a98b7a16fc260814b07e206a40d58caf0b8233bc3d180a108a62dbc9f785372ecd114e2de85bf06b61f7c64243fb8b7a16fc1f881a9069e12bc64241ab8b7e16f42e088e119dd06a6202814b0b7e16f40d487d119ed06a61f88453124621e448c8857080a052c3d085bf035206ac2de84af190a0fec55c44af8fbe052a229c0a10da21e743c9872a87f70e141c48c5526725aac1728fef185d0fc60a587dd029616fc2de87d719e906b60a587dd0b7a0fec2df84c102961e8c3d280a10d82170467783f103590fee05086c102961e943d084c1081e0fec2298bd5095e052c3d080a10d820fec2c381bb0f4617042de8563199912be0a584c10f42028436083fb0b0e06c42ee44538dd202821fdc0a10dd2052c05087770f3206a43c985c10b7a0fec2028cf319c61b443eb87df19e23204a848c53096a24c443c8ab906b60d3c5b6947b1859103e25b88af106510163ee814a87f7052c05086c10c1a182c3d287a10f4613040d68401115e20cc22b856326be02843a7802b0d821b0c35a85c1024a39147718e9d1b2e039c29083cd1c3e042a0d6c5a50979052e05084c111160fec0a586c10d7a06b420288b30ac5101605085bb0d8a238a0d6c0a102961b041fd85bb0982238c257888e82970fec44580a10b7a1304207862f0966052c23595271931052e26080a1081e12cc20281ad07f6222c0a585bd0aea223c20086fb194d103e26083fb080a114c445814b0b7616f42078a6109fe223c20084dc88a70f541e983d108a5103e73c88dd1176113430884551066072458687be880b06b41fd888b029602842df85bd0982339429983f1111d06b61fd888b014216fc2dd85bd098206b45388405081e103425788e30dba4e5a259c0a10c5e5d9a207c3fb0142130420786c1111d103e26085bf111616f40d68a7314e20fec0a58ce5081e39e425e81c3080a028444797410a6e1b742408cce881f02842df85bd098218bc45b843b195d101644585bd0b7e06b45388a7307f60284260840f080a169c25b86c11cf1103e2df85bd08d6333a202c5bd035a222c2df83fb07e3100432941ad87f6222c0a580a10b7a13040d685050a620f5436084ff0ab210042068ca707e215fc41943f181421a6c1f89766835b0fec445814b014216ec2de81ad037a072425984b12e5a15fc3d587150b0e13fc5308be5198906b622a83fb111602842de84c1143a06b43d587ad0d7e1d1c25e8401080a004c2fd8a3f07de1a2c2bd440587a602842de86110dba18bc2bd840e835b13041fd8a1d07a6222c0a580a10b7616f40d68405080212f498f84ff0b0229846628a37112910162dd80a107f606b42608a1d08aa0f4c445814b0b7a237c40d86110c5e10142408cc49037222c0a585bd002617ec40d48df8b7602841fd81ad09822874445814b0b7a18a436e8013103729841f78404835b1b042c381bb037e06b4b96440587f6222c05085bb0b7a130427f8587037606fc0d6972d097a100420286290902103ebb38c98880b0fec26084bd0802287422a83d3111616f426e861087f7222c0a580a10b7e16ec2e085bd098233bc5368a6b19c6103c40d8cf30dca1d1c37a8e792aa211543088405097a100c32583fb195a1efc214961719fd10162de85c1111629b4535814b19c6028440d8cf30dea1b942df8cef0982103c3a38e792aa206f42588587080a14dc21d481b8eaa103c0a5888b0b7a17046718a6b14da16fc67780a109821a5c51d881b02d622542fe84c101421a5c51d868b272d136634b85bd0b8213040da84bd161e100c26c4895889a184422a858889bf06d4ad3440f8296222c2de85c119c616fc2d68cee829713040a585db081e0284260877d272d103e0508517081e1c7426f86fd0d7a1afc0a584c10d2e16ec3df81b7270519ae242847f1d51137e05084c10c524e5a0a5c40f0e3a052c28b80a10b7e17042de8cef09be19ac35486fd0c5e18a42408ccc8d531afc3608f7c8cd7137c207871d0a2e028444a96190c0a16ae314868a89bf16f42e0814b0982028428b84df0b561df45358a6d2d62130435445ab8b7e16f42e08cef0e8e29ac53685170b7616ac22a87470f1618a40b593590d823b743088e79033606d40db97090979137e2df85bd0b8233bc3a380a109821e043bf85ab199a1204317948301e703cc26f8f0c8b5759ac3608504881f222c2de814b0b823aac05086d10f3206a43c984c10dde33ccb908c81081e12d4498887926a23a041ca94e305a22ffa25ac7670b423332207c5c10b7a0e34679414b8982) (ReplayFast.packedGroup 6 0x1f44a3748cd826a592225ac6b909691f9ea3981068fc70e149fc893926691d661c28759053243ca3acc92521b60a947f943498e320d22333d2271fea0a5c8b84643861e4efa2b6c631040d124e25296e288a33784a27845e87db14fc1f643f9917213ea1d7c21905950e8e38794b0839309ec063974e837f066caf98196813f0e8c72181c91cfe027c6ca830d07f236ea04fc1c9013e06dc0df8101033507260df83a31c8657c404f8ef3036e3b8402a81c503920c1c18583091b763c1c6ca8e670c4a146c228409f8746390caf88ee100aa07140e481b7037e0ebc783809f1cfe0c1c1848dbb1b2a399c312852308a303a411b8d1c813f027c2288eff2bce0a546fc445188a2027e6b4809f1dfe4f841498df8813f0ebc78383a31c8657c4770809f1d3634dc6ca96250bee52121d7c3a31c86027c74d83af07621b0c18280111225114668f849287470e8c73f84512bce124e6998df888a30e8c73f8d69053e388a1fcc2a7051a15b477f43a388a236ec2498d6907f2124c6b484510745124eaf38df908a236ec1428e2288a3027c74d8055038a07240db81bf062a0c4c7838d951cce1ae4073832716ce057448684511ad2579c6fc8a291dfe54e428b8d551df111462498df927c23bfc1518e22813f027c77f93e11bf21144249c2891c45114604f8eff27c237e42288d331cfd11461eb8d231c86114404f8eff1ad24f846fc8055038a07240db81bf062a0c4c0ca8f071b2a153c733852b064e301a228cdbb08a2124a2b6d3e11bf1124e6dd83d71ad2083c249818f1cfd124e04f8eff076655e41468df888a3027c1fcceff27c20a3c6fc43c786b61f9a1d1c2a91b75084615b8ebe813f08446fc809f1e0e0e8c6dd8295062a39fa1d1cd190423084473f95e7055635a2108c09f1e0e579c6b482a9062a36ea04fc09f1b7608446fc95e7055235a2108c09f052236ea04fc09f0a5636542928ef3042206446b44211813e14ac6ca8313055639fa04fc61f078e0ebc1d98a291bf22334765866708e2579c6b48039124e027c43e888711064dfc40a890908a2367c51d8d951172199c02a81ed1a020e8c1088e432be23b8435b80e9079a5b4c2b683f910421b6c084870318821d643218492842305740f686b901ce20843f1821116cd28ee02a81ed055236ec1868e430d72208431f8ef894530a2c7114985930a28a251bc5c92a1526161cf898514532d4416f8a90943b167ca084985952226145b981d916ea1a643ef971527f60e441c28b410e7e52ac5b2498595220b7c0f38b509307540c18249318fba529a491c62d04cd24662a792bf0a95244e29e862f8c5e5202471c55d0831069e8b191bb06c64722071c0432eb5037606e81a701c523860dd837e91bf11c49ba48ddaa46573246cc7db28cd234e16980bf01bd20b63a696a085c30b841ac882c91931bbc39a48bb8e1e1cda45bd24b1e8122d64ff89fd005122ce4c28983005122c60759752915f41143929046912b1eccb66834689b319c423142d585aa1362447d28324fa108c93c488b8f560dfa076c0ed0399206e7ea8fce8bf718242fd868a903320647fe900308ce400240cc819249211b4923481988fe557a3f3c355181e1b5460a479d871a0e1c6254799872a09ea3c9c1f7269d1cb630f86190c464cb2362d31108fe40f235fc6190c464ca2354d24d24ce1484841466ba76e121423e902088d711ac95e465fa15a58d4b31465387661f7434c87be8c671c3c1a245dd85ee0d022d2d51b032d160604781588aff510c355457b8fce0852298c63f0cb914160e981d7151d137643b88932b7e21cc48e88cb10320d6c3e48c41025a1cb46a0948b2b3a185c02c88d889b30d2c26bc20b225d133e1ee94691aa912d631f83270486197c47d936502ba085c00482f08967014c31944af81a2344a251c7b90f4e5ce435544818f8a54c2235d2f30a3e4bb222dc7df0d5511562cb856e88a706cc73241ad91a623220d5d4430d6105ce18b815682970c2c9df40f38d8214dc37e40a1829602840d5853d01e654ec3a7414b81e6052c2e185bf2ece05cca9d8ca083571304a9f80f282e713047c280f282df05cc0b741a980825d92079c5c10b7a170c0a58cdd03565d9c65180f3080e1152079c4530356170c2de814b0b7e337c0798cbb0b5e06a452a8a530142113430886c11ba24e240d6868b1e0111562e185bd029606acbb38ca3098210ea229c6050b8616f40a585bf19be03cc2d681a90142130434983fb0d6106b6242847d1aad06ae0d4814b0b8616fc2de8cdf01e616b4a40800f01421d3caf98cbb0b5e295452985c119ba13040d5844d035a38146e886c10dfa103e3868dc4880b04dca0941ad9c523c020d5c5c30b7a170466e84070e9503ce0d681a90b8616f40a58a5514a6170466e85bf19be03cc9cc804d29022bf422d8407089903ce05081ad26ce170c2de814b197616fc66f81a914aa294c2e08cdd1eba133c0d59153089a2bf407941ab8d5205ac52a8a53035617f420241ad8142052c2e185bf0b7a337c354816b0352295452985c119ba06b465d8481035617f42028317268a454c2674405833e100e3bf868a835b02840a585c30b7e16f466f86a902d606b21f8c30f06fd06b60d485c30b7a052c52a8a530b7e337c0508cbb0902128c0d585fd2712135a0d5c44d0dba16220d4c1ab0352)))) (q (q (ReplayFast.packedGroup 6 0x4efc9d281412e6e42841e6836300823e04ad643cd82d652940ca818d039a0b0414d828510363f4a1b2c0630c9e2134b1a81f5086e0f44a2d84bb289e02ccad680431c22538c31482f506410d8e950847f20290bc6b3189250d621e8c1a182f1255614c48a442f18a2e14441858309289a415429890b081cb10dc9a980e485df1f7c171c1a30d61039620d871d122e4d3407280ef09a6078e54c834f152903be988853122a903965cf834f170d001614c8000800718a4700400180060bbc07780010c7e42e40fa87252236078c8268311008610dc23e83b704aa1c7403183d105c60ad40d19613000a56b43d186b0800b0bbc07787252236078c826831121be000431f90b90e3a10dc12a847d076e000c17182b52c260c942f593bf1dba444c07582f110a62214a2d81a303ea2ae430c841b00c60f4400f866b018e0f84419803903523ed2001c2ef01de000431f90b90c7217ac2f487252236078c826831121be11f4393872115721864423884902ba221400282f106520c940019612800b0bbc07780010c7e42e40fa81e3209a010c392847d1572186420d806307a2001407283e10cd600a2001c847117205740fa8db91b7a10dc88584350836018c1fa83d105e60d9c1b2836311ee23e486488cb10da0b04a608003220a02cc0719113079a13f4a0e857080072124442884726fe36e46df8dbd013e119c1f080030072113c7da8499102e073c0d7400181de1c94177911b03c64134188847d076e095455c8619086e106c38e865d11f6240c0ae884b00021f9c1929613056a0b8a3f3d0df076e10dc17182b52c264efc76e88b122250b8e885838505c6035415082871f6a068c88c90c9165e2432000c0ef04aa2ae430c841b0cba240444288fb26ca0bbc392911b03c6413418890df008611f41db83d12172097c1938d4d16fa085c8648341000207dc9ae866b07c10bbe077872503c611f41db838504aa2ae430c843708361c7403181f3008a0bbc18c8631061e2c3c588907d20b218fc193865d16fa4fec47d808f150e4d94169821285df03bc39281e304aa2ae430c8437083642ac18692330fce4cac3168b0f22ba18fc193865d11f64d9410b800905dd1f9e34086ac88fb11f434290ab06264aba342c319062a423223ed11b21de0c5c82641e381de1c9c392872104aa2ae430c8437083600f40f187e7221636f488d90ef0616437c0738a3b223211f49e4887d10fe22040ae936d27b619742f485eb0c721a1417882f30e7e574c1aa89292852149c3b34a3b81ce1c9488d910b007a095430c8a3b07c221f4443887f02ba20549b6865d0bd60bc41aa81049477119c6f391048fcf1c943f3830f060e4aba3f3cab9007a1c9412a8619086e106c3f392331ea2039c51d93c905de4caa51dc41b10fa21fc0ae936d0cba17ac31f82f122ba0c9451f42efa466095420d862d161e457431f83270cba23ec9b2815d1a9a084c17791b3056a0d84a7947e7807a095430c843708360c54318922b25422c3c07391490c7e0c9c32e88fb12024d940ae88851a9a084c17793c923260ad41b094f32559078e0778ab9070a078c51d87e707a2018c0f980451b1200a251dc437157203bc0f187e714760c3c3188b0f0e3a0a8414f8287034640fc5b68fd694771c9414f90408fcf040418d967503f200f430c841b00c60f44020802901ca03f4889852127be0f8a0f1cab9007a0404077872504aa186420d866b07c221fc9b6829f0cba18fc0f180a70fce0a1c86447e78fce0c3c14391b28fcf0c7c3188b0f050e44a20f1d0411f6a078c7e1466b81de1c9455c8437086a28ec3358bd516de02cc3f3847b08fe40ec81f90411f6a1df433886310d151f9e21b87e697ab119c239903696df4bd423f902e9477008400f843700c60f440d480a714760a1c8d14a3b88ce1f9e14391a483c718c458740ef957210d420d806307a203bc0fc9117008a0c3c183830d26524aac8538623076e14ac3f38355147600a414f81e2947703f417b854b27f6303a3f3c03d0fcd078e81e80a7050e46ba077d22f1572106c07781e31116188c35c90a7007a14ac073905b07c60d5498e488ba22e4ca418a92aa83c7445c18992aa81df3bf421b806307a20e141db8bd500862ffc18e81f316de078c11e91590c9e58d451d93532de24efca2d84bb29c602cc01495ad01de222a0f1c31d03e6583421b931100863bf403183d10122078c088814f02a22a6401484c3180f035481e4b6f870a0c7421b871d04b62dba5ffcbd50632445a5a5d68516952f963d187b30d612df61c293fb16f92f561c284370e3a0c7c18d8631161e2dbe1c286ad03460a1c5b691ae957310d496c8435157249325b6c673165e2d0674a827d01560b2a597d3390d612ae621b84350e3a1c9496e8ab921ee0c3c18a927f0d5a068c358829f050e40848cd933912192c461e883410686070c9ae87b30c961af4471861108b311644194b0f808a2c3612d8206957758cc3084ab9886a1c9496e841b15762ae49164abb8e4a4b7412a829b05320a1414e902124fe466c96d83170ce636dc55d909306c2080471c80e7104617aca6a4ab986160a6493f4a8f848e29ae3138d7294c3091c6024a3f84b64d4a51dd63526a6513c9df945a945311fc602493984aa091c88b49278fbe51fa492c6971561244e049804504bd24363398db69213) (q (ReplayFast.packedGroup 6 0x1374b6084c114ba169c5254c4b87a60f543778a6506b6552491e856b247131060ce81df070e281a617c9d51aea2972616c7d10f11301e2f985ff0afd2ffe2748f849623077c1cd819a947f167caa44005800a025c0ee8063000a02540218a3f16222c3404b4bd5ac9a0c8a426c84d154d2eee16e82db15a92e1eaac8b7d8d5a51bc5b7c7dd09d52db6020970096830774b144b2f87125122588ce3b2ab23972586c13702ad1de63bc87710f7d2aee314893895731bc439a4a95894a381251fc0051477025cae7968894531b2428949278fba522247bc64b0e3257f2424c7731c991f9e18981568bd34eac0cc44838712572a1e6c64b0e1a57f2167c6972dcd001600287d7086e581c35840ef8cda19bc3df40d5879a5bac2419020800b21240028571086e10d420d87e7011601140d186b129de1f74b4482cf056a556406a8aa715062a6454f967706b6576c54e40d5909a17a451d861b01de0354269902126f63f0a077d037017217a481b92cf0c3200e46f280ee8fcf018c04880050fce10dc1e881a30d6253bc3d187a70fa25a2472685fb272655740da81c31fb6055a426c2df173d0b3e55482cf124e23da067c4c3019d21260208005086e068ca77962b2d111e5681e9579235d0b8e34c82e2800b2124b1a8437124e018c0488041287e0f0c514884d2c6a1f9c21b8a3f000a3a543ca9477070a2a3e0de81b5032d1e5616e963526a64e942ad84010d321ac43ee87a30fa21a043ca957305be2e5c5ce8b1917462e7c266965c94c30b7c5ca4005ac6a1a6421b86b10fae00144404795ac6a1a6435887dd0fae1e5251fd635086e28a4a71945a947757e48854a29a6a60bd4424943f07860e5418d4849909a4d4c0fa843700c60f440458848909b018c327884d2c6a07d41e8800f0122233436249398d421844339938691f319c448c86290dba1b943454795ac6a249c0d186b10fa21a043ca888111ef0b7416f8ba08f2b1e5416e967705be2e7c5d18b990b3a076436a84808f2b59dc47b8adf15122b8c54c8ad912721e5247bc2db15422a9c5418aab06b61e52440cae105b62aa2425c6290d820fea424cbe52b59211e3b787710a9d206e3e78736903343bc14d90148fcf10dc35647578fb2529a393c6c10a25116606384588dd71b8437586108e4354ac99347018222055a362c1dd021e055a335c1b502ad195618a956687c311fc01c83e08c730c5439a45e9980e4c422b8c57122b209548a04571847a08fc93645318fae06aa227c67316810d9e2638c7481cb188c82d400195720004072800486cb0bdc9df42ef82364f9a10ac4c717750396045808f24da039431d823f0496450458790e281cb18ec20d820721c6301421b841b00c60f4493080e508ce3624ba381a924b90396930926d21c640141258a28800b10dc35682ef217614c421b86ad05de18b4072871d000a000455c8435083608cc0d1825b0d621f043e882152aee0d9c1b29141056e460a1b3c0bb0d1619c440c42158c5a085434586730ce220641b3925b22fe44fc15b83dd014620ca1eecbf717f50d9e233846f2302498c0ca828724750856316844f061e0c6418a857124da186410a83dd0bd61c0431f863910fa372c6e69053227644f40ae80e70caa0bcc42c836711ed15c638e85170dfa1b04354444f889e15c493693bb120222141f08039007a49c429287568ae3113c1ee887f26da4eec936421587ba21fc9b6887d26ca15c432e80092286490410a829f056e401c05391868ae30f74443887f102a4db432e9085007a042a298c4370d5a0bbc31680e50d3214c40628b0d059514c621b86990d621e8c35682ef0c5a07cc072871d00c60f44ad68a3f058e19cc178444f8c46186493a4365a4c249b48a0861926f50bbe072871d00022ae41b2844f03460bbc25dcf8101750bbe21b86b10f4e1e8c12f864f2c2a38f411986ad0836018c1e896132af224cc05480a3106610649d293bf0ab6130c0c482ef0a2e29ac860828721c1113e1b280e5086e1ab40008ab90836018c298844f21c612ec602453187a207d4b1a93530d3251fc7c095b8897749b4313803f111220949b683d10cba498431d863f08ce450492e81f526a602a4338935d09750d960728063012210dc0008ab904660d9227ec6190c7e534a25dc3d103ea193c55d935281cb10dc356800100820114072863b0e3a0bc2227d59f216608fc872436588360d9460290e286cb498423f900485e31ab40d1868b05c71f4435840e58ce659ea002c4370e3a1f741714001800a00041238ab9007e189c444882526da106c5308a8f03f610dc21a871d00c60f4435680e5011a38f412f96150c9e21340d186b10f421f743e882f106ca362405d818903523e0405184c32c2620cc0a0841886cb2a3c28b8a6103f6113c2dc836509332f545b7444f879a4c3c23f903a879b11ecb7443658ce205bc1b28587072a064c34593fd281618a486743658aea1b143928363264a11ec7a843638d821b72178c4370a2e1c741b184370d621f4435682ef063a18a474486fc85df10dc03183d10d621e846c480bb05de06a4051883328b50bbe031864f109a58541e88d89017606a47c0961306724e9426190a103165292072c71d086e0bbc35685170c4e091c0fd84350836018c1e880e507620bc40fa864f2c6a213434c86b10f461e843e883650802) (ReplayFast.packedGroup 6 0x1eac296856709de282a4f1c7690742286a4d7c76914361f443c3868101723962297c58d0da21e042978101032d077e4e68a1312b622840ec83db135e0f4c1ea8c2f0172234c0ef880304d622944f193ff19bd27364bf87690b6a286a4bfc99d07b60f3c1e98c2f1c91250e0c9854a9143130426689e514051da63b4868313fd1da645087690982279483447699142284c4ff859f0f8a250c1ed89af139a314c5078a6d142e239447388a512224ffc3b48a03070a139465a895b13f602f40de81b5267a076464b819b016e04748c8807512fd29b61e989e525ee280a4f2c3d107a622fa4e6c755114227342b485b913fe285c09389e4942f22843b28a1293cb2284509859f0f8a250c1e783d511ce2444b518762939b228450989ff0b3e250c1e983d5141e13dc4f189cd071650424e6c8a1142607644ad48a199de283c0f089ff124e16cc50388d7140611242f188a092870f4c1ea873f19c5235e1e883d30d2e139c25b48ab8da2455a450c9ff079e0f4c4fd83d9258d22761e783d1206120764c584f712f91f961e983d513ca13dc513479b93b635d453646d39aea2742347c7c90b9d19661e98a5b14f229fc97b8a48891b0f3c1ea81270a8d0f6e24683da8c831e841e044a187264fea24fc3d307aa386a247c4d3098e2952246c48d0bf2181c1cf868a891b1f7ca3743db99ba280c4ad83d307aa27fc1ed89e309ee283c224899d01720f4c81743db87b612344938a1287b71234509895b19ba280c4ff83cf07a20f4c1ea85b514360f6c0e8897f19de16cc9a68a0f140e27ec22483d925720fdc6508a0a87b71cfc2c683a70fba337450184c70182170c4a183d107aa33bc2d98a0f140e11249f2816311ae236c468881d114222ac4948129093e12843c886410d1e0f6c34087e509d227ec2b083f7141512364ad8cdd140627fc263860b0bf20f3c1e883d307aa076467b858d091e283c27b89e30cb21b4c50d87c50e7e17544738911113a126c2468a170b5a281c37e86d50ec611c4960448d8cb23374501889d09361e6c67b858d12b627fc26381d90da6286c3e285d511ce244447488cb07aa0f4c2478a0f09ee278c24689cd29823392246c70f0919227667b858d12b6337450189ff098e07643698a1b0f8a1754473891111ca0f541e9848f141e13dc4f185c32ba61bfc44e8a17091b1f5c246873f0ec61b44398489d87a20f543828703139a35d450546d387aa123c9ac8a0e8cb33374501895b018227fc26381d919ee163444e848f141e250c1e983d52c3e16b46e88a1b140e1cec3d087c50baa239447388a512223bbc25086410d1e0f6c246c68128dd0f6e1e283d307aa12343b183d907b6147c36a86d3104223ec32c92fc891f33dc2c6895b03b2337450189ff098e03042248cf10d02123c44ec89d114222944758ec7094133c666e8a0313fe112467b858d12b6076426383d3133a33f42ea88e511ce23ac468889f10124f949aa89e30172286c8198cf10732403a67ec7c128dd33de66e8a0313fe0f4c6298a0f0b2211249814cf5824e1532679c2f5063933c615582a12a4933be2d48c5299cb32dc5054cdd8d463372671c9e30e7a337e27b8a0e99bb0f441e980cd097d332e3878dc4997306ec0d9819a992f249c26e8c97197132fe1e783d5195932e61e783d125de4b5c20f9320996f1c34b254cb587a20f4c34b84be995f325c30585f9079e0f5437e8cada62a4b5c28f932499470f441ea8ca1826e158264cc3cf07aa4c5496b85212149325e6298c9714e616545204c9798a6166c2c78a3c992b1f7499d4c5382d6556a625c5a10b2a29e2617c95b05a626ba52ec2df05a2253a26ec19d02d6297c0b489ef037a008c303892714c64fec50382811a1651dc4dd41dfaa4a533c752419d833a298c0ef93d1140d077e51a955b14be077c533859909b9077e0ce949714c506766208989189606744f7966f1c5a27541cf8a0703be30bc3e68a5c985f1d246164a5d8da21bbc53294a318a50676625819d073e281a0ced55b14be06743f9c591146906763e6955b14be1d040b18361074e31044c48c4b03aa30bc0ce85bf14ba518447288d10fe652d464a87a50f16259c48680bf018226eca278a4a985f0f441ea812b025a30ba52ec74102c60e9c0ea85bf07a20f543d587ad28c2239446894b5192a1fcc094812d0ace297264ac3d107a602f425f8a4b089228d2625d55b14be299c2c98c4b14ca5c8426e8a069897312c4f7955b14be299c2c98c41131207542e988f110f25a14503838906b613e262ac0cd2709312eaad8a5f14ce164c620898903aa312c503972114ca174c474885918a64ce4a334c5385ca0bd4b3689d49897556c52f8a670b261372620c1dd0236066a4cec023002a02ea26eca670bf2181c51a868b071a1a0c95941df833a181c1ad834d06ae29944ea899d0e1e0bd41a1837b043238c20ced55b14be4d140cf819d0202046c0ef81e11312281c53184dd13de3104533859318960d6c1a68a6513aa18ce17a863298970f441ea939f0ac22972620ce2d0e920c4461644dd833a0784531955b14be0f3c1e98c4109ba299c2c9901725024a642398a3489bb31040ce81e114c6077c50387cd12ce067c08d8989267a556c52f83d107a6312c73588771126137453287cf0f121eb425f96c11495137643b88930f9a0f441e983d521f6))) (q (ReplayFast.packedGroup 6 0x17ac14c9219192e0f54909803f0c4e11f22f5c03f0c4e0f4c1ea92a50bd64a5a36dc60b0bf20f3c1ea854706360e8437e460f84260f3c871924d0c4e00fc30745f1879e0f542f88c990a3a149c96946bf879e0f54952851924fd001e35f800704260f3c1ea90e3249a499c9388627007e1aec28f86db26e2245441583c50466337a35fc0070d7e1c8c18b923e8e47084c871829923a51afe1ea83cf000e1aa410990e3249a0f4455f926d279629aa32dc2130cb6435c10990ef0bf2181c15096c72231196e2fc86070cb60a6415396c72439196e2fc860723ca0a74b6392ac8c1f0f3c1e983d5249a499c92e926b268e11f22f8c3cf07a60f5484985472132428c852856b0a32288a2f5d2a908fb11bc6938dde800f084c00396ed000e08cc109945307b60b6c7a743c58c4e597a003c007078a084c1e890d7240236bc90d4007878a17ac1e2800704260f441ea911321fe22c4427936d2bba445a003c325064e11f400383da88fb084c0118607267e09fc85c82852251001e1e28007069a0edc10983d107aa17ac8899117156e30bc0758619285211f22f5c0230c0e0f5431382852cbe208c412815d26da17ac98b91af01d61aec2f845eb8046181c1e883d52bba196c976919f0bd603ac2f8c28106c20bca1e2c21300460f141e783d107aa4af496990f701d61aec27991f525b20a1431e861b2336196c71b88fa89e70f3c1098a1b21ed001e1e7800709e617c43079453064a0f6c16d87230d7e47d2391c3d524251afe31186b90d7d17c627986b904260f3c1ea94b90c4617c4193823722261afe4588855122a356a2f8c2132172091c89a44f3800e1b4439a89a284db1c3c1a14007800e0f3c96c8233000e1ae4109862304da147c36d89151056597c88b426d87aa4c5a003c6b90da20b9410983cf07a20f5418e8007046609b497692d31b5e444a003c6d105ca084c39a831d070a1ae41e783d11346093cb7690f7156e30bc3078d55064a001a136c6d10e6a33c410983d1046613cc28f826d1aaa43fc48a882b1b8513ce10983cf21ee47d414d818f204109b628f95dd11fe3552109ccf70e6a084c27986bf0e461c9467883130be233f413647238d7e13cc1098cf704ba515412d83d5263633f48ae46bf89e6084c417825d19ee1afca2a825b07a20f5498b92f122b2191450144f3842633dc39a84f306260c1c67892330e4a48ba279c72309e62622391ccf70e6a5a0439191c29313084c67b873525564abc91587250e470c3467844f393c6084e12e802323a6084c9148307247e0a7ca769004842720bc12e945507aa499c67b92710a3e096c8a0926d0c7e474c1e883cf157e1cd435f807104260cb467f923f062613cc8ab8cf1011e26244b3872329960b4c1ed89ba99ff0974a2a83d524ce03ac67b92710d6e096c8a0926d0c7e474c1e89257079e2afc41786bf0466008c1e28287230638dcab84cf7905e0974a2a825b00460f141e783d107aa0c3c18c831519ee49b49339257247e1aa484191d32452450430c863f050e179c07486bb2932460a67bc31528aa08cc1e885f119ee09b41938cfd11624bc44279369118909b612e945504b6008c89a914905420a1c1db915b04da44a267ec82f0c3218fc5014cf7862a0c3c01191c324560a8414383b7246209b48ba4a03864e084a2f8c02307aa484c95282a1050e0edc98c91ab04db0f6cabb421383da515411980230c0e0f141e886bb1162213c42893690be22314109826d056a09fc8cf482f84ba515412d8233079e0f441ea92bd25a64b6492691510c7a016c501830f245a0c9c458882f042d280e1e7924d25b247d496e87350e4a33c41898a0299e322848ab8a6499cb05a41bd4ce3a4ca107421492f099bf106c650c25d003a005404a4c9787a6481a617d0ff083e445a55bc3d52226148428f847c94db016c3228217064e0c449164a2398a6297a50dc24723e9285e53f859914e5284e26981d926c217424e6c3cf07a6273496e4a0f879e0f4c505c4992dca4b1c2369020940f0f3c1e98ab693f756544fd92c708f2408244ed145113a4b1c23b902093f711c44fd4a03879e278c93f49ff8bf2181c6bc934a913b11bc244902e84bb2274ade825d12ba0b4c16f83db136127ee245902e91b30e141db88d903bd278e9fd83b703bd238640593d28fd70bd41a183410f562382279c3cf07aa0c54189854b1142288a12ed5bd1eae0f3c1e896d104ba435c279921f063241cc8e981590fd5265e2398fec8fd7051c4c044f387aa484c1e791f50da2147c51184f1824e455a12ed5bd1eae0f3c1e896d1132e08cc8fa8033240201641ea921303f6189c8e9825d2b8641cc3f583251aea2894278921f0a3e29aa278c3cf23ea189c1ea921314d6222418884f109e6208c6c591c28fd7007430089cf04620f6c1a687ea932f265c8e98259243527368208473260d26be37f87032c9628e24bfc3cf07a60f54963851f25f1256e8fa8471240d231632293c491430f3c1ea8769a8164b7485585212635168e18a8319033d159e4ef8d7514dd14be2c888a68a5b09fca0041df804e00740118015116a1da450d895b133a25fc4e681df140632d44f284e5037a06d40e189fb0a5e14b42db8a068a5f0f4c1ea85a28a5b1da450d8a130b1a22840ec85d111d223141ec852f11ce227c1e883d5141e278c0cb89af0202) (q (ReplayFast.packedGroup 6 0x1c8c53c816313be268c2e882f314ce163c0d28a6f135e2394478886106e2270c43c84f987b60d3c27c49c384d6271a4d7c5d303aa328c4c749a387a60f5439d87411ba229e24c6c98f194629bc1e783d111ae4d3452d8b77145d1c8e39183d526b1262e46b8a328e47525c391457b8c8a15ea4b8c3cf07a60f5496492fb0a42426a4b7c7030e0a1b4c51c48ff85be0f6a46dc51f20251c8e2e8872314e628f43e4896b09a6076447685d7137a23c41ed88791cd51c8e39188db073e077a476c4d303b24ba405c88eb1012234a46dc2f30fe6511c47288d111b64f944768cdd14ba0e1ca1948db85e61fcc2e883d107aa28d40d28a391aea236c4e847f38b1e1fca476c5d105e6292c0d284f111b70d3c1c395488e470bcc4768a4111b613042e887cb12de1c8ca3c48db8ba21f2c1798a630b2a279452a93e511b621e4735896e91db2904531859507b6270447689e514aa229c4c5896e91db0f6c4e0802306c2181c1418a410b2a0f3c00a84c1114e2954272896f14560f6405d80b92d5d1afe277967e8a5f131429745d192e21afc53d8a4309a60bcc532859b03b2174447588090172234c4e18cdd07b6295c16f95248b070f4c1ea858b1bba160a448c7c5071a511ca03956c8d7f290c46b8a5705e629941e783d30d7e13a451683d919de59cc53a46bf8d7e235c52b8971098e0f3c1e992c3089233bc53a46bf85e629941ec86bf14591e6e05c8a128e531a5c35546bb92ba134c50f42f385e616dc1e783d50df233d2246c4e513c912061e883d50e061202218d67b22c643441478fe085e70f3c1ea82f3024610c42d9854688630bcc3cd848d29c210c435d889119ba1ca4510895d11571f14b9488ed2d811ca64488cdd071a328c09186070e520b7c4b889652cca0d3c4a9821928820bd4b9f489182465384651889114ba1ca61c687c5079e0f441ea83bb286621cc43b858d123a224c2a692bb0da2130426491ed13ca295c3948a4c91230e344d882d1286616342c98c53144d1aee45e82f288630bcc3cd843103b622f2218c2f303ba263417981dd1502328c53787030f361f2424694e1145e048c35d88ab17ce175c1a788e911d625d44ef889110124e04038843110f6296c66e89c69157130426489e514b51aee179848d29c228bc6518a6f15021e6c1e783d10d761b444558eeb09822cc2455c2f303ba2a04091834f291e277a35dca8105e6048c2fc80230c0e0f3c00a83d307aa153435d868b11561c944ba80bb29ee02e481a8471204d22ae01183cf002a0f4c05d8920891b1e6c1798123079e0f542468a81134a1f2412e854700e216344ba82dd26c61aea246c79b091a17e40118607079e00541e980bb0d1627ec4cc448d91561f142468a750b260974038897114860b749b1448d85e6077447f848d03b62636ad381de91ff0d6442a448d8f8a0bcc09185f90046181c1e7801507a612344d780bb0d1627ea246c3cf07aa12342a5858d0da238fa45ed5cf03bd1e6e45e885485e70bcc47f879b14e622ae2d68c528f370bcc47f812714fe29ec4c685691482285c455879a931713044f2848e917b25bc3918a4114fe17e40118607079e00541e9868b0176443ca89479b917a1cf43cd87c30e56246c48886830ec51e6e1e883d50e061c143cd4989872a555a4bec09304b924562248f7a8e47030405f872291ff1afc461c25d003a0054049481d87a60f5440e456784fe17e430388fe89e30f441ea89d31aea2932179c2f309e11506038825c85e71b44179898f150207543e4856718a629e42a094610b2229222a0c8e9123a150445ec35b10a9159e3e481d50da217e430383cf07a6163435d946111d22474345854108fa27ec1ad818b077e077a2a0c7c907a20f543958d4109031c142b342f38a8222f4368858d04260bcc48a81db071a230c240943306160a7486f49158bf2008c30383db04fe23fe34582130bd5230e0ed838d21de120414e9432917b0f5408083cf0a8d15062a08127117a314c3e286d10046181c461859314ea262c0ea88ff06b60f6c0ef89bd07362c440b489f104d609fc83048ff87a20f54b108bf914d235d44ec48c38046181c8478395062a0e6c140904f03be41941429432917b314c3e286d10046181c1c5838d07b6077c13f8b1102d227c44be873d0b2607548329461052a225e92a88e690ab5a140ef45418046181c2a0821305e6413483e830b211a0e3414683db04fe418a427c7cd0f8e29fa417c1dd032e06ec0ab4823811e56f2391ca5519ba270236dc5b314951afe1e783d109d210ea35dc5b71491196e013801d00460054459460fa7a2077a2f8c2f305ca084c18e45eba0565b5486b447d8426008c30385f085e70b9410985f90046181c17985eb0d1611f42f8c195072a0a049a745eb8426008c303877d0f025a4c14084fba05645ba279c4f31fae0a6c8b544f3850a0a3c7f6447d8cb60bce3078213079e0bcc87b847d0be20c5c93f829923e911f61e783d3258e4b5c1ea92d30ad613cc1e892bd000e00743008ddf1446230c2a387f510aa29b44589151064a0d3c1ed823085e7084c0118607079e0f4c1ea847d220a444c88a846f01d61aec2b5941d09f6230c45e8855112e0bccafd83610502432223ec47d0be20c5c2f586bf255117ae1ea82990bd6146490945eb8532486223ec0070e3a0b9410986db062e) (ReplayFast.packedGroup 6 0x28f43e186d50e7a0a0c2778a391aea169c65189d11466196c1d4870506aa125ca5d428387aa4c6a0d6c19d034a0f4c1ea84f713d106760d6888d05e6067414184f90c1617e437e81ad098227940d285d1079e0f4c1ea83a709ee16e432c852d0daa119c9704283835a13044f2819d034a0bcc30580230c0e1f441418361074e50041dc819104fe1a64357961911410ee62608a0e874f27d426289ec86c306b426085e0850706b426085e1035a13044f2848f050613144b24283835a13044f2849f050606740d289f50ade25c429683112d250a0e0ce858d0b3616541d3849f14e506b60ce8481035a1204141819d034a1744179860b0bf20f3c1e983d506c21bf429685b909ee27e436a83b926024b34a1d85210322427a1b0c19d0506140429683cf07a60f541b092c5259a148c8488191203e160c1d0927a8b070f3c1e9829f23dd0d861e983d506c24c042959097032240b424592ff0f06481414f929486c30f3c1e9851f0a42427c0c8903506c21e0c906829f253d14b61e783d307aa4b2497d851f26151406141819d07a614044b88319062e441c94c82992411140614183cf07a61df43c08501259649ec1e783d3054247ba280c77d05060f4c1ea850125fe0f4c1ea8283091626748164501833a1df414183d30a42140484e848b133a3e6a280c7810efa0a0c1e983190a024a7488482a5032240ca280c28307a6122c0c88fb1054e403a240c28307a64bd41e783d309024b1c274819d07b206943f2801d002a13bc5128ca312f913c6179860b0bf21bf44bf848d87a64c1a141c28319de0a0c46b819d0ba20bcc30585f9079e123437e84f10daa5d14b0544f194f2112452d448da92e0a0a1d3c58d124d0a0e0ce8283035b16340d6849f09f10a0e1ea83a726b217440d283d507a60e9c27b819d05e6182c2fc86fd13f21b5414143a7874e27942728cdd033a06940118607091a27d451583d90a5a06742e882f30c1617e41e786fd0b72140453f448d874e0674179860b0bf2123437e85b9197d123666e80230c0e14b465a80bd034a13744ab43a7891a0694179856f09e227b452883a70b720e640ee81690046005408d80bb032d0e9e2e887c9033a0bcc30585f9079e160c37e8a5b0daa1cf41d392e08b0706944f6816907323102278c44912d611242e887c90b9e23ac40488ed017226f447f952489bb0974038879a891b069424684dd130e112440e44dd8ba212342b787c90b9e23a448e819d09ba160c224963d09e1160e2e8819d07a20f544ec8d7514d217c41ed89bd11da25aa2b7ca7308922952246c48d118513762e8854129b912061ea83d325f111f63a496aa88ab488446f920887231eac3c441ad8b361654539419d85e60e440d68a67034a27bc0b48399033a16342da8a6308aa0b7c4b3445585e606944f785d11ca20d3cb3789d487230bcc0d68a67034a27bc2e883db03be26ec1c9896711da4f4453141ad85e606944f781ad03c211540ef8391077d115617981ad11ae292c4b384c705c30304a8941ad85e606944f7875507aa0f4c27b85b905e606944f7839509b906960d281ad0d0606b40d282e105e611542e887c30e4617e40118607079e00541e9847d0d1602ec495447d8bf2181c240868b08f912066778a5f0b321cfc24094b511a224a4241860e890333bc52f844911ae1b6a22ac72305e606942e887c3035a0b84531859f0d06298c22a81df073613742dc85830f42519a22ac483280e511a1dcc3d32e8a4c321d3c59f08ce11c444b876486c353dca1d92cd08f2409a141c283197d0b860d681a50b42182c2fc82f30e461bf465f81ad034a174436a860b0bf20bcc39186fd05070e9c4e641ad8ba2069430585f905e61c8c37e83d107aa0a0c6778a35147a1b540d68d752caa28e20d6c2f3146a069414185d119de28f44e88705035a28e465185970f86196c1aa969f12362444b088854850729041dc8c53034a182c2fc82f30e461bf41b085d10046181c51a8a3d0fe61b5417083db050626d413591b487730f4c1ea82f30e4616e46e887a10ba2069451a8a4105c24fb40ef42e18e7e076c59741ad8d7e06b422a41a58e46292439183d107aa0ee46ba8a6f0ba20bcc53384f905c229e40d2856f09de29fc46a88cb2b7626321d3c19111410b8639182f314ce13e41e883d5077235d453785c11346174424083a707a633bc6e885bf14fe1eac52d87c9098a173c47488e511e2247447a88790d22271c1ed85f1131e54744d282e112e917c60ed87c906b6195a27cc58d18a6312a1dcc72305e6299c27c8a7f19de2924625872309f229fc6778a790ba20bcc53389df11ae296c52483b9070a12049f288d51196216435f8a6f1946263c2f8966c89f31c8c1798a670b9a13e42dc8cae89f317443e485bd07721c8c4d18481074e314c2df858d14b6292426285cf11ca23d434889c7070e0f6a1dcc72313be268c2e88481074e0ee46778c5314fe16342de87c9149216fc52d84c50b9e239447888f510f21a4427c89c68b7f1c8c52485d119de29fc66e89c711da25d21dcc72313be0bcc53385d114f226bc53f83b90b2a29221dcca7907721f2c1ed88d7138e292452d88a7098e25d21dcc3b9138e16fc34888d714b516fe0b185bf134612041d3893710d653921dcccdd07b6296c1a789c310de0ee40eb8974938723449f28a48935f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3467282e687ab07f49fd8a1905a207dc1e9950f13ed0f4e0fc81f719c90f4639d873d0e7e18d21e7c7dd2b6d0ee63ee87fa84db07e40fa826c876b167c4fe412189a604842ea43a7898e29120d6d7470bf606b2040c137010109be2418e4f04dd0df61d08c4086f71f1cb9442e983f207dc97541ad83e607dc0d642e794320e2c4f042718e7e166422494b484df25a40958954846b0e24b8241fd83fa07fe0fa81f7208507f60ff81fd135a09c4173894d03ae08d4b1889be846b26cc4a680b905ce5d1c138823505d209bc3c18feb0042182400984e909ce5ce42308e4884df5d1c13742e9929a5d1c13889b303fa26b40f981f7138a17eca8990390182139c4db42e783fa0b9c4d64271ae8e09c2173c2df129909c64d9826f04e226fc269894c84e308d42fd87830fa25312137c1f30f2508d60ff820dae8e07cc0fb820d046a3eac14490c2846b0a1414d8fcc841b07cc0fb958083ff07f44d68387071a26ac1d389c483fb07f471e899083fb08ccae78977076a006c0f98013073607f41be894c83fb0e6c1da81f503ee07f4893823522c907f60fe81ff12820dec4d583b50772269c1cd827104de0a141e783d105d20b9c10643d183f246f21e7c3b503ea44c21dcc1f903ea0d0c1a087a308a50ed61bd89ab07160e7c4e2437d812201cc79a437b83f207dc1c7837b036219041be43a98bf64d3a095c17502550e9e0fc81f7072e51121b8c76d0f1e1daa157c1630e820dc4157883b10cd0d4601e862306a10dfe1bf837b0cf638c2179c53d28a10a0635286a72e5909760da81bd0b6a0e640cd42138e1619420efc047012904ae0fc81f70ea60e0a061c0070386031c065815b01c6055a013cfe923de122c9054023828e3d5a00ec01d1ece109c941401d8842107c7b740158c460f8a003c007042608cc013812b0e3a0f3c1e890e3249a495c6d7926c800f001c00e80c30c0208bc10995ea800f328406185411326252c013812b0e3a008c1e7801507a20f4c179899f0426001c21d95550176216c4cc880b0982227405c89ff1f6a037414c9014833b02fc16980e08187332c09540278186009c1e783d12405030e061812b033a0f6c0ef8d83128e0b4c4bc419d825623640618023002a067416f80bb128e25840f29703140e084c4ff419d94ba3374013841b04ba04aa013c3a90186009c0ce898084bb13acba5419d92ba22f416f825d00e204ac0ce8a2b03ca5c0c09585f90046181c1e7801507a6287c05d89fb2d8e1cd20cec95d03ae06743e685d7050223ac510880919ba21ec4d840279046030c0958735004e00742fc80230c0e0f3c00a83d3116602ec1d343a9825600742fc80230c0e0f3c300801507a6084c6e287350e1e08bc05d96ed13320e9e4fd96c711390d863eb873085e732dc095428181821334a0196c08187030c0a280230c0e0a04179825d28460e9c1ed9543069a254c16f8360874f051412e9423074e077c09587db003a180410988bb21990e9e1798a5d06c3084c095871d079e0f44b5242f3828a08cc1ab942328aa0f6ca298f2c835b5af471541a590be20920a4c7ad0f11030e0d2801d0c0205241a680c306ae264c1ea83d309ee27640d682310426097a0d6c1450256007400a83d107a633744e98699021a06b465b854109d2275c4e7809313a20fdc48a41ad92a6276c0958d5f13a21fcc26e41a5834a05241ab894b02560bd41368219035906960958145034a0bd41368219284609720d2c1a5029204ac17a826d04121c3c8d082f3109e0d84b6088e5107e0e9c45589c6874f0b6415e436182561c3c8d0884f05ea09b410483b513824ebc53f82bd107e21bcb9442f382560a0e38787d90e6d06960a48357034a04ac17a81ad8c6606ec0118607072a09fc1bd41a5825633744cd821905ea09b2061c149069a030c09585f90c0e1a64ae688c90d15030e0d280c3017a04ac011860707a20f4c05f80c1137218cc17a81ac818702f465a894f018625920d6c1bb097e1eb4a5641a5935202fc4a9419d89aa1aea0a4c3db06c2008c3038566825717441d381a502560d6c1d4412b833a0bcc51a81a5035a5a4c17283a70506174409581a5035a1d240ce96ab13a104ae0ea87c90e0a04ac0a441a5833a06944f443a9835a0d8625081de85070a0c1b043a7850606742e882f3004e007401180151482123c45987f3194628e44b081d90ba623a40ce81a513d205a40d685d10e060bcc2478a3511961afcb3789d0850706b40ce81a5004600544f480bb1a5106b60ce8a49091e0a0c1d385d10daa1f0c0d685c30c1617e417986fd033a0f441ea873d2e5612341dc8f051252126c4b788f485070a0c1d38597091d0a0e1d482830c1617e417986fd074e174436a8f05091a06b41dc849b0f86170c0ce83d107aa1d9c49488f50e061c14369819d14710ee61e783d107aa11aa1d4c60b0bf20bcc37e83a70ba21b541dc4361833a2902141c73d091d06b61d385d106c20ea40ce8a41074e06b42e887c905061674240868f11ce2444b95848e89031204247c19d034a0f4c1ea89e909ee28f2240c5d1035a0e9c2ce868f11ce24443e4860b0bf20bcc37e873d0ece0ee610982a722350ea60ce898a874f06741798a34835b067417981ad14690d8636a8283833a29220d6c1ad09e20284260860b0bf20bcc37e819d0ba20f441e983d51492) (ReplayFast.packedGroup 6 0x3644018809107e21d4094c2bb0f2239aa06cc20d073628640fe826b128a0b9c05f838503d204a47c28a7d15ce21bc438883f106e0ae4136883501b20ab40188057069104a60fe84c104da234a050c1fd04d602fc0fb836b025216f405084e714f904a60fe83ab03f207d40d7812906520d044ee432983ea07dc1958329065a44921b5c1fd04d608341c2884510d20aec3cb94e4865708341c281fd075607e40fa81f706d6448c43481af065645ca1d3c75503e607dcba383a886d30e8410643498fde20a4999432f83fa2524105895085d31a5c27286b084df0794a90424d89a608d62cf94908257076406f4021841a0e84382812b049a08341ca826f03fa04ac12684c1004228044f582d9046a21bc430957f149e3e1452984d314610086095824d004a006c0108013098e22d44f381d70f8e0cba137c3a714b104ae3828959069225cc4b1824d098204ac0ed893112d904ae4ac87c7065e255409582e912d21e843d6826f0b1a164ca9f896c84df25643e383d3041a0e149a888711222571c137434992c60934260895f098a17844b6432f841a0e140fe83d304d63a3c9a842e785a607f2136c0b914890936106839b06921d9c1068385049a25b4b1b8958849b08340fe824d04da0b9c53e8a53073227cc13596f91d4a111c420961f10c655fc53842e7841a0e14b1b426d841a0e140fe8a0114320e644f0826b2df23a9422388412c3e218ca5b8a0c849b07f4173832f0b7a1f141268a0107a2272c348826c849b08341c281fd15ce524443b886f0b3e164c40588ad107e21ec51881fd03e607d4a8394c71d4a0af4afd889b0fea0934462432f841a0e140fe81f303ea28443e3970510ee202c43d824d065d0b9e106838503fa0b9c5088a530f8e5c1443b886f101620fc43d8501065f01c4b6289a085cf08341c2963703b208341c281fd14020b9c4f0812b141a5704a3288e511d620fc4048ea5052e5492173c1fd0d220f443e281d90b7a02fc1d581f903ea07dc173899504161404890912d06d20cba173c7c503b21d5438182e70ba91c0e0f981f511d62024b3e92de86931c141e9426d83fa0eac0fc81f5069209b45048a150e064fdc974476783e607dcba3949707511c161cd820c8a0f160c0aa41178a0e045c2a3467d80d63caa250c6a1033109fe059867d04fd126e06082df03ae02e4a74844901be1e44a888802844f2a8c1cf8b9b0b6a2f0c0ed87cd1762163426985d511d623c4404887905be02e473588d301be2e445bc80bd0d32089c16543c183ba4fac0cb43bd84125bdca0a4331819600a2164c1d92891089e3a483970412015411382c917361f543b5822f282a06e41e042c9844e0b24b37822f06622f143e786ef28c50b26113820900aa06f41de849b05910ef60b8822703821d2410480551bea0ef41178331282a1f3c5e243bd84ea08940dd839703ea58cc8d085670ba2361a198c7cb170a0d3c38282092d260b94198885710de2a8c0eb82df0779089e3a4820909422e6c1138bc50f965aacb498b8505ca1d9c1a7870516420cc40e9885710de0ef416f8aa2844f05a41cb87490f9e1bbc3c3801703ea56144169577044e17423b5c3972cde06c49e7476780c201a4a7c475387060734160947c8e830b7c54d47238f8e1a0c1c694ea8dd7016406b94051a1d198e0548661809a02ea323c7a70f4a082402a81cd266e04d42c18f810461179633185e50cc114c63239708800f001c29846c5800e1b1236dc00712711b560038aba8da7001c37546bf800e301a35dc0072ab9038e00380e28353001c0d4444d800e11322bfc0070afd05be003816e8b4b001c2d241ab800e06aa357c00725a91a86003951a8d1f001cb8f465b800e5c8a32cc0072e49043e003810e8caf001ca644653800e5b2a320c0071b0918d600394708c67001c75a4611800e3ac2307c0072cb5182e00389328c0f001c9844601800e39e22fdc0072b5917e600394e68227001c08945f1800e205a2eec0070d41174e00395368ba3001ca2f45c3800e510a2e0c007171116fe0038b168b4f001c49f45a1800e4e8a2cac00726b9160e003935a8adf001c9af4029800e00a22b3c0070c2115062a0828529e1150686382891f6514b600383b31f024ec2228c6b308a24474b9a450983f207d4a2044838386046c0ab42eb8bee120a11ac7c70469090612082ea8a0b2bfc7ce450185ae4de227cc7cd257513de32588e2875f1a641d744f18c365d7226ec1db0a09127e2e28652827304e42ee449b872e5b6224bd36b03f9116634d8458891f014cb8340a1814237ca246c007056a07f4a2b44838bfe1422240c7c51c5d11ae1ad927687b71354a3a43d58c921eea1dad44f27710b9e1da8a18841b0834235838709020f6c23581fd05ce28441ea8a1511da27f2173c2e70fa207f401086090bc2139c4fe84c108c22804b0f8a0d114e16543fd8a048843075c4018809107e21d448f8791084112061ed846b070e2562235c1f903ee0b9ca22895507b627840fe82d903e6279cba380b908a73f1c1468fa688430b641de43db873e0b9a1eac2e703f207cc377831c865f211442181af065e1e7a1e9c1fd05a20b4c4ac42e783fa0f4c13582e703ee17ec1ea919687a70f4c9fd81fd03e607dc4f082d10bf645ba1eac1f703e60b9c0fe826b21860a74340916e85cf0f549fd81f903ee)) (q (ReplayFast.packedGroup 6 0x2c64183832c8207071c3d381b90f6a0c341898102821307ac77e84f51ae207ac3da87a70e623bf40f98233048a090428b81ad1dee071c1d28147005e2d441d383ab1d1a0c1c1a28e53167a039c19381091baa203c21387e91cf50eae1c685b716e90e9e6b883a5028e00bc77e82330c2e24f4a8c8dd4874b3bf470981eb0466090428b8d390c2e0e9468d86b91aa50e961d28d171dfa37540f58d390c2e384c3da87a70e6207cc11982410a2e17242e582e5060e0f4c69086b7076e355463b8c83121e0fdc9b743a59dfa07ac69c86171c2635c411982410a2e0afc1e986b71aa50afe35c8327299a4e2c6aa4245838e06e40ad424183d6071c0dc81ef048231240a98d9905723c2c698802f1dfa185c27a8259127a2dac75e85231cc23b92120c1eb075507be0e581c70372070473341eb9dfa35c412083a71ae209040d68ef703d6226472d41eb9ae209041d282bf035a3bdc76c81eb126a3a620f5c1eb048a35c40a381ef005e01f43fe939b01d204121d2c41b091e3a7a15fcd71048206b41d28ef6848307ac0d68ef71db234c40e581c7037207047338ee504820afa1f8c82d0acd0f4e2e485c71a3639cc69543a7835a3bdc29e8e9e874b2264692436b8e4a12d21a4d37f117217b211fd3a910fa057407386b9299a188c9d4823f11060d54b07432d876e3a0a15cc1cb038e06e40e082b8865700f49e642e7803e145211fd3a9007a363a11dc23f0476369215cce671a62051c6cc421186b258720e9c8eb101204aa0d7cb050b3a2c4a0d6c58d05723ab410885c5035a0cac1c282b905ce3b1427685c7199e335c093839b072a31bc6238163035e0d245b141af874a17142e38ccf0e7a172c65d85c9199a071c2dd87b5025a074c0d7890b069a0d1461141af90e621dc465886d035e154c24e857286570ae42c681b903823ae215cc2b906550b9e15c82e686531be42a442e7842217140d685c7199e16340e381b903821ed42e5832b024e2c440cd819918de4ecc2a4830b0de633541a28c23069e33ec7314211865a06b43d387b50b8e0ca415c832b04224fb41b5835b074e1bcc1b042b98b1a06e40e082e705710eae3d387b50e5d0ca60d6858d037207042e383290372569c0d6858d0f721e9c0dc81c10b8e049c756819b06d60e14b8a956086530b5c19482b8865b06b42c681c10b8e0cb40e383ab24be0f463dc87a70b8a172c27586b0875716340e0949d038e0eac7bc83bd808223cc04a43ab8b1a0704a4e811d0b8e1ee40e387a70b923de46c483ff1c290ea6726822e874f56d466c436b98da164c63943699772164c5d94349838e06e40ab432f802e0252196c37d05ad0cae0d685c50b8e0b5c6678cd70b2e3312194ce75035a16343d787a70b8e172c77283290f0a3c2c72f851b1c163b3a194ce751dca171c2e5936706323a7c7048ecf1cda3c549d9934e85cf16343d787a70b8e172c1d081270f1639d472f8df71d3e3b947048ece85af0b5c2ce858f19a50b5e6648593198508462f78b6083e71e9c0dc8e6483df015c02c8dd4835b07bc2e585c7035a117476741ef83de11bc23b84690f721e9c35585c50b9607cc2758e9683e717142e58dd709d6358a0f7cda908de11dc0d6858d03de08440f984391ab2386416b804105cd07ce77e8d6d05ae07cc7078da504ae34320f9cefd1c26106c0f98d171b4a186c69d41f39dfa106c3dc81cb0f6a07cc6ea82090ca20b2c21995791a4a36b46f5861b056e4dda0f9c7bd0f721ebc3d387b507ea19441de81f31a4a343402694ff050a34420f9cefd1c2607cc32e8903105607a469e8dac83d30134a7f81e8842311dc6b681ef08de06b42c682d7042210e40208e1905cf36b4a7f82851bd508460f7846f042209b216bc1b903823124316868b05730e840cd426d9d7a10cc74f4211802606b42c687af0f4e0fd4220862b2a72159c753868a83d3389c6fe82851b7d06b60f481ad03df11a476f41ad835a19c476741e9835a19c476784771ada06b43398dfd1c4e06b40f48dd70bea3d2ca9c8433009a3af43028d310b8e17246c485151dca016405d809b0b8e17246c48515079616340f781271b3107ce30b861b1b9107be0f78efd020200bc07485490fde5bdc418821083d311bc0d686731bd6386471081e900960a146d641e988de06b43398deb03de38640e594770bfa181430485d10b8a17242e3841b1b1202ec28a80171d3215ac0f48eaf2dee0adc600859f180507a61e58efd1c2617f433286170d6e208440f88fb118219742328233049608fc6b8822d216d06b63d385f50c1218142bf4161a9122c1a0afd67104325a3410182050272177435d4129a7ca131446888e50ec9044e18a83f0821b1bc4371856681b30434b4385c280e7244c04b4021818e032c089401b860a0c2c72a4013841a0e6c0098129004208341ca81fd03ea27844bd850905aa2722009c02101b20da4119801b002605140398091035904a601081fd01b20b5c0f981f503ee09ac89090bf046e458a06cc0d9041a07f4135839512a903660108233092e006c0f981f503ee004c89090bf065e08e428480911e8d008610683a700420e844b94021841a0e8401040a184d602fc4228877025100861d3820d0042075c1cd8a1880430e9c1068021072a27da010c3a705ce07f405f8021041a09ac050816102c6057c53b839b1432) (q (ReplayFast.packedGroup 6 0xecc106807b0d160eac3268567074e5a4a03dc6290ea60a6430480a729da09243c740318ea6182405385ef0ce60a6415a82e30062198434594ff0c2618a40208f431ed6027403d914726ee3d9a04ecf6f22965d54951407ba9fe01047b5878a806317bc17187530c1219cc14c868b0c2618a431582470e8a3dac3c88f6f25064a8c95b803101ae01ecb028569180a11ec95895ff254e147c35b83e3013a21f400483f880f73dbc01892a325064a6c125846700f64a3a3c8c2e30ce61a2c31586990d621d147b586290fba1f5ca77879124fa3d9c94380d7088a2bbc5698aed15e22b943928a3e8f230b8c339868b0c561d147b582470c521e3ea7f878b80921d9a3c2c1dd26e51e065308a9c8497291c22296e2848f091c12592408d931a243e882810ede1b223bcc62b0d151d063a08b928edb3db421692aa8493092c1248f6e8ed71dd41fb4767aa6a29aa3b0c04d29fd095e2f985fd0bfe001c178405780ae18fc12b80330c321d82375c6170dd51d9656a82d11569154631f86190aa20f823b0d3770cba0b4ca024753850a0a648c945ef8bde099c31045ef8bde18243a2c04129fd1ce6392901c85ff38c405385fd05fe09ea399cbdf16560d6c5fa471f8e3e0b7c1688ab28bdf1ccc2f790ee8e6717bc14291928e0b0434a9147038fae4fc466586df847208c22f7c287053217bc86446c587fe02ea312c2390ba117be312867304fa55dc05793e1041a188436281a30bde1f443a4868904be0ae4364c2390acd1b16106867d9b8a1cd4314865a860308343d683e70b860c0474245efa7f618943399579053e17bc1db82992bd23edc39285ab1f75189e150911885ff0834014823102da0bfc1bf462585420a6488c4621a7f65a222f7c5ef05320a1c150829f2182439cabc8fa88c1359dc40c45f18d4207322f7d0e1050a0a7414d9179248655e47fd45ed8eb61d848f545e98bd23ee430a8fb68bd3186c31090448bcf004c2e945e1a7f60624ad345d38b064f9a2e5cac715de0d3c56945c9816207322e3c0b50051165e2cb95ee8b8b31dc1a68c268b831894a0b45bd98c60d3c60d45bb816202b41e84541a97a02dc2a090d5051e45a22cec4d516050d26226858881d303a401a83491019165ea4d8e728af31c946aa8255121e4db42f2455d8aba54b2298c14f02a214c40bb826c8aef0d341ad8c248ae747fcb738f5488430814345420b8696082c2104565870e58da2a9c3b1026a0732087c3b3026e0774087937302a6022435045358222047c246427384e605c4a7a93868a63004c1ff85f88a5b15642bb857903de1274255452183ca2c32287c06900ca0732128c6170a56334203ec42d04a229aa02cc05904b2109c0a3802f00f912d630b84b48a1301142b645018ee61a2a27ac0af039913b6387873089b73fc47f2842d083e3c7cb738fe6898710dc2b244a3ad6a3cea016c02d0ea51276016867c892f00b4a994495805a14c2140c02d0501123e016852c819f00b40674485805a17a2077c02d01dd11de0168a2888db00b43bc4465805a1b12076c02d01d910f60168982884b00b4287441d805a5cea087c02d021d0ffe01684c287fb00b436443f7805a5cb21fac02d1e510f7e016948687a700b4ba643d1805a4eaa1d5c02d0e710e9e0169502874b00b4abd4373805a562a196c02d0be103de01680f6865700b42e942b9805a5412136c02d27d1091601693dc848300b43a2423b805a170211cc02d282907ce016893a83df00b43df41cd805a07320e5cf0f25a23cc20e3c7c32ba907060ee8f5d02ad06e601686c92a5106b63e886ef10361eac385868f0f0d01ee212849500b201ec26d41099f82096c791410386e60bd46f8402d8482376c6d481ad0466040c0e390bb1dfa06b411d81b90982042401e8efd03963a1c43e937d1c2607046ea802d092a0ff4004832a838f06b411981ef038e36ca0f7d0bb0205071e77e81b90982042401e81cb1d0e21fc9b68e13038235ec70e41ad838e0704084803d03960f7c9d48521035a3bdc7858ed91dc9072e08481b908fe07ba0e3c87f26da07040848efd1c26186432e41c1821206e408185c90b96106c20e8e5d1d7906e60dc841b1c6906e608481030396071c0dc81c11c6a3b7c21b8ebd1dfa384c30c82391dca090479985210bce21f443f936526da07ccb7b8e6704864fcc1aa88c483e707cc7854241835a3bdc6cc86df032235b20f9c1090a3e179c443881503e508e671a81031dbe3bf421b8ebd021206b477b8ed90a6a3b147858d991c8e14ac2f387f1110d07ce084803d274d07a65808cbd15f2133466a41099d3e39dc08180470872128a081c3d103e608e474f8edf021234c40818dbf03d235b41208ecf1e2a39b49a7424181a609040d68ef70b9622645798f0b092a18943f68dd483d30f440f982391d3e040c0f44241835a3bdc1208d6d009a0654a7f8e83051a37f2120c5c70b9612142368f031cbe3b3a11ccedf021234c40818dbf07ae189c21e83f51baa08e43f68c0501a607be0f78d6c83e70f440848d31020636fc0f98efd0c4e384c76a41f384da3bf41288d3d0c3634d20f7c5c70b96119c72041eb8c361fe2084cd310b92172c20d8e8b1df9040e0f78109048a07ac3d387b50e6607cc08182b883e71ed43d381eb0e6634c40848245038e1e9c0dc87b51cca389c48b8253068a) (ReplayFast.packedGroup 6 0xb0410d80d70406086427b93fb04b608341f885a503ba2a1c16f844901a24052224c1f116a626141c58ada87e3095c03f801d09ee4fec18c811b150e0b7c14c83c78e721db20f8c2a1053e3e840a38f2680ff007412d825704120154106862d07e201fc34387d1035a0bc4174829d03461b240f8819f063e1dc41d3862483e3049cab141098bde2a1a03fc1f100fe095c00e93fb07e2096c3c7847b02120a2422483c6821300749fd8257041204242768f9680ff07c400e83f10f1e01fc144919280ff095c00e83f127f60c343c7847b022a049c18c81f10836406480e8ff70e4601fc35c8d8d0d4e15e42078731126a1c24806940d11b507c600e93fb07e2096c12b8287053e07c418c878f08f63e4478e81470782155a0f8c29f050e00749fd83f104b6095c0f8878f08f63e4478e84ed828e0f1e2c0855683e30a7c143801d27f60fc4316823304ae106c106812702360c342ab878f08f63f647e48fdd03e21ae41e387251b1a1f5c27643c7850e0a7c7ec8fdd0c2e584c7e883c7079218f4b138d8d11f61f5c39888210cca196a3c7c62d04e50fc600e862d04b6095c1048055041a08743b386db0d321e3c17187d10b421dac2728789146e16dc49a83f08f1f095c00e821d041a18b43b38e890db51e2e60a835516a51db661f838b191d1d9e10681bd036a19640cb47658d32082402a820d0d0e0b8c3e88247063e0e9c2b3864d044a0eac21e47538fa21b8635583e7034619062e186e12a45034615180d11ee10c0610687d10c821aaa139d5770ce609f400b80af0d160c04343957704fa005c05783ab2cde1934118425d85320a84082c29f207d035e139825d0c1d01fe106801d040a03649fd8d8d0466095c104841b0212404439180d706320c3c7cb8ff7028e00bc073807f0ffa4e6c082473985420a7c45744f789ee0a8414f90088e471ce480c447b88f60a1c14f8fca84bb05b412e4257803a012c12b86afa76a0f9c9fd80bb1f025a2212bc6b704ae007412d804b27f602eca7f856901524d24391893529c2049c2ab86af08920a2c95647238e461d06956828b231611c48c74723850e0a848d846b78aaa0072342c14721510efe0a3868484af007412d85552af25a1412b893529c2049c2ab86af247e0efc7b646af850e460c7a6814720c5095e00e862d0aaa095c27286a7053a096c2204627950e0d6c1aa85ef85a62f4a2e0c20900aa0e9c19d80ef0acd0a7610480552c26193ca2d93a5277e1c64077963a84af00742aa9685009602ec00b95790c5a02dc10680d904ae0bc46c6823108b217042f78287003a24d4a70855704b648fc14e8f6c8bdf096c2f784428c1346048bf8469230917bea2d864302c1170600e825b088915a63b282df05a62f822aac04b041a09d425d44f79ff60a8c92144efa3260a2480a44a3a0360a8ca80447b9ff60a248bc44499e92051c83043f1a8b611021f1c71902820ffc2fd43bf828e423214ec1470886516c846830d277d0a6680a82a3255909d61f3826183465a1c2ee425d84ea0946106820507e105863ca91830e4a46ca0aacae505be316a018c0190d5d00762b481550c1200742f78dd700625564aba963f02c24fec27580bb20864e4c006804904c2243403d825d2b42393420a4161806205543048dd7003a17bc13081610d3253bc03d4031803a00c48774227837a06d40cd4031803a0a1c8648609006217bc34c820d076619cc1238f810176012419140318c1217bc1f1801d02aa18246eb81610bde1a6435887dd0f423e04a77820d006202ec12b800d0056012411395830a0a201c87a8f39221a43f482586730c325b5c14c82510c524442113cdd7082e5b8ca718a472a12581436e8afd221643dc79d904d2236035c2958ae882c3599c0b08f37085e43e20b0c42908563cf20aac6090bde1a647c086610ad2058423d841b003a055479a90eb216a015c87841558b8208342f783b3003a1a640b09559272606d41df86092c36410c486847b1e5a09843538d89037a0ae47c080bb0092066c11381c3053a0b7c0aa84a31631089e2e883ab2c3e16dc38a8477044e13bc16f8a61172e2e742248b9889df2a8454f8aa5153a11262778449220505862f7860902c2101602686990975073e0c5817f039905862b4801d21de11ec14384410bde00740b082c12191058623d85c10c1217bc34c8f8101760124272945b080a193cb0d86a709d24fec0068d89003a0ecc10694770ce6243412381692e3a0ae42e881cf2936153c0b0851305be1da463d8c7f18d6167c88a41cf82d2062c0e684f70ab61fdc2aa416182d2066ca4d854f039e144c3b493a502c22c1456c8af516162a1c2cf87228b8311ec2224569803a189c877447b8c1217bc1f1c6991f0253b2196c04306450a76555838d15310a66171868a803b0a7414c801d25590926122818300d20cb204ec143039901ee3a0803185b60b74569401d8ea618240538673053217bc15a803129da0924330807b272653fc0de81b50092066c1fc801d228e4a0c7b3928721163afc5ed85c0803b19cc9c981bd036a066c1fc955905320f8c20d801d09d602742da8e4d05f90fe631496c687c70a64124876684974a4c392923680f70a6403d927e848f18a4364868a80f71d4c14c8609014e53b43b6807a813b4a3c2168f6880f71d4c30480310d4e24342f786990ce6)))) (q (q (ReplayFast.packedGroup 6 0xf442ff8305063e1b4493f888b08524a82251c0d72d0a002c38f8dd700fe24b20aac01702a9124e44796e12546107c94542ffa32a462c20f918c80ff035c00e8203040a08349fd807f0602124ca84857f0f4253fcac4407f8016007410282ff2732035c9fd80b7040655e435286a70176362405280a300fe53ec08d81dd0c0e154c1db84930efa0c7c691843c892718841e582d1070e2aba1dbc7392802393203fc07f04c90bfe356828701ae0074102800b041a375cabc93fb0e3e0bfc06c83b703461ac43d087d12b12182217fd17b230e10a48c0407f81ae007410182050016096c03f82610d5a4e648189613092638ec03695d70e32184417f86ab0f4219fa1e3c2052c2638ecb71806d277e1c64308869b10020bdc307426181ae002c9fd871e80ff082402a801d04b60a1c06b8203040a002c1068dd72af2590c9fd871f2c8e584c71d864f2dc601b41f193bf0d2e06d42e086a700fd05561048055040a055407781ef04af1a2c3a1856682ab082402a860f04620cfc1ff40d7803a0814005820d04c2095c06b95590d5a2dbc35540d784ae083400e820504c2002c12d821d04361adc99882c101ae4ff41e3845b0966199400584a309ee05522dac4b309ef11241519019085a4032224d2b5085a4a121e3c01d04ae1adc99882c1043a086c06b84f70432096c106820504c20edcae6830108b60f1c18c83c10891155621684b3204909e63428f8a84af09e4106801d040a098416582c7037a113c10186bb05f619cc12b4279803a155413c876728ed15e654382df0cd22d1213cc01d043a0834102867304f20f263eb810d0587196c3984279841a0074102821d05821b6c10d80d727fa19cc005826107660bc435382810d1616843c48a371c7612fc2da84ea80ff20ccb718ec880af4e44803400b858609e400e800b27aa5a2402b8579008a081c1f3845a80af0b0c13c801d00164f5403f841b281242ec0078056858701fc15b82798016007402586ae835b0a2c8ca400b80160074101820527f601fc13281ad079209e499886ad04fe10e4391427980fe4fec00e82050406002c1e481ad04f21a94312830f058613ba13cd3fb00fe099400e82050406002c1e481ad041a021c35080d90346363435880010f46194413c84ee87930834130820d0792045435d41ad80160a8414f81ad207d15eeb0395cc835b4fec03f82650af618f414f8287003a080c10680870d42002c10286a50e820edc3ca8d8d035a1cd49f881130c111e567eb903d089e0b0c3928379022641023a0c29f0016401231ed3fb00fe09942bd829f050e0074101820d010e1a8400582050d5a03640d18d8d0d6200043d187d10ca209e47e58739076e182631083ca84f355dc13c844e8af701fc00582b78ece4e4a0b0ce310cf61e52005c01d04064fec03f82650016058415b86ad087202ec2b494ff01521d0215bc07f04ca4fec0b0800b0c7a007410182332c8655e405d809b0c1210dc21c80d10c4a0c3c0f6d08d229249fc8c9922b251a07b401e82b701ce016c2bd462588ce1cd46c6460982c24fec03f8265003a023c005820d040a03646c68467061e042491f4467ac1248fa005c01d04060a1c150800b29fe46c20b0c01d040601fcb15400b850e0074101820d00fe099404780b7040a4fecb21963f2af2002c21c80d90ad236340b0830f2be60424304400ba7f601fc132801d0406083404386a12c7e55e40479643050e18f4102823308361894187837f017615a404d8467086e1e5c3be862100160edc1e5cacd07162b8a005d187224a45cc8bf917b20be45f431f81ed01ce0f2c01e861900b6002c6be4797a346466c23791ac88cf04248bf917b08ce4602312c07f04ca58fcabc93fb050e02dc312463d824e007449a863d022a064400e93fb00fe083413280870352183caba856924fe4a5c23792a88c7b045400e830d063201fc14382a10c7a106c13280870c1e029c8dc9177236e44ac8c484b58e4a12d231ec287022a007418c80b727f601fc13280870c1e55d405386258e6a05846c64057aaee015a236c0ef08da1a2a310c2df05a62f641c58bee8793083416586bb036a03ea02bc625079207c431e8289232a015c8c5457980fe106c31086650af218f415192b500ae4a1213cc27904a11e5630795ab04f51e4e8ca828b25691e467b8828b1e911e3e956828b23251d468c5828b25091ce61c0875104a11c8e25185688ccb3dc41518f228c7b406402b900c8c4b0a1c14f8fbd1fb23c7402b8fce8c430a8414f8f27208a3f1402b90248af33f04151914c89db029c1bf827a88f70a7c7eb41098aae03640d18d8d0d620d6c1aa87a3068604221f8c0b11c090f2689382891f810b0e3399577089e02bc12bce2d0d1507c67a482891e4503461e483cb251101fe03f862104ae0344998807f003a08349fd84f70d5a51bc27287d70d660b0c0f88045078601840ee85a483e34fec27b801d27aa0f047b184a305420a7c1db81f1208a095458c42c3a7aa046c4fd8f6281a3007403f82570c5a50243b3800d001e0044027819f28ee03443b28e950f560ea40b496a881a3082402a869928ee11b4708407f84ae007412d807f01a24fec27b82c30782155c0f8829885874fec2b4933104fe13dc00e8319024e24d446e8d8d0e72128a068c07f041a1d4c03f825726620b0cae6801d043a) (q (ReplayFast.packedGroup 6 0x1cfc3124279832a09e2247c50b0b710f4613a919886d70e5400543098cde1d342b340af815e0e8400542798bbe13aa018c00d0061040e51b87150acd02beb428279015e096caac82050206023c7088b7c86032c2c56c8b07095e469a17ecae315ba519456f4103801609e4057804504b60ad40fe86990d76006404994ff08360c5418381030d5a10e41b582a3265649bc993915b096a48c2081c6af015f002c34c8279015e020c044825f05820bf4081934a85fb0ad40fe8189091d02be08180af04f2002c9a583b305933dd40be818904d9040e005807f2ce209e434c83b30592020c12f821d05820f4470885f70c52040a164c00b015e09e4339868b0c52097c10d8300815f02bc13c808d29fe4d2a124cae315ba2b7c39e8624815f02bc00596711c2217dc3148321072a0bf20c2c78b191d05e62038650815f0ecc13c825f0582092410c8209001601fc33986990c42023c0438385072a4ff40c28115024e064c05781cd081e05e42ad868b0b1e17dc21d85130982529431d873b150e0b7c44e8c6b18e22d1c1648c6e82f3002c1d9825f043209e404382c1011e1a6418b8395015e103c0c9812727fa0c24124807f0ce61614345858f02f115562668c6882f31884047841b046618ec54382df0aaa22740bc4555913a32b416b8c6e84f3099c13c839f0d32155422d427980160e84005826704f20c4c0ac44f783b25a0a257c69b15b1113e27b844f201614ac257469b96120d3c56445558c5a384213cc267040a1a6c3eb82b503fa002c133815f062a080c18986b729fe1574543827905be0a8c3048b530d062d1a227c4f70aaa402c25782a30c46113a082cc11020a322a35bc2670d5f0814708469b9c2251ba342c441088a1394a2d467995be2b1457095af151119963b0934a8b1f18ac70841af835e163c2c98b0a8c4b189431ec1d5151104a62cf812885930b24ad78c148c4b2b5c56f8ad52d9e2b8a310c7dd09d21ac213ac2b503fa096c13a82c68c271b4ca91428b8aba09e4151828b1fad113e92c92511eca113c939455589ee402c7fe852b0aa90dae81090051f8641047fc903d0e5a0daa13cc7350e4209e44c246098fc23c92257cf5f248a49449278ffd005e12ba2fac44d2d85015e02b82a32c5916d602594fe8aff03dca0645778626153a2aed005054649ba277c57709dd15567fe90071e423ffc396844e89ef3e54151908689df0d5460544ed89da419c1448f9e89db2a1439282891f45133e295852925ad12ee8c182892009128e7ca828920bd124e45b8ed30e4a42ba242c7170e26159a23dc44d02de1622227ce711021050e6c480bb02860ffa224c67903dd0ede18b873486eb17d46db4301a9f6024c74a80432c990bfe0ee848482070c8408182fd860a007c74a42b7a73a0a6c81e9029084640da150d7430536445c87b841f21fd0a7e20d944f2dc659a214cc44f058d0a1e339856684e7007c0a1425da1960a247db41798c2618ec0bc911b21ee445c86f86b9099d06b62798fb5051243220bcc29b14d64082057c3a5030a05e404e407f86ea02bc74a401d8ee61dec0f7400b835a097400581ad003a01fc9da83e703e3116cb4441b1a7aa40c2005c1ad003a01fc9ea800b041a06c4143955904e651bc9c987df00f640c417e85f3276a07c2143c1b1035a007403f93d500161ec4a3787df0d6e199427b807a84971a6412541b1835a002c0d88b8684e7011410383e70d7607b600c80948363002c00e87b1035a51bc3ef8699003a01fc9ea81b103da092e02584ba836301fc005807a835b007403f9409001e42eca1793d5049609ccabb81b1050e0a7c0d64273803a01fca1782b7003a01fca04804f002218b4a17876504e61d9c339947684e70074130c62d0d15092e03f800b27f601ea0f8c4f70cc907b6150829f204a3c9c2169044820b0d545a740d7836a070c29a8152813701ac2ae407f813601fc14c809b054201fc082409b80fe026c277807f050e11ec04dc07f01ae55dc057809b001653ec9f080ab07a205860ee819681a32f5c1a68b2c813701fc06b800b003a026c9fd871f0496002c0f6871e813701fc13082730136002c00e81f101a210b4259816084e7098403f801d0406002c143829f01363c747ec842d2e723f3a04dc0d701360072125c5b50cc907b600e82a1053e3c9c2aa9044836307c4068842d02c106b678e8fcf085a3f620b0d00d0512462a068d0190512465204dc20504e6099203fc0d7003a080c102800b041a01fc04d80d12d0a1c7c9cc8161036206ec0de80a50d420dcc031827b03d9058604d80d7003a0344176807f035a09b43c780a702c106b60ee800b003a081404d80d701a25a149cc871f00fe3dd4031818b035a07b63c9875105fe107c1459290835b03440058f7500c6035c00e96850aae53ec102809b27320c0438f825b00fe547c13d84ed2b9a1fac1878d8d03da06b491a8725250d07b692092b525624adc1ad875b0f1506b620f824a81a3026c03f80d7003a080c102800b2d0a1c7c9cc94ff0f221d44224842d0359026e03f80d7003a080c1028233001607ec6eb95792c865a1438f84a304b6124c35286a70176362404d8017014a028ca7d83b702360774303855302ae071421e846d0aba03440f644939bae124c03182cf29da024c358801f014a028c40087a30f421ea420a94b10702) (ReplayFast.packedGroup 6 0x8946c6800b070a155c87d95af0bde19e214fc29f04d200b401781a308b61ab42b484e50d561f741128d8d2d121e8c14581fb0982002c1c2969d072a52fc2ab90fb2bbe12bc47382d3017220dc1588bee853f002c145802f0346116c016968904f216d42b481590aba155c54380b90c110a2e017801305161f5c35f86ab0d2604343eb802f053b548c355428b805a00bc0d1845b04ce5a22139c01704e500be016802f2d1501fe867807f0e4a10c213ac495082e1c442e8402fad0a00ba12ed613277e38ea0aac37704f903661fe940c80ff0974142829b1fb100be00583a104ce080c132802d00fe1c7cb9c9031005e584a062c59d09aa2bac264859311222b5a03fc2670c5a002c18a826504f2031401680d90d4e1394708829d088224d46af94e11b1a155c03f84bb06da051c87640d984ce080c316800b04ca5a74009802d01b2068c35887a30842110c03696130bf64efc22c945a818b002c1338315018a548c0d140c580160e84133804b04ca004c01680c50e3e375c0aa83c71d91031600583a104ce012c1328013005a03140aac6a71b12393405d818902a90316016801300165a74132826700960314221422596f60b7cb4a41b18ad2002c1c284d317f60b4425740c580da584c9df945b09ca0ba440087a30bf5026681e8725208101fe27684a280f7127420b4057882a40c2017c00b2d3a09949df821f0442105c818402d805e00b402b9477018a01ec85d94ed035901ee02b9477018a070c0da9043005a002ca768fa50fce0f0a016c02d00ae513c017869900fe01ec0f384eb29dd01fe02b944f005a410cb71802f0362015c821944f005a5b8c14f8405076a0a6c144825d04ea109c797402d80ae00b426f9476805b015ca3b807f058200bc34c862100ae00b4a3787d105161ab42bc8683289e0262016c05728ee01fc0058225005a0b060da85352701089634c82b503fa0ecc06bc6870fa21a243b980af890a07ba016c68100ae51dc0e181b5037a01fc82182250d321884a27802f0766026435887a109ee0bd40164099801613041ca800b070a12d4285407f80fe015c06b947680ff015c03f80af013108ee1d982c7270e01941e840af856a07f49a081b5058a4e1c324869d0e090266005802f00ae01fc0d182c7270e01941ce83a908b501fe02b802f0016410ca3b8065045e17cc2fe807f0fae02bc280946e80ff015c017904328ee0194117864d0bfe17cc9a986990c42106ca2782b503fa002c1c2891706d601fc32c809908624f5418a83a9096a113a04cc02f0d32188402b944f276a4b44247407f80ae410c15a81fd0766002c3a98773047500c600b803080af015c1cd800a80af01fc15a81fd06ea015c04c82dd0582018416d81dd0aa61a84022934a85bb1a6400582cb036a070c3f3934a85b7015c1ba807f28324d2a04cc05706ea01fca3787d70f461a6401780992a8a01fc1ba805707864d2a04cc6990766002c48b902328320114a6d82cb036a125a02bc05700fe51bc3d186992a8a00bc2bc805700fe0dd435683b300160b0431293d505ba01ec04c96011c760b6c49542dd805e18949ea82c100fe15e402b83750d5a0ecc00584e508821acc495945b05b705040c68372813300bc04c405786ea01fca3787d70d3200bc02b8585005e18949ea93530d3640c403d428b85160b6c16e8ae28d3700bc9a9862527aa1102312c07f06ea4d2a2c2c0d70595015e356891720464f5402b807b09ca1acc490857997761e021bac00b014e00bca768375032a01fca3787d10fba00bc968828b109a1e04341859f26450dd69da839506e90dce1b981cd27fa06044954513a7aa4d2a04cc09926964f54ba1409985360a8c81893d51b36561c04c40af8d320ad40fe83b30fae196c0f7407f801619cc017807f072e1dec3b98e95002e0ad40fe83b30d321a24057973e80ff002c1cd8e4d001601fc0178513072a077474a80c50aa65cf2289c6730d1618b4005858f0d0200bc1c28395121a5cfc27b84c10a26142c16d82dd159a2a245718ad515be1cfc0ea8a1c8a17142c1454513805e13a4273807b2dc60a82285c00b070a213428582df09ba2a74acb8a968a172e5454c8b8d0b3e0764ad844f78d3200bc00583850d62538c3eb87dd091e12d616d82dd095d123e00583850516213419a848f05be2a0c87d8880891f2e5454c8b8d09ee2e5a1e8c239045d0a2e5d182df155502be0f78239090a08ba017c0af28ee06d4ad3802e84eb3ebc14490c4805f02bca3b944f005e1ab4a3787dd04ea467406b4275805e02bca3b80c507a20ad40fe80af28ee002c0178659018a09d4101831501760a2a13ac02f015e40aa017c0af28ee00bc821806503860ad40fe8464805f02bc821802f04ea51dc03280c5091e3dd40d6448f811a02ec0d6402f80160e8401743b5acc20a1412e96391e3509e61898266805f002c057947701ae410c10c81b5289e0ad40fe865904ce0c541da96e30e6a00bc3ee938304f212cc25d90310af100be057944f20865b8c10c823309d61cd4549857921063d84936925724e2498401786ea876b02bca3b81bd056a07f400586592d3a070c8218065018a099c30780ff062a080c10c821d036a1a641d986210e6a0ed435383fd084202ec0778199091e1c6a1dac6990c4211142218405076a0664247c503091d12be5718adf159a))) (q (ReplayFast.packedGroup 6 0xf861da920e879355dc11243c7976e2c745c094dd17690b565f88ba505aa305a1dad20708d24862035c06b026e10621d4c3e108fe1382148c29105523f621cec40900510e6e1ae835718c90e4e33d827c870746a45a742a7a392434415391d8821b1f5c35f95990d561cc4349810c853b142414e43779f6e0a5c8654375976a58dc5ca437397162e8c1a78bd086db5c2c5bf436b80020d868b191d9052a4722180c30706890bf67f091d905564722176c7e300025adc9fc42df85a6479216ec79d186e0e2c63942db844202ba169c2d318ce0e2c61a42d3871a0e1c62242d18002480a164c41f1fcd0b1e90e82a721ad097612e8b5b16660d3c5a242c3800243441469162856f000486a828d22d10ac6000908105620a9414990be8563000422942a3a43610a48fa42a18d960c72057c6870d121684057429f80021d648698fe3055247a214dc7730cde1a2a094cc5d18ce318c62d8c3502523182145c49923e90a26839921b226a487c15f91c2850b1f4434481aa84bb19a41a6835b1839092610480550462212436f422580025a62107d1671fca0a5c8fd41f18002199a0eac00122c6476414b8fe083631a345ab41af9a0e06bc59a8b46835f13bc36c4155890a0d120a1c1c30cd5036e55480751751031633f85668133140c2b0402f813e07ba016c0a9097d002e2379304800300bc0058001005a28ea005c02f01320104062800b29fe17aa005c02d001600bc0008099018a0bb416495cf00820c5446e81a30d561f74112825b0f4652c43d08d8d00261d4c3568083098205f40ca8d89017614c42b484b3031219540d480a326e6162421282c7035d031600583a1005e02640058001005a03146eb80db008205f405d8e4d0312028c2a98aac81b702dc164818f041d0316005802d005e000404c80db03460104b2181950d0205f418a83130c5a178438f8d8d2c1a0b242f380a30286524ca9f88010b120894062931282870b240ca817d0d4e3934a4487852bfa075206dc6390299026600980990fa21b8404c87d100260004017802d00161dfc34487730d0e57b40a181550586068c0d882a10e3e0e4c06d41438132002c3bf802d0c720e741cb8d8d29e6050a0d8c063035b1f4413a81ee829b097c03081b0813300b4005814d26960c5431c855d0346116c04c8d8c829b027c0098001005e00b400581f1035a09fc0a695770ce653ec05595cf0e3e19f40d18249056e20ccb71825e849300b400095cf0e3e00bc35396df03de0a8447b8495155907c6016800b062a18e431681a303e253bc12441f1801600bc31c81a30c5a096c000825d2b9e569c0f381f084bb002c31c862d062a00b4124cd8d1c22050e1b68143097507c603981b500c6075634584eb0ce212fa0aad3e102a906c612f81719b8a1edc381415582aa0a146dd41559b460a6c6a140998e420a8c04c414d8cf605520a1c725235e0a2481e40dba9e606b2000c0db0002004c12e40db800200b40d181f10346000406d81098fa21aaa06dc02f011e068c000802d00160e1435686ab08b61884260843909ca1e846c68557044a43ec2b480db13f65a44b2c934b04fe1c9418a836c81b700b42b48225098200bc0058385032a53b41ca80a9095e52941634001805a000406d839f2d11036e06d800b00021dfc00986890d0e196c1b040db805e023c0058001073a068c00580010ee61dec009802d01b61a24343829f0203027c05740db8346002c00087730efe1e0c3bd8013005e01c401683851b1a155c34486870c421ac411284c108721f24aef94dd21f6053404f88e9020207bc48e854f0dfe121439584cf181d01fe0c4814280030004017802d00163934b45808719960a2a000d6850002139401784c103461884016800b070a5a246c682250ad2023c043855721f6577c475880900fe036c31683150842384433784bb06da05c439284af017240f206dc1a30c42000426084e5005e00b4b44808f00160e146c682250aae43ecaef88eb101201fc0d68673072a09f203fc02d044a155c0ea802f00e2002c1c280b7072a12bc16980db01822f8a000c02d034653bc6c68621044a00bcb44808f0aae0234a4986810026002c0008569049206c403f825b0c5a0c1c08484ba80ff002c1c2807f08621504368835b09a6120457141b18ad208942ab81d50d02002c1c281952c8605f42c484b7072a06c487d82c705f90926017800104910a7e2ab86271b1905c6183838302e205b4307428b8e6a08c418a825e8493163c21d402f849200bc3e886ab03460f9c0098640849300bc009824904bb1f5c35f86ab07ce1a4c1e44249805a00bc0d1845b2d120994124871f0516002cb4e84b304ba40c213cc0a70f3109260058013051600bc0d1845b0d561e8c0169689053e0ac4132821f04921ab42b484e50fba08946c684c1070a5a7413c8395040617eca5f83450d42155c0e18f5d21f6577c05a858d095e239c22382d3113e0b42158c02d005e1ab426081a308b61aac3ee968904ca0824158800b04f20562168d35517dd0926016802f0346116c356856909ca1aac3ee82251b1a1e8414584c100160e140258195017606240c780a9294a0b1c16893810aae43ec12442d1805a00bc35684c10346116c35587dd00165a241328209031e056415842c780160e1416f82d303b22fbcb228be8835f0c040d784928563) (q (ReplayFast.packedGroup 6 0x1f438e8dc50e6a486cb85810d0e121c2c36e82590bca2404481888510563b0c1008609285e435a057c00120e63fb48fa921d091e0aac8f28315060e487c7ac823f238501f60008f5723a6486cb85825900fa02bc5d482a52d020c549fd40af80fa00047ab91d3243609642228441098202bca179409001e013c54a90730c12008c58e40af8002474c90d8259243a02bc7f6848f05562edc58e83bf2d0102be00091d30cae16d4b42968122d60d5c5d082952c6d01f60008f5723a6486c12c91f50c325c2c86b83c5104a4db42f2865d2c4e5a0431f9201226a4d4c03e82a51c76052c9fd407d8002486c7ab91d304b247d430c970b21ae0f14412936d0cba18fc89a9627240258d434c93530c6e1794b40807d0a2e004c04f868508564e940a58311058e212c05780028c83105c00b8674885719043424429919e10ac7c484291eed10ae217842b25b119e62389302859b03341664675a7ae105a335c38d070e2d0a334c1ef092a1c6a333c4850685195e31893b48cab186430f92728ca303d4182464188824efc9a9463980025a02313c0012e4d18967788f56827f197c1149635045604fcba042a780020a9a262c601096d0d9e1b384d3098a2b5a1b3c36715bd16165fb8ab488f331dc5f68c87114e30fa0cbcaa117822e641268bbc830306ec0cb40f9831a06040e640f581ea03e20bcc1790b410ec61d889171c19001e2c2800685530aa422e44498a96153c48c85751e2d0f4e359802788f2009a154c675089100e6154803d00723e4a1e8c3d307a103c607895a4807f16cc9de4037807e00da309c2a523a5171e35085c688f311e4a868ff288f311c423c8fe4891f47d47f6848b24390d4624791f9244a41dc1a891c48c2314ac11f45fba89e4ff462a448f848644b4899905106a244e2151c2a3241d109e01c8426806f00dc01d8f9888b747941558fec878f146498d43ada3b641ac29591ca87132e3c5cc838917810e6e90f91f50a4a4862001c32300060c6a1c7c5dd05950aa67f2803520d90a961cd96da853b08e42b3412d98d6331c5af812d198103a68e88fe1239a4754074906a85130044a0f41d58002435c7f682a523c900c628b848e800f025c00384e503aa1acc21c80310af627ec01881d505121f7ca33845b28de0e3c33b42899ec6113a048cac3006a3ed2018c1d50ce6004c33e80070d4a16240ea9577006202440218e952176025c27286b3087213a403893e10ce613040098bd50c52091c1fc868b2bd6359c44e83c683ab07543eb822521760a720eac5fb012e001c21c82a9075a011485d8509040e07543ef946700020c1c1898f59051218ea0eac91703a90eb69a78589012e106c003843909ca17ec702800107590aa62fd8097000e139421c841b0b120aa402290bb2b32142a154c001075a435c7f68e05055248721d6c3ad0c13481c4cb91f488e747347f08473239517ee1e18224832f06cc0cb449b898e126a157c001055d030e0da80c28bdf063c32a45e783fe1b522d2c20d0b491786000936285b3192c9c7420b85b2082a2b2c0010ac9006e361801a8143000405041178b5a045a1a8c52b06a11746ae886ba8b4f1c6430842eb8c0a0baa2cec1ff0b4d0ab600082ac856700041594595826a53e22c9c4392dbd15560468087002600a21ddc0010775126634486870026159a11cc20904710f9e00096d487935a9c2fd40078b1253b400343ada436435c8fa96ef22690a2e56a855518dd001e35690bb0b12001c023809100ba01849c983c8800f2f9435690bb0b1201c4009828b075a1f7c0f38e6529de03bc0d986970d2a568c26583472bd60f9c309800687cf282c2c94383866a2ed2145c6ad2176025c20d858900260e0c34b86992b46132cb4483e7051612647b143838d5a42ec2c4809700261ac43e887d708760014031809100860e0c5058f6323a50e0e7268da70ce21b7447c868b1eb218ec7a783828b272a745d683c68b13003c9ca42c780020b1c8f24465919a11922c2c04111e602422bcd2d725ba14a484940c580260312108c211181e0d4c63e4569a72614d629a81428abb152c2a785ad0a290cbe007832e8aaf323c1a98c148aa337b46e388b08a5f2b043e28c8e8a230d14b53859486af0d5c288415582aa07d41a04383977e2e641ad8b1e86af0e0c1ab835d191514465cf8bcd06b62c8a285d6a70cad14065a68b3f169e2ca42978b4889ef12cc13341059676041223fcbbf17062e6207cc0f903990b5616a8c5a883b04dca8b87b70839035606a903b261e11fc96b44ef8ade158a062c5c3018913b661f959b18ed03de07b847689c31a243e885d10b4228da26fcda703550b6e3e8820900aa07d416d4103820607ba264c65b0dd912ee34c96dc896b035490c44af822a049401444a38d1e1c2c40d44998d261a54382423980aa08e21cdc39b168a0d645ad40e98a3a03a224bc1bb016a1652076c6a101d9124e17a837e891f14443b444818c521bf2179c2f3087511be0b783f288d7007c70240079b4e1f5c003409d84da0272003cbe52202001a0e5c1cb2b6511a600b841888a70fdc37e444f8002474a211d26519c64af421192d8883b1074ba08566884f00f47c7413b8e2a194204cc13b013105e638a8178883f250c2dc4405846e457a096c12d08d50a3e86e828f22e10f9e7f091cf23ae472caf58551225d) (ReplayFast.packedGroup 6 0x191a123c1f5048d136e20d84da8d7f07d43644573883615ca2e0c1f90b811aee00094948d7330cc8444285850a1ab2184c3092b111ade1ad8c0c81a303445f6456f8376070c2b746af912a2af2351c673281e53ca1f9cd8928020c1215bc2b723c10cd619a827309b10cd61f9833509b11a7e246869d8bba4e1a34dc1af020a134c543468f8116102e0428028844710ec2228063287901be205822300dd1a36242863286a70d641a98ac489c7138c9c3467f880e157a33dcf8710263c9205ac167016912e641984b90d3e105a07ec6cd01fa180225bca472c6a12da300c3310c0220ca33aca8f097d148e85293250a464c522f2d6e3148e17920b7c16f089912ae0318437095519ae32586c68a5b027c2964665813e12521dbc3b71fc9177e2ef96128b9f15142e785148bbf513c2ef459d9152032406684128607167418182c48bbf177cb7185f32ca1197629995f481df027c07745cf96b2153a2bfc09f0afd0b1624682c483a7074c2e740ed824a03b20bcc179020518de8f991fd0a3647da312d44f1bc2315230cd6ff242614648fa4613819608c22f2ce3b274a584a25bc4b9096e032c92945dfa89e5b8c2ce907b058916f62469386815b02b47024331818e0cc22c7c065097904ee300813a82931e940a4450d81ea10f21c8c7a30721103683f8e5e8277103409d446b8a1a5034235966a82f7061c0bd81cc8adf02d42b744e38d9e17720bcc7ad02f10f1e65683c70a4a138a1e3c3c725b9144e09b856309eb1e8c3d587b302050fce33883f289e701f49a98c5489c7146c9694489841201540c5817f0a1e122224bc59f0b2232241ad8cf8891f04940c186c48913062c0bf80ce88b7116c356444d889a162a23fc5bd196111ce62f8c9315d232ac1708c9e88d30994a174211842211fa22dc72909d510beacc94b0885b07940a5442b98f630a41a78cea87cf305c62d834f19350f8e05584f487971164234434d98560d3463e43c586aa0d6c607407f8176005c03f43bf991a0e1c62b42cd8e160b321dcd1eb23d21d6c8f3438380020e0a150c2a104290ede7f8842d1e3d00b6051802c876302e40d743a98f8a06121c1d07920ba0a5c7c9436d84ca000a1b5c85d18c50d7e577835b15150d5e1a18341090a070c3388496866b02b40e642fd874e0fdc18f42d58ed61dbc24a84988573562472a96fc854f0f2c1c682a6855731bcb598cd4854f2b8c1c38ad085170e2c1c68c38815f02bc1c142838f06527a122c66b16a60e2c59f423b8dca1bd42b3422b87fa143210ac31d2c460c8a0d2c95b2439056e1b3828a823f1a642e840af866a08545534033a8620ae49fe40038006047c019862b0e6a02bc37983ea8067000401980030fb2047c39a970b03ce056c9f88737078a1c2c35e86292c0e0a0c24c80130d161b74339823b04560b54239905702b20c641db82b082b7056c0198003023e1cd43ec8737078a1c2c35e8001285e079cb8581cb174a2e4c26084e709322a6c5d382e11755056e01987570005047e00180af0e6a047cae48512823f000c0198735023e0564ba8831903220c5c14f411f80025c2c0198003050602bc0f39057089d034e1af81a5111102be01980032c0e1882001c0010066000c057815b01a605640f2811f02971f742ef411f8626072c7ad83172e165a045d440d382b602bc01980d30c560ee41f540d381a6056c0008003015e052c01981e72e160a9408f8f52838b0c54b40411f8002472c7f084e716aa11cc2448e5f0b524752069c15b0002000c057814b0066079c2e680d3023e0912069d70b054a475c7a98fe12396473c06986190751056e0008003015e052c019815b27aa07141124245a7aa08920e2c4e9023d056e1e28032829700cc0f3942f0396052c6eb970b17525a0418b81590c25052e0ca8c94815f052c289814b000602bc227414b800600cc3ee962e823f163c3e987830bb5000e0018159038a052c08f940903a9052e0e2800305564f8c01981e50aa6056c0e6815927a200041ab82fd27aa052c1b641c580060aac9f1803303ca154c9e88001038a0914153942f1bae5c2c5bf82c385864722153c003048a071415593e3006607942a993d100020d5c1b593d506d909169a6803282974f5484a8244807f5b8c0a5400380664f4400081e100060a9c227803f0bc60a94a54970a854f00cc00193c727a200041df40038066525c153942f0fba1feca44819100050a9e01981e100024f441d8820d054e245c16393d5276a012cb8585f301760a9400b844509c611041f18418854f0a9c2da836a877f0a7c17693d5077e0bf600082fc878b13a422243bf9bc2009c7b1435789f6071414f4245a7aa013c10384410be601aa0e2c2ab048a056204dc09b097d06de22d921c82b706dc0e2815a859b1eac38480c4848b07dc02480a72bce160c12242ab836a506a0f1c1e3155109666218c650aca32c2019d6ad006508fe8e98023804641ca057d34b062602ba0a5d66308223dcc325834680fb1a8c1664033806600049ea90d723a618947ab8013013e486c69e882526da01f4315814b09e60754339823f04b25aec217920f2e721a943bc800d053606b212cd21b23a6179458d968100460c5c839423f8c56486c20d85e508065a020a5d5391bae145c20d8e4b271901f600090d70cca0f9a019c0011eae474c00991f50066))))) (q (q (q (ReplayFast.packedGroup 6 0x17c0e74055823a015425986892bda099a02ac5b700fe01543b993bc80ab1be402a87d10aee1e2202ac0d70d4a047434486870fa2004c12f82090472015424c823b07fa15120bcc6b10d2e15ca06bc6890d0e1f4406b86b0823b1be42db811d024e153a08ec07f02f23d6c08e8313277904760bc8f5b0d0e004c34484c903721b3c64a80130992150c08e41b98d121a1c36782f082f31be434486870fa2004c0bc86a50b2609941048055037215243c1877105fa0a720dcc20900aa0ff42b382390ee61d2428f831e82f31be42d886870d12004c26482f1023b1f44174968103d2483a03fc09f0b6e1a2434387d100fe035e34a83a102f101fe2db807f1bae049c37c854e80ff01fc09385b717ba362434486870fa2004c2a788470a8e08ec195858e80ff16dc3e886610cc60134051961f01ae1b1419481b900fe0474052877f0a910ca62db86890d0e004c27084f50c4e007429c8cb880ff013406b86c50b6e01fc7518cb881af198cb0f86870d1216dc6c487d10366060c0c481790bfe454c28a832880ff004c06b807e86571f4400987472c3e08e40d4836c82df003c054816e84db1c442fa4241837a06d40cc4179802608ec33c40f7a77e1704b31409d8626064418c809d0f1a049c49a86e50e6a0004b4083b919d90276125862d022a046c0c1817703220c3418983190026027c024837f02920e4407b8469068609b4049832b014609043e88179013903de189819106320dfc1c880492c8605dca468149285e04540c18013013e143c01480a3024e046c3e882db01ee584c2af80ec86ff0c6439a831327f605dc186837f0092590c3168ea3024e064400989271b4e39341a49425078e0004b408ce717fa31f46288d0b19d50ee61dc85ed0e3d0d561aa8b70827b04f41a045998be608141164531813e14c21aaccf906aa30c22b5c527021700f408593d907c915467ba840b80c20bea0b2c1590e8a20ba07dc1dd0026058407d868f27d502960ee80130336067c9f580a502ca0104205454b83ba046c9f8970d02b21d14ac741df8872077a1b4c369179e16645da43698b220da21c0c04b06450cf631582e1088907be2b58550839b07341c0833d03dd03d60fa80f50672172401443b3845e17fc32843ab8ed2152c6544397a7e2581c1e841758386123c3628041296500ce1d986870d12004c35283ab09ea1674353944f2ab2187439885fb043a05d41cb803288e72ba46498c9f098e11ca2a2c54503421522384c4f50abd19e612b87890d150d660f4815b06b202ba12bc66f04ad18de9cc94e1126916fe031843501250f7e020817d03120f7a28cc10309290e7633c9322865b0cb4049412b8e12042206fc0df02561bd21c4c4ef073901d603a8a9c86f318dc28c838885f7097c003409b8386026a10ac215063a0bec1bc85be8e43010c0ab45d18a2e50341e3437b85a2097219ec33d0a190b86315862d0c5213043448735075e0dec0219685024e046c003825f00c2024c27280012d0217445848ced198e31f41708cda8ba300041cd819103260752246c27d05610dee315862906f618b435386390a9e0c8c0ca83850e6a13042a7858d00023fb424696850ff631c4a488cd4891b000405c96850ff62b84a488b1486f718b41d780710c521cd434486a70c56130424680011eb22c246768cc701720374404887506f64fb463e448d8c5218e21d7c26700050c0e21b8e3a853342ec001416d82da1a6414c416d82da01141b6416d8d3218b41818673281217440b687211c5a1082160c509000504e610c83af02720b04044848c8d1b1a1c344868c87570ecc3e881ef0756168410e973e89cf139c9cb43d987b247d23a0d6a706861b0c2b34427806e109a39dc09700051ce600380028db34e942b186d92c251cc65238c5509ca16722c7c3fd02061452118d6130b1e08c2151c001054507b600881ec8e5b1a94270472b9c9a1caa370cdd90dc11cae0fb82248e5353cc112461b8c363ba2391c673056111d623a92c68e43007c17d8e948bdb1d7c2f692268e3f48843ae92228e1718fc10b47098f4a1eb43c3470182621c02018c0310641125624a84168e0b317c47e8ca68cd31dbc3ba86688e073084663834f18d51bfe62f8c19069e32a2312ccb318ce0d3c60f40b1816211821fac20900aa4e049f583f48c3b167431246178b06055a30ac72d0c2a4b9430e92e28c2b185430b92e68017121c00546238546001421143778c463e32148cf3f06ee0a4479f44dd8002486a231c4dd08c51bd626e86f503a22b7a37ac4dd08c62d3a1e9c00107a64d3a281d16d21b113be00f850309dd1bb686b8c0523e91bae0c586c48dcb00041cd463d84325562231c1d90c790b9e17384628dc30004b4742138d4a084c24c45198a4a146490b46df924a1ac2309c613097d1b6e59b8b4887ef027c1fb46d98f664e1a36ac09f07f9141e04285068da708e411846cf8b26099a365c0c71c651b26327844081ff197407f4453813e114a28fd5ef044258ea21fc20900aa1a9c352843d044217021c4d2150a3e488a0cbcbaf0712065a100c43f2c6a0db20f5c1eb04011b1e29e96188d7f2a3c05a45c7833e4cf408a85c68d6f16442cf8ce88cff1a1c35f45c58d6e171215cc6b305710e3e0ff838e82bf07fc0af46278e2a19fa143c7c70c4d07de0fb828684eb1e8c13a464783ea) (ReplayFast.packedGroup 6 0x4c37181aa8067026c0198593000500ce04d8081000e00ca040c0810a6200ce39a836d093a026ca1786a50c522f74345866f00650206ae7873502e2026c35282810fae03240ac80412e26020409180f10746084c6c4807f2d1207742a5817509ce50bc379831b01b2065c0ca86188247026c3eb8123295d05c63a28673048e0db2064c7d7270e410c064839681371cd404d86f32a71026e6c48bdd0d4a1cd43eb809b0096092cb2180bb0dde1bcc6e293f102e21c3413280d91ba20a6427486e085332f747ba83cd00fe00b601684ea81373624352826700821d142de814c80671f5c13383d106d90036272800d0f561dbc3a4829900660e4c397839c801b0a64343868900261a5c017865b0202040c272800d07ee1434b0c85a3005a080c05d400d80260404081802f0f12453c1e3800d0366060404d811b0669003601783c70026040c115858d0cb60404a3394a90982003425284a90afa13640bd816129f61da41bd903100021c12006c02f0cb604040818331001a013c28c867486630f4c9a1811506610f4e547831f0cd612fa1e3c9070096026c27a439da8021a2434384e52952519c3d587710e861d1c3b78299073a2f746c4809d063e181c21f81ce873b067c9a2811b284a18cc1e3826f80020d348e9400b801611d496d4253873a4b5a11ed13709163efa0f9c08b010a17e42e941b987ea0db20a7c00d002e141a03fd34d00fd052e0ee9413010a022c12a8252823305840b380fa812b1f74355407f83ba120cb56842d029e04640ee8157037601fc0b081f3037202540f3852104de397409a85a90b6610940a594970002480c23987690d520c540a683e71b020fe41e9407f885a053cb5681b903ba04640ab8131002600a40f3852104de39740a59497032a01fc05383cf047a114472682e106120b4616882df80020b7a228c001034908f626080b70002480c0008c9118b6327457280c10f8e0e34a3541f3885a053cb5681b903ba04640ab8131002600a40f980a728ed07ce137842d0b5211440ee96ad029e04640ab80130372525c31a83cf0bb208f4a3741b9885a5ab40ee814f0232055c09a81bb001e0224020816103720f3c2ec939328ee55bc0f941b9ad5a10b40a7811903ba055c020826f0b52003c22f808903ce148472e8135029601c41e796890982480c30481b8829f004c0068017026605ec2e94119802604640a781508a47004c044808302a1052eb56814b2a5d11de23b84128a43046c290414b83ba16cc0a5451f826e07740a887212759146e017874705510e3e10e838e8993132429190ab0a36428a04fc09f0ca1073604f81cc8767027c1d940f5813e03d203fc09f00fd147604f85ba82eb027c0ba4519813e1462289c09f0e110e5e04f839687bf027c1ef450f813e1cb224ac09f0929143604f866889eb027c3754335813e0cd2076c09f01d905ee04f817a89df027c28944e7813e1432115c09f04550b5604f82d485fb027c17e40d9813e036207cc09f01f10aa604f82a887a3027c1e844e1813e138200ec09f0039040e04f810280f7027c03d41ad813e06b224ec09f0cfd091e04f824688db027c2364477813e1272140c09f0501033e04f80ce85ff027c17f443d813e11da213c09f0879109604f842487ff027c1ff43e3813e4dca1d3c09f074d0e9604f83a4878b027c9fa4177813e05dc257818309390a2e1458c4d070e31e2089c16902250eae29383c4871f5cc41c74351823620ba162c6e70dee159a11ec67304170b843454151813e07742f841238c9a1cda08fc23904c90446023842681e357ac078823d008a08cc10580f12de608f40228233000e03c404281110026185c00f811e8223027c009814f02a204442fc83e3058903c611993d5046608f4022857101e2139c091856d01cb15c4119823d000e05141a891db239641ac8dd80e508365c049014123800e5104ae783192d021cd409183aa89cf08cc11e80070236139c11985090479139e2b88351075903c62b8830f061a3d64119823d008a081c11e8233061e1cd42b89681000e573c02285f70c5a566435694b12e260eaca8b80f10ab9095604f86c4837f1a840df425383ba169211ed1f1047a0954b64423d84a647c47a2823d2d91094e8f882532d91135eb0993a528b50f1629290aa82a7020c0a943ab84222efc61584d717f90d3eb4083aa869b0d341e28b39069e2d2a1a6c34d16d5138e2e286db16d1133e0418089005101e629582be80ef08cc5aa807700f22a3200ac03d0a560052264c5230a52147498d44a18af2133c293932486ef2a6c2638ba6802b0ddc00a442780c610d404a42d7884e0b5a050c0b911c20282247c5ff28f608ba234c5b70b5e4282231c09f091d004600884ee884f166c35b426d8c1a09b21fec7dd09cd0f5e02385be81371ecc04d43b987ae109a114c6f50b9a118a0fac22f0bfe07d42f9869d045103b608d80ec83ff07fc27142758f6e09d20fcc1ff0d3d03f60fc80fc84db17fc13642d58fa20b521bfc5630ac2192c20a432b83ba1282194c62b1bc50ba617487c90f96318a174ccb10f9a319214ec1d929a2037a11dc3230bf255aa0e7c07304c901fe0548013008201fc2c181ce841707b408f41eb8082590a0dccba515ca2fc462d8c17041621ea08ece4d1b4e1a2c0fb86710bbe513c30940d78c7e07aa03fcf7500ba)) (q (ReplayFast.packedGroup 6 0x29c054947709ae584c2ad93bf09ea0ebc187854f2142166423d411f886e02ecad48002822f139421b801306da05dca2d809d0146029ca3b8267027d04563eb845a81ef01546d3405d8c5a1084726867101ee0474037836d039e017425f406f80de073a084cb7316b6135454840ff81fe0c7a005c1eb001503ae8ea91cb23b246ec8e8906b090e187c075856a820352c417d40fb8a4653e2058c0bf053902b699e80b5033e083425740698026170a028c2b503fa1772006c06900a2003400383ae80c30a348b5400d8162003437383a100d2077408d831b01f60184056816507e5018608d81dd0742545465c82271312509c1ff809f00820f24030834681f70e8408d81dd016200343be8cb9284e010412a40b1801a0e84a4b80b10236067c3be877702c2059c07d845a8163014439c406980a20b040064051801a0e7c058877d0ede1dfc0808319033e32e4025824b00a21bbc37c8113061e590cb0f800102121df43bf95392af201a430c834d23aa069c8e68c4f23a10406058800d020218a4009812d022a045a080c101001a02c43bf877d267a047c09187b3270e004c00680b10efa1dfc314819f268a047c1888125025a05541a08671043e171a096c76f0eea04ae12f826700c21b4a091c00d0dce0034058876f0eea00bc07786290026159c324825e823f0034058877f0efa067c18880b1001a18a43bf876f0eea004cb4986a3023e00bc37385dc823f19cc31487b30d7a0e3c0fb41178ede1dd4329802e822b1a1c242410980261a32080c101001a02c43bf877d0212089ca3b4109820202c4a27961b2c3e00343148013062214ec32c81fe8207509c65c82270a45040600680b10c5255e448696930d8607dc10e825e81db0b1c0c7934a8163042400680130ca501a66c4872680a30c5430340498c5e186200ad06d20de11c483c400d800201440068191032606dc028800d0322064c03491e51fda0754149830d0d4645aa006c0510b6e0124009839f292e1f4446483a1063e02c40958469126a08143b88687002a1ac408083a7001a1264275811f011e1da41374015809202c410280510b6e24d41d0831f08d204ac46487d100d2004c1cf875503461a5435285c30ed205e435a82f9002a1bfc1a6808f03ba06e200ad1cb23b6005483540b187420c8a028c78d07420144058806901da05240cf831f0fa2362421340eda8020e64abc819e81631e34028804900260e8465c868c80df018c132405180d2012400994970fa202c402886b10d561a2402a94f301da0c4c027809d001a0e443c48115267a4d14275851b0b4202d42e3855500dd03b63e886ab04be099c16d80610da60924150405182361f440588049119201a41cf94971b56052433b86a50d2e1a2402a831300a2063c08b40d583ba06647ae81bd0a464faa058c7491cad01a6034804900260e843c680b1040a05b410e85a1185902c60248069074205241c8954706460c7408a9459185901a634c83a1009201a412587670596087405887d102560bf424c40b180920e84034820500261a641258767059608742d0821904364e1c0c384af01da09dc3e8810280d31a641d0804900261f44191831d0cb204940bd83a705964e1c0348219042902b69c08135008213d2032c0010585012602483a106a21ce2024c04900ca046c39c406580ca0e8418f8323285e1e3478985b50316500405687d109cd02b61d08323285e1e340e184f480cb0e8400980ad037a06d40e180490162028c1d08191095e0e44032850a816313d40cd404987420122056c3a1015a01260248380815b004c5ee873900d704d40a8401f8af212841d590a4802f19c40918da70d160ca405881eb00d61cd421d8017003e12c420080ad0b120a2411184490ba2035431d8baf198e0d745af40ad8876018c0f58013011611bc17f401f81620ca4338843b002e018c726801308c202b420c851f0b11005e05883290ce201aca9f81230e6a07ac345862d002e53bc047801f0d66045e0c680318002483a00fc08f065219c421d81230e6a07ac038868b1c9a369c1c284b1080200c400f84570ba2173c0b5403180e218b41c284d902e20e9408b80d5006204b20c6c001086212d407ac2ab02b607a41ad8b5d151901ae33880b106521a2c7268017002610ec1008193031a178c2dc857501ea001c04585d302ae115c03540f5832619c40918769031a10ec03187350c5a53bc047808d05f60c8431d834d274a4cbc07a42018ce2048c6d38329087619c42d985ad083e397c20082e681630ca422240178ce21a5c34c845d016215d400b83290d1618b412389230401091e34a86990d2e1ecc21d8d4f09ae4fbc17d40178ce21a5c22e80b10aea132c00b800f27121acc3d981230d160ca4000862d0ae6091c0498dc50a3a0d3a123c697000215cc34a86990a82099c11680f106ee2e92058c24700261a543d686710d2e1174058858706c64e2435987a50d16000431684310a82140c2ed81e90e4a0a3cb4b42478d2e19c405880130d2a1eb422e858706c6548a109c67100261a243c1877f0d62000434b86950b86117426580b127121034b1d826d120a003c00b86df290212d42b994810e960e6c64941718aaa57f20b5c0d50259048e314840281b3096c86a40c986fe104a005c00b04a5026e0b594a50b1616b468440338066020639a86290fae) (q (ReplayFast.packedGroup 6 0x1740498477096640c4b278733194a310c6328aef098e028202ec7dd002613a426f96be80b3000418991e480af00a402b96fb2d55015e0b4802900321ce41ca96ab0fd633cc337822104a100a602b86ad29261ce400680290f4a1a643498421025500a6b428087150e06bc05c80572926000439c80130d621f043ee8229020a1a6c0398feb17ba20046c480290c1e01041334057ad0a021c39c800d00ce1a9402b8229020a016403d84e500ba01c41328267040a047203dc0872d0a015c0338a87001a041402c82290982004c726807305c2095a02bc0670d4a5a140438001150e1ce400697190c42097472681af0172015c03d84b32dbe099a03dcff1076e3f94a6b82c880af2f746eb8f7500ad019eb42808700022a1c39c95992df6019c3ee80952e32127c27481af0256097405c84b309b62f7436981ce80cf5a140438001150e1ce40068229020a016402e807104ca099c03384e5035e12cc12e80b920620edc2da85de80cf0034b428087020a016411496fb098201cc543405d8982000454385d711d620241d880dc80b31f341d44019810e5a1400c8059150e017435696fb0d56025426087c104520414033807389c60304000800d035e02e4a92880911d617542c685910b3e06141aa94e9294a0e1415c80610489019e0439685020a08a42608001150e1ce400684e5035e097405c83db0bae02c447388eb01a220dc404944f01ba09a4038826703f6044c12282ac80bb5a14043805900022a1c00c8739002600343148e4d1b4e1a2c12b81af0dba07dc05c80732e32513c34d80670d4e1394077812b00ba1c6a033c013098a3fac22c844b0462019c6c4860f04bd01ce0068e4d002618a412b8da703ee5c340438481024e5a1402c8a8700321ce4271807b0d6233843e08073020901ee0439685035e2a1c27184c7018202e40068e4d1b4e07dc00982570d161a0400087390d4e03bc38d8afd0ff6041427580df1006201440488d1106e23ac03d81fb0566091403084972bbe13b203dc2670256023421b809903f101ce000800d099a41c403983150226478412281471cf901ce000826700e239f202cc087001a01640938d810b56016418c80ec80b3016403d934b00f601cc1ca873900b2057c394407b8e72016413380410176006402c873904ce154431080730312057c13c81950616097c0439685001a02a41ff833f0bd618a46d3868b0dfa03bc35384590002145c03d823323820364838861b242101ce39c805904be087c133815f0032021cb428013001a0c6c19d82f705ea0ce403980410aa206a4af1860b0c4213d427d86290d1610fc22c8001056e01ee1f080f480e71ce402c831b05ea057c03994f3269501ce1588059810e1ce4009800d061e0c543188203027a1a8402c95990e2e1c4c36e81f700e6168c0c086bf01fe183a039c019001a021c31880590f46114c28b95990e2e1c4c00986dd0f565aac39c8203062a190c18783252d0a362404d851500e613d41a0825b000201ec8f391df23c607bc8de407b800208fc12240738c860164acc87170e26362400986dd0f56026c05b863117ca1304b558019001a021c3d184530e720c3c09e831502be5a1419f8cb904ca01cc2d984e50b1a00048f2824505ba0a9c1458061187611e4060838b1582074c6464061871a0e1c1ad8c5880b3004c39c800d010e0c3c09e82030d4218c418a864302be0064b428345068614440d981c31972060411080a902da06fc32e80b7014e05bc02c846d0d55016612d863103f61f043d087dd045216e437480c50d0a1a04353807b0972108c09482d30d75006600c804980261ba437d85c280331a4c34c8739010e068c3d687a50f66018402c80190d321ce404381a30f5a1e94b42800d02560d3431882032bea012202cc0130e72021c3d987a50f5a068c34c869300c21a5434b800d2d56016413e85c3090218c42f5406186320c5c0958f7f04fa435c03091e480331a4c34c87390f5a1e943d9801902e2064418c819302563dfc24640198d2a1a4c34b808703461e943d9968503c216cc2d483f905521ab4b5f874f0032480c0d2964e82e31a5434986970d321ce404381a30f5a1e94009800d02e2159c32e86e92a12016413e812b062a1a2c3d686ad05da129c6ec41718d261a5c34c87390f5a1e94314863104be04acb55827d269e12240ca926880b31ecc78883250bee1b0c36085a70e822ac48e1921b20e6480490988b110a621443ff882700b213c47ab83c321ad021e009857b010e0536302867c810f15ec00980870bfa19f2043c57b00263714387870d0f5600cc39a867d0dba19cc6af82250af6004c33e86732e1a1cd40a680330e7208ccb42800d062a24d4547817104b6021c0e7841b000244d401c8609243613f48fa4087801a021c03182d082e3004c33e867328ee5a1413296130d0a40c416f414d8e6a1ce42bd87d700260c6412f814d0d3208741fb86590bcd05360a68266827b087c09e40d181a22c9cafb416dab1e0e54249416ba9de2b520b3c6c70efa369a0b0d0e924e9055612190bc829307d407840e3802604dc9d693ef02ae018c19780e2827f145c2bf876880331e9420a84111a960064299852d0e4d04b62cf8bc6824b0ef40014123806615ea08fc0010dd9045e0c480ce801f045c2728433086e004c1b686c928ba516c08f800f0146) (ReplayFast.packedGroup 6 0x113c00080290d72302400a84d30bc2167c06e8373101221d457385568067371437880330599012e0ee8989291e01fc1ff80a3015204dc190859707661524264804d032d01260458158807b004c0a7402d84aa0caa00ac7cd0a5d003e05396fb2d0a0004025964300b20274a7f970d001e008c06d830706c1003e02580bb0146004c5ee86a10092029c04a86ab00e607741f180150bfe17dc323800f276a550401640158096004c5ee80bb014601ac0ee86a107c6029cb7d94ff2e1a362402480952d0a0004b21812300b2027418280db007a005432b403d801a0c7c0ca94a5013614542a6842b05ae11543814015840a029cb7d804b29fe5c340a280490d565a1400680012c86016404e83fb062a145c01e801505ba423201ec03d22ce477414a91fa807b487401e81072736220c477920681b700348e591cd23b2420c8dd865508e2039c16e810b23920c541d640a7801a01cc091804b00261a9ca178e4d1b4e10845ee80bb01de1a84051805703ba0f8c035871a80e71ab41259579285e18b4a4980590092012c0fd970d00e5027e8fc906d23fa44cc15f91be80e71ac43e887dd0f821ab4b21868129de02dc0098d891b4e180401880730a0a57941144049809201669ea80a700ad0126349800d0092098435640498d4a012406d86992a3e000404e831f00b2037c9da8103013d037e1138cb90f5a562434c85f7040a037c0ee86af284d037e352809f80460d8202cc09d0092036c18f87ad0d32547cac4804b09ea062c5ee81c300b217dc1028599013e0db409a800680b3012c05d818b02fe13d404e804901b60c7cb21800d27f6000434986990d2e1a543d68013276a01a4b1d82f9286a0f5413284ab0a26480c175827308e64d346ec4049801a036c00086930f5a012c04e86310cae0c3c03480490d82037cb2180e91bb201fc02c40e98206008c07540df801a1a2a06dc04b00021a5c3d687a50246590c0ca94a50312027418a819520ea0e1473296810a9e339c66d8c7d1612126c663400f801e1902043c13302a5009630180868023009400840d980020dd2068c6d90ac1033e3d58274819306d40ba40a7840a18da050c623085102461068308810f17cc09d404d82c20134127815480eb123c37e405f813e0c7a02ed5fd1c760db2026c405223d00ee01d8bcd03ce00ec5e6949717a201fc5928bb717422aa40eb80010d0602e41c682872b1a21dc5e4880b1f0a2ffc26080db01b900eeb428ba100022aa40068bd1071a09345db40358fba13a4ac881df012e017ca1b853f1825006600c8593000600d400c85930002099c49a94e100b100d600c84b30b26099c00c862b096606842c980010396056411f8b1c803318ac00c953b007657b427b401980320004b40805d006a483c66a81e909aa01d464d4019801a024403a805d02ce54fc9b3801900260004907862b0652369c2e1848129de14dc07483590b0203d200cc05d0002483c31586631bae013478c866129fe2f7400680a101463934225947703d2021cb4094e10032474a048c0350c5657b49cc8eda810f08b40534075806a18ac34b86b10fa21a2c1948459117e198421a8eda80bb004c31587d7029a06aa01dc62b27320fbc1f595ed2a7e0f3c29e973300ea19ea01ac091010e18ac01a83eb2732015407b872a806b0244043862b006a015401d40358c56021c57d805d0d162bdc336816b03b60eec43b88932cf22bd41f480348123021c0298034810f4f540488afb0c560ca43458da70cda19cc54e80130002483c07881ab29de082425b87dd02b62bcc2828af703b60eec43b886f112620fcb3c82bd15ea021c1f481f91b120892048d3d5153a18ac04895ed075d02463e8949301e20b8c11c9635295e110a01dd481008e099a01ac62b07de5204a7080568057357c1dc80350e6a00ac3174037958600ec0484035806e3eb401a9048818b19c4345877b0425029e07880ae81433384a40400982ba4d94193824316ce0024385404f808a013c0ac40218042050a04dc51720ea50941bc407b80f6486203bc00f08810146028938680eb2d5403b80751639026625680c8812731742638ad2810f0f742c2407380e6056a03dc369176604b45e540738d76019e1c682dd054e134c1df4061a8b6156426b402983c60d4c01440598046474a02bc023089d00a65548ae106962b2a011c0190002595c02b80872d0a0034011824500c21db2011c7390052021c00c805702be008c12f8267043e01647ba94fb04f6089202cc25f043e099c0af8013011a1a8402c87190282130c85684012a7600040f4807b022e478202cc267011a106c12f821f044200040af82330026016430580730672019c20c957d124a0c0c0e480c71002047c25a80f90561019e365801304ce02343508067019e060c0c4832280f71ab4a7981e90a8101ce18e8321031e019e394934a80b3566419d833f29e60c8423182248047000439c8029001a5a14043801900ae057c0098203040a01648f28307277e04f4350806700e6008c12d83432ad2199c5f295990e2e1c4c338843929e60d5c2ae8195281a0d24b4740238002057c03d802316e62a445a88b2d16ca1f3405c942a80f7080c00984c117ca1ab4305842108b207a2039c001039e024c11f8e3b2d76042412c406780261ce40069685010e015c10186a1040a00a40af81e12e32)))) (q (q (ReplayFast.packedGroup 6 0x1400b80032e02010c16790bb2bfa393416a8322802f007401f8697002e598c38c802105b602aa00bce3b002d008600e803f0c7a01d40028013004a4e949df86cd0042159c338844b01fa030c10182670aa20ac2010c365274a2f9478880130c5a18a4491832d0186133c191851d089500760028013003a193c0368e3b2dc6584c2ef8697019a19cc270820b089602cc33980131b4e1a2c36e862d0476248a00ec25f00de00140078350802f0994031825f082e17f42ff801704ca018c20b864b08260b3c12f862d0d4e12cc25286651c9a11b43a38055000208acb47401780260a142104005803a000c08890bb00020144002801317ca483c39c80a11b8a573c02e80f1005a04042b48017065e2db45bf95770861005e31483cf0026005c6d380af0dfa0084225405d8006018c32784652c69014600e800500261f44251877f000642ec03186df0d620b8c016865f097500465f28010803b0074028804f811e015a00ec05100c6001416794ef003a013c71d80b7081e4e942f28be506524fbc22782a304b9013e027825e803b004c067801c802b00542f0404f800a01441678063002618b4587949317ca06b40278e4d00b90146028800517ca099c6e2831302b212cc2148001047e07145ad4051800a004c222833d018a0144203840906da2f94133800f126a014c07b80a500220c1c2b781f9078901ae463931316e6140411a8b7480a30cf4002836d018a516c2258a470386584c5f2830104cd0016035800500a2099471d84330d09014635384372bfa2124028400580d613041c2800300c610dc18181df012e00141978b6d1cba03c4ae78a952e32182406c406b80d6020c21b800280d71a9c3528099003a01aa027c04f27de01ba04cc40f00261eac38a87190e22156416c850f041619c4339809904ce0994189800f0bbe0344219953b037a162c1208315083d026638a80130e22143c1058673081e1c6416c855900c610dc04c85df0a3e01ba041c003012e5c4c09b804327cd013e02785590d4e03bc041826104bd013e2ac80831c9a013a041c01d059e0db2027c5591b8a156c009804f0e76000c85d80e329ae06d422583630059013e009825f062601bc1b68083009e050c0a840b7802601b4b7180570186147a055c6a700d500b612f802c8153102cb2040a782360352052ce1100aa000a04ec19503220c6a04dc5f9028501f63e2859f024101de3158e11289d01d6339827f285a112a012c5ff04420092039c6a5241d01ae077820a80b31a9c907405180c61252026c11b03ba021c1e080890b49012e2409680809302ac05984be807b01dc222402d800200b201dcbdd00fe3dd2015c07f00ad002e009807f03ba046c015803d173e5ab4041808f009200ec701804b161a1bec29987011c2a181c0d494a50536002a025c04900fe00f45cf96ad011e00ec701804a8017002c637403bad5a012403f803d173e023c01d95e1009731ec0008c6307b231ba01dc0490da201fc01e8b9f2d5a023c631802b00e200ec64580b715be1be46468ac1009616342d68c8518de1cf42688683000203749d087628097023c08d95c90a8d012603f803b0c72322a01ec03d005608cc092403d8056046c01e817d02fe029201ec02b0236077401e82330192154c00182330e8a052201dc1230057046c0e0807f06a20e84646803b18f60e1456f811b03ba05142c6804b161a332c6408c110e0e04bc024883d10b624bc637871d01721a0c159837103f61b4436b802b06420b941998337046e034a025c3510b1a01fc1d08c8d072a30f439f803b18f60e1464581c7125e0126405807f18de01fc56f80b9000200ec08d815900e2006c06e84d118c500ee1a8807f15be046c01d80490b6e16b46468c8518de050c1c283950dd21bec61e80b90d060abc134826b00a22faa024c11b038100ee08d81dd291e01fc1a883a1191a0e5461e811b03ba2c34640838515be3044097870700760c8417281c10b5a3214637836f01721a0c4328869055e2164436826904d60cdc1388beb041201f463a403b80fe30441a880010742323408d81dd161a32041c28adf03f600eca7080d518c6163463780b90d0613441598839107a232c40588a301ba50e4248403b83f601fc1a883a1191a0e5461e811b03ba2c341c28adf27aa00ec0cc8b412aca15349f58515008a17dc103403b8b1a16b46428c6f02c602e434182af056609a4135883d17d621b413894a118ea111c279403782360462019c5fd079500b607896810075006e0ee803d005a023c006801f00360e5401981950002106c07890d7226a486c01b80d68067050ca47822f076617cc32683211b8a01d200dc1dd0e02523c03f816506460c6c00d85b8805b01240ee803d291e004c2c081430a3e4f5410382c10bee2ae409f96850422113a00fc01303ba00f402486a1291e01fc4c48b11014a0cac1be8159011e000401693d5062a17bc1839419003e03940cb402d82b2023c000801303ba00f402486a106fa0cac5888989291e01fc01986d1005a070c098813703520c842cb83b30a9213240788196805b004c02481dd007a00b2019c0130092077401e832b04aa00cc0ac808f0002004c0ee803d00921a841be832b1622012c2c14033814a05640478071002601240ee803d065602dc1c286a106fa2c44a47807f02e604c43a281a90066) (q (ReplayFast.packedGroup 5 0x14152813505dd003603894f88017130400386ac800b0034312825d000a172c03f847f00020f9c1c6824c800b09742e5801316fe002c5ef8011000e1a6404a847f023607740028087017a030407d810f28ee3174098859d0092183c26782668023002c5ef8007121100162e5862507ce07640008004801709742e58001017e002c00681d90c4a0f9c002c0b900f9000e0068011000e000c2608005087654ec22180170032011c19481e900025a0417983b4802f000c26080808023001c00184c1000a1a5c45f86b10fa20ca421d40078006130400280070d2e004425e4007800e223400140078a0a000e00680030d2e001400384bf0023032c06380130136015a003c0310ce2082a001c0310006003c008400385c21a9c3528003000e11b43d580110e8a53b40c5819502fe028c0e6809c8023015c009800305c2003408d807f041638440a184eb0ce202d40f940078006005c353800718260b842c986a5000a004c275808b010a004433886b307e2397c0f58e050a3a082c20e87470b0e0ac436a828308d5004600686a7000e304c00082e10d4a004c726847b002203c403d40119c9a38440038011295d005e001804f0006005c01d84ea8007000c00e844f04ce24d425994e100450076018801d005613aa00ec0050881005e22780a70045004629a9386800b00340128017000a00442728021003a2004a764021802e00bc008ce4d0022516c0108418805f13945f280110026000c19e8267088a0994345805300ee584c019860a804b004434b892528b60086031836c8023005ca9d8013081e101c20080110d121a1c270850f05e201cc0f482c52d01004600b8011000a003c00ec03700ad004600280171b4e103c0088481080254ec1918001023600740f4805900e61ce4b4d86b0803b369c207804a8023049c00b8005002204dc0a54011800a00443168629064500460088007002e38440088005011a0074007802300c9007600b8013000a004421b8401003a397c35f8be50711004600e80171b4e10042038013067a029412b8069004210cc012801107d207e2012c005002e54ec200800327f6101c19e80910026095c6d38069004210cc00c802f1cbe10242078001004a03cc36380ad09ae003c131402f848a231c0338366804b01ac23381e88043005c002844506da00f43538a8f005e51dc030401d802e101c00984ff003a008419e80a50d1619c422681bb037a03441b6402187ae16b42a3401d82b2537c21b8be4802f001400b8003003a2db4b80804321760c8c39185aa803b007400b80032e02010c0f682cf0222018c39d80130d121f4434381ad0e8e211c21e84ee803b) (ReplayFast.packedGroup 4 0x10bc0068003001e011414f400f801a000c14f80570236003402b81dd009a51b454782070a1217dc02f400d801e002c001874504be0f7c27d400b80160104a7f87b1000617aa005c7b100064d2a003c00500060452002c00700061f74002803528de13a425986ab0152097c0f2842d1f060fb40ab400589d2079c3ee8003089e56643558dc50956068c9018004800f000c3564005800a004400c8021001a005c0058007003a2f7c0ec8135000213e44758595101201c407080bd01f50076aa6946e802f003400e80190022001409c8bf2801b008400e82e9000a006409a8011000202fc005800d03ae005c0388089033a202443a9351070a077412a804c802f005c00c400d85d2000463181d90bae23ac404800d01c1008600e800515a62bb400580012c6e15941c68acf08fa2bc200ec07f003300440038005064a057c399964f003a2b4c5a281d100420ff462e80930031008600e8c6515a6593c002801102be1ccc476836a803b593c002801102be1ccc000800b06be0074174836b017202c200ec35f03ae002cb2780050022057c3998007064a0ff40d880198d2202fc1198007000202e44698803107e229448f82bb298e541c104805b0c8a085c134844726ca23ec00c800f0966009a00cc23304c600ec2f496270521005e2ca80048023))) (q (ReplayFast.packedGroup 2 0xc25986151eb200e4013809f07ca21f490f91c3001244d200bc011001e0034005844f00064d3c18984b300024d3c0f88383060e005c00c8079047a184200cc001238e3f7c14b9160802f00041074011801e0c540068003269e003c008832f0016015c2b487988023003c18a800b04bd003e00580570006) (q (ReplayFast.packedGroup 1 0x113c2c685b70052302400a86b8800f046c00d40038026000c086400189ba001c2278057002e0044007800d001600040168307062600b40a1939304fe) (ReplayFast.packedGroup 0 0x4b5680568003015c000808f03ba046c0019685000a01c4003801f291e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36145 : (runProg 6 (evenMask 217) (s36145,get4 s36145 0) p36145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h72 h78 h86 h88 h90 h92 h102 h108 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z6974 u92 92),(R u1 Z3 1)⟩,⟨(R Z888 u26 26),Z4522,(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z888 u26 26)⟩,⟨Z1796,Z5499,Z1796,Z1796⟩,⟨(R u113 Z2532 113),Z6336,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z167,Z3635,(R Z7112 u92 92),Z167⟩,⟨(R Z1074 u86 86),Z4732,Z7693,(R Z1074 u86 86)⟩,⟨Z1938,Z5739,Z1938,Z1938⟩,⟨Z2753,(R (R Z6515 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z459,Z3799,Z7263,Z459⟩,⟨Z1274,(R Z4881 u72 72),Z7807,Z1274⟩,⟨Z2112,(R (R Z5935 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u63 Z3023 63),(R (R Z6683 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u78 Z707 78),Z4084,(R Z7427 u92 92),(R u78 Z707 78)⟩,⟨Z1497,(R Z5238 u102 102),Z1497,Z1497⟩,⟨Z2339,Z6110,Z2339,Z2339⟩,⟨Z3222,(R Z6853 u116 116),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R (R Z6996 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z952,Z4560,(R Z7562 u88 88),Z952⟩,⟨Z1822,(R Z5618 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2548 49),(R Z6380 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3675,(R (R Z7153 u44 44) u108 108),(R u1 Z213 1)⟩,⟨(R u22 Z1091 22),(R Z4777 u72 72),(R (R Z7713 u44 44) u108 108),(R u22 Z1091 22)⟩,⟨Z2001,Z5763,Z2001,Z2001⟩,⟨(R u127 Z2850 127),Z6555,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z500,Z3863,(R Z7293 u88 88),Z500⟩,⟨(R (R u90 Z1338 90) u92 92),Z4931,(R (R (R Z7843 u44 44) u108 108) u116 116),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2145,Z5988,Z2145,Z2145⟩,⟨Z3080,(R Z6719 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u78 Z723 78),Z4238,Z7461,(R u78 Z723 78)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z5266,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨Z2365,Z6163,Z2365,Z2365⟩,⟨(R u127 Z3248 127),Z6899,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,(R (R Z7030 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z978,(R Z4608 u102 102),(R (R Z7640 u92 92) u116 116),Z978⟩,⟨(R (R Z1868 u108 108) u116 116),Z5662,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u49 Z2606 49),Z6428,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3704,(R Z7190 u92 92),(R u15 Z309 15)⟩,⟨Z1167,(R Z4811 u72 72),Z7740,Z1167⟩,⟨Z2030,(R Z5796 u102 102),Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z6587,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3915,(R (R (R Z7338 u44 44) u92 92) u108 108),(R u79 Z557 79)⟩,⟨(R Z1388 u92 92),Z5000,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2181,Z6036,Z2181,Z2181⟩,⟨(R u63 Z3140 63),(R Z6767 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4356,(R Z7494 u88 88),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),Z5297,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6219,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z6921,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7071,(R u65 Z117 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4658,(R (R (R Z7668 u44 44) u92 92) u108 108),(R (R Z1019 u88 88) u116 116)⟩,⟨(R Z1920 u102 102),Z5712,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2672 u56 56),(R Z6464 u92 92),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z378,Z3746,(R Z7227 u92 92),Z378⟩,⟨Z1199,(R Z4857 u72 72),Z7765,Z1199⟩,⟨(R Z2056 u56 56),Z5833,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2992,(R (R Z6654 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4016 u72 72) u102 102),(R Z7398 u88 88),(R u15 Z632 15)⟩,⟨Z1447,(R Z5024 u102 102),Z1447,Z1447⟩,⟨(R Z2237 u108 108),Z6071,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3197,(R (R (R Z6824 u44 44) u92 92) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4470,(R Z7515 u88 88),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1735,(R Z5455 u102 102),Z1735,Z1735⟩,⟨Z2504,(R Z6302 u92 92),Z2504,Z2504⟩,⟨(R u127 Z3300 127),(R (R Z6947 u88 88) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3395,(R Z6980 u92 92),(R u1 Z9 1)⟩,⟨Z917,Z4530,(R Z7542 u88 88),Z917⟩,⟨Z1800,Z5598,Z1800,Z1800⟩,⟨(R u113 Z2536 113),Z6348,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z181,Z3642,(R Z7117 u92 92),Z181⟩,⟨(R u22 Z1079 22),(R Z4740 u72 72),Z7697,(R u22 Z1079 22)⟩,⟨Z1942,Z5746,Z1942,Z1942⟩,⟨(R u120 Z2790 120),Z6526,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z483 u26 26),Z3823,Z7270,(R Z483 u26 26)⟩,⟨(R u90 Z1320 90),(R Z4887 u72 72),Z7813,(R u90 Z1320 90)⟩,⟨Z2121,Z5958,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R (R Z6687 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u78 Z711 78),Z4096,(R Z7432 u92 92),(R u78 Z711 78)⟩,⟨Z1504,Z5245,Z1504,Z1504⟩,⟨Z2345,Z6126,Z2345,Z2345⟩,⟨Z3226,(R (R (R Z6875 u44 44) u108 108) u116 116),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R (R Z7004 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z964,Z4574,(R (R (R Z7573 u44 44) u92 92) u108 108),Z964⟩,⟨Z1830,Z5634,Z1830,Z1830⟩,⟨(R u113 Z2572 113),(R Z6387 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3683,(R (R Z7165 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u22 Z1095 22),(R Z4782 u72 72),(R (R Z7723 u44 44) u108 108),(R u22 Z1095 22)⟩,⟨Z2007,Z5772,Z2007,Z2007⟩,⟨(R u120 (R Z2906 u116 116) 120),Z6563,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z512,Z3873,(R (R Z7302 u44 44) u108 108),Z512⟩,⟨Z1344,Z4955,(R (R (R Z7847 u44 44) u108 108) u116 116),Z1344⟩,⟨Z2155,Z6006,Z2155,Z2155⟩,⟨(R Z3092 u44 44),Z6731,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z730 15),Z4320,Z7472,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5275,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u78 Z2378 78),Z6192,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 Z3252 127),(R Z6905 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,Z7043,(R u65 Z66 65)⟩,⟨Z982,(R Z4620 u102 102),(R Z7645 u92 92),Z982⟩,⟨Z1873,(R Z5678 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2633 113),Z6434,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3718,(R (R Z7197 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R Z4831 u72 72),Z7744,(R Z1179 u88 88)⟩,⟨Z2035,(R Z5801 u102 102),Z2035,Z2035⟩,⟨(R u113 Z2955 113),Z6608,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z588 u44 44),(R Z3982 u72 72),(R (R Z7348 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1393,Z5004,Z1393,Z1393⟩,⟨(R Z2185 u108 108),Z6050,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3154 127),Z6782,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4422,(R (R Z7501 u88 88) u92 92),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5305,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6232,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z6933,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,Z7081,(R u65 Z128 65)⟩,⟨Z1023,Z4676,(R Z7677 u92 92),Z1023⟩,⟨Z1926,(R Z5717 u102 102),Z1926,Z1926⟩,⟨(R u49 Z2707 49),(R (R (R Z6475 u44 44) u92 92) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3760,(R Z7237 u92 92),(R u1 Z415 1)⟩,⟨Z1248,(R Z4861 u72 72),(R (R Z7777 u44 44) u108 108),Z1248⟩,⟨(R u120 Z2073 120),Z5846,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u90 Z3001 90),Z6660,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4030 u72 72),(R Z7404 u88 88),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1464,Z5034,Z1464,Z1464⟩,⟨Z2295,(R (R Z6082 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3201,Z6830,Z3201,Z3201⟩⟩,⟨⟨Z811,(R Z4480 u102 102),(R Z7520 u88 88),Z811⟩,⟨Z1753,Z5459,Z1753,Z1753⟩,⟨(R u49 Z2514 49),Z6311,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z6951 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z6985,(R u65 Z21 65)⟩,⟨Z937,Z4538,(R (R Z7549 u88 88) u116 116),Z937⟩,⟨Z1812,Z5604,Z1812,Z1812⟩,⟨(R u113 Z2540 113),(R Z6358 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3654,Z7129,(R Z188 u72 72)⟩,⟨(R u22 Z1083 22),(R Z4749 u72 72),Z7703,(R u22 Z1083 22)⟩,⟨Z1950,(R Z5753 u102 102),Z1950,Z1950⟩,⟨(R u63 Z2826 63),Z6535,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z488 90),Z3847,Z7277,(R u90 Z488 90)⟩,⟨(R u90 Z1324 90),(R Z4894 u72 72),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u90 Z1324 90)⟩,⟨Z2133,Z5972,Z2133,Z2133⟩,⟨(R u127 Z3056 127),Z6700,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4194,Z7437,(R u78 Z715 78)⟩,⟨(R u78 Z1529 78),Z5252,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2350,Z6139,Z2350,Z2350⟩,⟨(R u63 Z3234 63),Z6886,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7012,(R u1 Z38 1)⟩,⟨Z969,(R Z4590 u102 102),(R (R Z7625 u44 44) u108 108),Z969⟩,⟨(R Z1843 u44 44),Z5646,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2576 113),(R Z6400 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3690,(R Z7171 u116 116),(R u65 Z238 65)⟩,⟨(R u22 Z1101 22),(R Z4802 u72 72),(R Z7727 u116 116),(R u22 Z1101 22)⟩,⟨Z2016,Z5784,Z2016,Z2016⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),Z6570,(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z539 79),Z3879,(R Z7309 u88 88),(R u79 Z539 79)⟩,⟨Z1363,Z4980,Z1363,Z1363⟩,⟨Z2167,(R (R Z6012 u44 44) u108 108),Z2167,Z2167⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6750 u88 88),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z742 79),Z4332,(R (R Z7481 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5279 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2386,Z6203,Z2386,Z2386⟩,⟨(R u127 Z3256 127),Z6909,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R Z7054 u88 88),(R u65 Z70 65)⟩,⟨Z986,Z4632,(R Z7650 u92 92),Z986⟩,⟨Z1896,Z5691,Z1896,Z1896⟩,⟨(R Z2645 u116 116),Z6444,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z365,Z3733,(R (R Z7203 u88 88) u92 92),Z365⟩,⟨(R u22 Z1184 22),(R Z4848 u72 72),(R Z7751 u116 116),(R u22 Z1184 22)⟩,⟨Z2043,(R Z5809 u102 102),Z2043,Z2043⟩,⟨Z2965,Z6615,Z2965,Z2965⟩⟩,⟨⟨Z602,(R Z3998 u72 72),(R (R Z7357 u44 44) u108 108),Z602⟩,⟨Z1402,Z5010,Z1402,Z1402⟩,⟨Z2189,Z6059,Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z6791,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4436 u102 102),(R (R Z7506 u88 88) u92 92),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5312,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u44 44),(R (R Z6274 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6937,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z7088 u88 88),Z141⟩,⟨(R u22 Z1032 22),Z4694,(R (R (R Z7681 u44 44) u92 92) u108 108),(R u22 Z1032 22)⟩,⟨Z1930,(R Z5723 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2732 113),(R (R Z6482 u92 92) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R Z7245 u116 116),(R u65 Z440 65)⟩,⟨(R Z1259 u26 26),(R Z4867 u72 72),(R (R (R Z7788 u44 44) u108 108) u116 116),(R Z1259 u26 26)⟩,⟨Z2086,Z5858,Z2086,Z2086⟩,⟨(R u90 Z3006 90),Z6672,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4044 u72 72),(R Z7410 u88 88),(R u79 Z658 79)⟩,⟨Z1471,Z5050,Z1471,Z1471⟩,⟨Z2319,Z6088,Z2319,Z2319⟩,⟨Z3211,Z6837,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4496,(R Z7524 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1762,(R Z5464 u102 102),Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6320,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R (R Z6956 u88 88) u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R Z6989 u116 116),(R u65 Z25 65)⟩,⟨Z948,Z4550,(R (R (R Z7557 u44 44) u88 88) u108 108),Z948⟩,⟨Z1817,Z5610,Z1817,Z1817⟩,⟨(R u49 Z2544 49),(R Z6364 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3666,(R (R Z7147 u44 44) u108 108),(R Z193 u72 72)⟩,⟨(R u22 Z1087 22),(R Z4773 u72 72),Z7708,(R u22 Z1087 22)⟩,⟨Z1981,(R Z5757 u102 102),Z1981,Z1981⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6548,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u78 Z496 78),Z3858,(R (R Z7285 u44 44) u108 108),(R u78 Z496 78)⟩,⟨(R u90 Z1334 90),Z4926,(R (R Z7835 u44 44) u108 108),(R u90 Z1334 90)⟩,⟨Z2141,Z5978,Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z6713,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4220 u102 102),Z7446,(R u78 Z719 78)⟩,⟨(R u78 Z1536 78),Z5261,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2356,(R (R Z6152 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u63 Z3239 63),Z6891,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3530,Z7020,(R u1 Z42 1)⟩,⟨Z973,(R Z4600 u102 102),(R Z7635 u92 92),Z973⟩,⟨Z1857,Z5655,Z1857,Z1857⟩,⟨(R u49 Z2595 49),Z6412,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3697,(R (R Z7183 u44 44) u108 108),(R u22 Z263 22)⟩,⟨Z1150,(R Z4806 u72 72),Z7733,Z1150⟩,⟨Z2025,(R Z5791 u102 102),Z2025,Z2025⟩,⟨(R u49 Z2921 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,(R Z7319 u88 88),(R u79 Z550 79)⟩,⟨Z1381,Z4984,Z1381,Z1381⟩,⟨Z2171,Z6028,Z2171,Z2171⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),Z6757,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z746 79),Z4340,Z7488,(R u79 Z746 79)⟩,⟨Z1629,(R Z5284 u102 102),Z1629,Z1629⟩,⟨(R Z2395 u102 102),(R (R Z6213 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3260 127),Z6915,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R (R Z7063 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z990,Z4646,(R Z7658 u92 92),Z990⟩,⟨Z1913,Z5707,Z1913,Z1913⟩,⟨(R Z2668 u56 56),(R Z6454 u92 92),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z374,Z3739,(R (R Z7212 u88 88) u116 116),Z374⟩,⟨Z1190,(R Z4852 u72 72),(R (R (R Z7760 u44 44) u108 108) u116 116),Z1190⟩,⟨Z2052,(R Z5816 u102 102),Z2052,Z2052⟩,⟨Z2986,Z6624,Z2986,Z2986⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4006 u72 72),(R (R (R Z7389 u44 44) u108 108) u116 116),(R (R Z615 u92 92) u108 108)⟩,⟨Z1412,Z5017,Z1412,Z1412⟩,⟨Z2229,Z6064,Z2229,Z2229⟩,⟨Z3188,(R (R Z6803 u88 88) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z767 15),Z4452,(R (R Z7510 u88 88) u92 92),(R u15 Z767 15)⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨Z2494,(R Z6294 u88 88),Z2494,Z2494⟩,⟨(R u127 Z3296 127),(R Z6943 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z161,Z3619,(R Z7093 u88 88),Z161⟩,⟨Z1069,Z4708,Z7688,Z1069⟩,⟨Z1934,Z5731,Z1934,Z1934⟩,⟨(R u113 Z2743 113),Z6498,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R Z7254 u116 116),(R u65 Z449 65)⟩,⟨(R u90 Z1265 90),(R (R Z4874 u72 72) u102 102),(R (R Z7803 u44 44) u108 108),(R u90 Z1265 90)⟩,⟨Z2107,Z5868,Z2107,Z2107⟩,⟨(R u90 Z3010 90),(R (R (R Z6678 u44 44) u108 108) u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u78 Z703 78),Z4064,(R Z7423 u92 92),(R u78 Z703 78)⟩,⟨Z1491,Z5216,Z1491,Z1491⟩,⟨Z2328,Z6098,Z2328,Z2328⟩,⟨Z3217,(R Z6845 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4512,(R (R Z7528 u88 88) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1783,(R Z5477 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2528 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R (R Z6966 u44 44) u108 108),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3392,(R Z6975 u92 92),(R u1 Z4 1)⟩,⟨(R u90 Z904 90),Z4524,(R (R Z7536 u88 88) u116 116),(R u90 Z904 90)⟩,⟨Z1797,Z5502,Z1797,Z1797⟩,⟨(R u113 Z2533 113),(R Z6338 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z175,Z3637,(R (R (R Z7113 u44 44) u92 92) u108 108),Z175⟩,⟨Z1075,(R Z4734 u72 72),(R Z7694 u116 116),Z1075⟩,⟨Z1939,Z5741,Z1939,Z1939⟩,⟨(R u22 Z2773 22),(R (R Z6516 u44 44) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z463,Z3800,Z7266,Z463⟩,⟨Z1280,(R Z4882 u72 72),(R (R Z7808 u44 44) u108 108),Z1280⟩,⟨Z2113,(R Z5943 u116 116),Z2113,Z2113⟩,⟨(R u63 Z3024 63),(R (R Z6684 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4086 u102 102),(R (R (R Z7429 u44 44) u92 92) u108 108),(R u78 Z708 78)⟩,⟨Z1499,Z5240,Z1499,Z1499⟩,⟨Z2342,(R Z6114 u88 88),Z2342,Z2342⟩,⟨Z3223,(R (R Z6864 u44 44) u108 108),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z6997,(R u65 Z30 65)⟩,⟨Z953,Z4564,(R Z7563 u88 88),Z953⟩,⟨Z1824,(R Z5621 u102 102),Z1824,Z1824⟩,⟨(R u49 Z2549 49),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R (R Z7158 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u22 Z1092 22),(R Z4778 u72 72),(R Z7715 u116 116),(R u22 Z1092 22)⟩,⟨Z2002,Z5764,Z2002,Z2002⟩,⟨(R u127 Z2852 127),Z6556,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z501 90),Z3864,Z7294,(R u90 Z501 90)⟩,⟨(R (R u90 Z1340 90) u92 92),Z4933,(R (R Z7844 u44 44) u108 108),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2146,Z5990,Z2146,Z2146⟩,⟨Z3082,Z6720,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z726 15),Z4248,(R (R Z7463 u44 44) u108 108),(R u15 Z726 15)⟩,⟨Z1553,Z5267,Z1553,Z1553⟩,⟨Z2369,Z6174,Z2369,Z2369⟩,⟨(R u127 Z3249 127),Z6900,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z7032,(R u65 Z63 65)⟩,⟨Z979,(R Z4616 u102 102),(R Z7641 u92 92),Z979⟩,⟨(R (R Z1869 u108 108) u116 116),Z5670,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u49 Z2607 49),(R (R Z6430 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3706,Z7191,(R u15 Z320 15)⟩,⟨Z1168,(R Z4812 u72 72),Z7741,Z1168⟩,⟨Z2031,(R Z5797 u102 102),Z2031,Z2031⟩,⟨(R u113 Z2947 113),Z6588,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z562,Z3930,(R (R Z7340 u92 92) u116 116),Z562⟩,⟨(R Z1389 u92 92),Z5001,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2182,Z6042,Z2182,Z2182⟩,⟨(R u127 Z3151 127),Z6768,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4364,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u79 Z751 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5299,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6220,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R (R Z7077 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4660,(R Z7669 u92 92),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1922 u102 102),Z5713,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2673 u56 56),(R Z6472 u92 92),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z379,Z3756,(R (R (R Z7233 u44 44) u92 92) u108 108),Z379⟩,⟨(R Z1207 u56 56),(R Z4858 u72 72),(R Z7766 u116 116),(R Z1207 u56 56)⟩,⟨Z2061,Z5839,Z2061,Z2061⟩,⟨(R u90 Z2995 90),(R (R Z6655 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4018 u72 72),(R (R Z7399 u88 88) u92 92),(R u15 Z634 15)⟩,⟨Z1452,(R Z5025 u102 102),Z1452,Z1452⟩,⟨(R Z2238 u108 108),Z6076,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3198,(R (R Z6826 u92 92) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z790 79),Z4472,(R Z7516 u88 88),(R u79 Z790 79)⟩,⟨Z1736,Z5456,Z1736,Z1736⟩,⟨(R Z2505 u108 108),Z6306,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3317,(R Z6948 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,(R Z6981 u92 92),(R u1 Z18 1)⟩,⟨Z922,Z4532,(R Z7544 u88 88),Z922⟩,⟨Z1801,(R Z5599 u102 102),Z1801,Z1801⟩,⟨(R u113 Z2537 113),(R Z6350 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z182,Z3645,Z7118,Z182⟩,⟨(R u22 Z1080 22),(R Z4741 u72 72),Z7698,(R u22 Z1080 22)⟩,⟨Z1943,Z5748,Z1943,Z1943⟩,⟨(R (R Z2804 u86 86) u102 102),Z6530,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3830,(R (R Z7273 u44 44) u108 108),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1321 90),(R Z4888 u72 72),Z7814,(R u90 Z1321 90)⟩,⟨Z2122,Z5962,Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R (R Z6688 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u78 Z712 78),Z4104,Z7434,(R u78 Z712 78)⟩,⟨(R u22 Z1509 22),Z5246,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2347,Z6130,Z2347,Z2347⟩,⟨Z3227,(R (R Z6876 u44 44) u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7007,Z35⟩,⟨Z965,Z4576,(R (R Z7583 u44 44) u108 108),Z965⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨(R u113 Z2573 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R (R Z7166 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u22 Z1096 22),(R Z4783 u72 72),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u22 Z1096 22)⟩,⟨Z2009,Z5773,Z2009,Z2009⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z6564,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u15 Z518 15),Z3874,Z7305,(R u15 Z518 15)⟩,⟨Z1349,Z4956,(R (R Z7848 u44 44) u108 108),Z1349⟩,⟨Z2156,Z6008,Z2156,Z2156⟩,⟨(R Z3094 u44 44),(R (R Z6743 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z737 15),Z4322,(R (R Z7474 u44 44) u108 108),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5276,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2380,Z6194,Z2380,Z2380⟩,⟨(R u127 Z3253 127),Z6906,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,Z7046,(R u65 Z67 65)⟩,⟨Z983,Z4624,(R Z7646 u92 92),Z983⟩,⟨Z1892,(R Z5679 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2634 113),Z6436,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3719,(R Z7199 u116 116),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R Z4836 u72 72),Z7746,(R Z1180 u88 88)⟩,⟨Z2037,(R Z5802 u102 102),Z2037,Z2037⟩,⟨(R u113 Z2956 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z590 u44 44),(R Z3984 u72 72),(R Z7350 u116 116),(R Z590 u44 44)⟩,⟨Z1399,Z5005,Z1399,Z1399⟩,⟨(R Z2186 u108 108),(R Z6054 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3162 127),Z6785,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4426,(R (R Z7502 u88 88) u92 92),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5306,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6245 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6934 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R (R Z7083 u88 88) u92 92),(R u65 Z129 65)⟩,⟨(R u22 Z1025 22),Z4678,(R (R (R Z7678 u44 44) u92 92) u108 108),(R u22 Z1025 22)⟩,⟨Z1927,(R Z5718 u102 102),Z1927,Z1927⟩,⟨(R u49 Z2719 49),(R (R (R Z6476 u44 44) u92 92) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3761,Z7238,(R u1 Z426 1)⟩,⟨Z1251,(R Z4863 u72 72),(R Z7779 u116 116),Z1251⟩,⟨(R (R Z2078 u72 72) u102 102),Z5848,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3002,(R Z6662 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4032 u72 72),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1468,Z5040,Z1468,Z1468⟩,⟨Z2300,(R (R Z6083 u44 44) u108 108),Z2300,Z2300⟩,⟨Z3202,Z6832,Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4482,(R Z7521 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1759 u102 102),Z5460,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2515 49),Z6312,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3322,(R Z6952 u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z6986,(R u65 Z22 65)⟩,⟨Z939,Z4540,(R (R (R Z7552 u44 44) u88 88) u108 108),Z939⟩,⟨Z1813,Z5606,Z1813,Z1813⟩,⟨Z2541,(R Z6360 u88 88),Z2541,Z2541⟩⟩,⟨⟨(R Z189 u72 72),Z3661,(R (R Z7132 u44 44) u108 108),(R Z189 u72 72)⟩,⟨(R u22 Z1084 22),(R Z4769 u72 72),Z7704,(R u22 Z1084 22)⟩,⟨Z1977,(R Z5754 u102 102),Z1977,Z1977⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6539,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z489,Z3848,(R (R Z7278 u44 44) u108 108),Z489⟩,⟨(R u90 Z1331 90),(R Z4897 u72 72),(R (R Z7826 u44 44) u108 108),(R u90 Z1331 90)⟩,⟨Z2134,(R Z5974 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3057 127),(R Z6702 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u78 Z716 78),Z4204,(R (R Z7439 u44 44) u108 108),(R u78 Z716 78)⟩,⟨Z1530,Z5258,Z1530,Z1530⟩,⟨Z2351,Z6147,Z2351,Z2351⟩,⟨(R u63 Z3235 63),(R Z6887 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7014,(R u1 Z39 1)⟩,⟨Z970,(R Z4592 u102 102),(R (R Z7626 u44 44) u108 108),Z970⟩,⟨Z1845,Z5648,Z1845,Z1845⟩,⟨(R u113 Z2577 113),(R Z6402 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R Z7176 u92 92),(R u65 Z239 65)⟩,⟨(R u22 Z1102 22),(R Z4803 u72 72),Z7728,(R u22 Z1102 22)⟩,⟨Z2019,Z5788,Z2019,Z2019⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),Z6571,(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z543 79),Z3880,(R Z7310 u88 88),(R u79 Z543 79)⟩,⟨Z1364,Z4981,Z1364,Z1364⟩,⟨Z2168,(R Z6018 u116 116),Z2168,Z2168⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6752 u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4334 u102 102),(R (R Z7482 u44 44) u108 108),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5280 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u78 Z2387 78),Z6204,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u127 Z3257 127),Z6910,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R Z7056 u92 92),(R u65 Z71 65)⟩,⟨Z987,Z4634,(R Z7651 u92 92),Z987⟩,⟨Z1897,Z5694,Z1897,Z1897⟩,⟨Z2655,Z6448,Z2655,Z2655⟩⟩,⟨⟨Z366,Z3735,(R Z7204 u88 88),Z366⟩,⟨(R u22 Z1185 22),(R Z4849 u72 72),(R (R Z7754 u44 44) u108 108),(R u22 Z1185 22)⟩,⟨Z2045,(R Z5810 u102 102),Z2045,Z2045⟩,⟨Z2971,Z6616,Z2971,Z2971⟩⟩,⟨⟨(R Z612 u92 92),(R Z4000 u72 72),Z7361,(R Z612 u92 92)⟩,⟨Z1403,Z5011,Z1403,Z1403⟩,⟨(R Z2211 u44 44),Z6060,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z6794 u88 88) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4440,(R (R (R (R Z7507 u44 44) u88 88) u92 92) u108 108),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2477 u44 44),(R (R Z6275 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3293 127),Z6938,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z158,Z3616,(R (R (R Z7090 u44 44) u88 88) u108 108),Z158⟩,⟨Z1063,Z4696,(R (R Z7685 u92 92) u116 116),Z1063⟩,⟨Z1931,(R Z5724 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2733 113),(R Z6486 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,Z7246,(R u65 Z441 65)⟩,⟨(R Z1260 u26 26),(R (R Z4868 u72 72) u102 102),(R (R Z7790 u44 44) u108 108),(R Z1260 u26 26)⟩,⟨Z2087,Z5859,Z2087,Z2087⟩,⟨(R u90 Z3007 90),(R (R Z6674 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4046 u72 72),(R Z7411 u92 92),(R u79 Z659 79)⟩,⟨Z1478,Z5052,Z1478,Z1478⟩,⟨Z2321,(R Z6090 u116 116),Z2321,Z2321⟩,⟨Z3212,Z6839,Z3212,Z3212⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4498,(R Z7525 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1763 u102 102),Z5469,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2525 113),Z6323,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R Z6957 u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,Z6990,(R u65 Z26 65)⟩,⟨Z949,Z4552,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z949⟩,⟨Z1818,Z5613,Z1818,Z1818⟩,⟨(R u49 Z2545 49),(R Z6366 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3670,Z7148,Z194⟩,⟨(R u22 Z1088 22),(R Z4774 u72 72),(R Z7709 u116 116),(R u22 Z1088 22)⟩,⟨Z1989,(R Z5759 u102 102),Z1989,Z1989⟩,⟨(R u127 Z2846 127),(R (R Z6550 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3859,(R (R Z7286 u44 44) u108 108),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1335 90) u92 92),Z4927,(R (R Z7836 u44 44) u108 108),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2142,Z5980,Z2142,Z2142⟩,⟨Z3068,Z6714,Z3068,Z3068⟩⟩,⟨⟨(R u78 Z720 78),Z4224,(R (R Z7448 u44 44) u108 108),(R u78 Z720 78)⟩,⟨(R u90 (R u78 Z1538 78) 90),Z5262,(R u90 (R u78 Z1538 78) 90),(R u90 (R u78 Z1538 78) 90)⟩,⟨Z2359,Z6154,Z2359,Z2359⟩,⟨(R u63 Z3241 63),Z6893,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R (R Z7027 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z974,(R Z4602 u102 102),(R Z7636 u92 92),Z974⟩,⟨(R (R Z1865 u108 108) u116 116),Z5658,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2596 49),Z6414,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3699,(R Z7185 u116 116),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1153,(R Z4807 u72 72),Z7734,Z1153⟩,⟨Z2027,(R Z5792 u102 102),Z2027,Z2027⟩,⟨(R u49 Z2932 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3884,(R Z7320 u92 92),(R u79 Z551 79)⟩,⟨Z1382,Z4987,Z1382,Z1382⟩,⟨Z2172,Z6030,Z2172,Z2172⟩,⟨Z3124,(R (R Z6759 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z747 79),Z4344,(R (R Z7489 u88 88) u92 92),(R u79 Z747 79)⟩,⟨Z1630,Z5288,Z1630,Z1630⟩,⟨Z2401,(R (R Z6214 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z6916,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,Z7067,(R u1 Z104 1)⟩,⟨Z999,Z4648,(R Z7660 u92 92),Z999⟩,⟨Z1917,(R Z5708 u102 102),Z1917,Z1917⟩,⟨(R Z2669 u56 56),(R Z6456 u92 92),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨Z375,Z3741,(R Z7213 u88 88),Z375⟩,⟨(R u22 Z1193 22),(R Z4853 u72 72),(R (R Z7761 u44 44) u108 108),(R u22 Z1193 22)⟩,⟨(R Z2053 u56 56),Z5821,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2989 u26 26),Z6628,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4008 u72 72),(R (R Z7390 u44 44) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1413,Z5019,Z1413,Z1413⟩,⟨Z2230,Z6066,Z2230,Z2230⟩,⟨Z3194,(R Z6804 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z768 15),Z4456,(R (R Z7511 u88 88) u92 92),(R u15 Z768 15)⟩,⟨Z1729,Z5447,Z1729,Z1729⟩,⟨(R Z2501 u108 108),(R Z6296 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3297 127),Z6944,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z164,Z3620,(R Z7094 u88 88),Z164⟩,⟨(R Z1070 u86 86),Z4716,Z7689,(R Z1070 u86 86)⟩,⟨Z1935,Z5734,Z1935,Z1935⟩,⟨(R u113 Z2744 113),Z6504,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3793,Z7255,(R u65 Z450 65)⟩,⟨(R u90 Z1267 90),(R (R Z4875 u72 72) u102 102),Z7804,(R u90 Z1267 90)⟩,⟨Z2108,Z5871,Z2108,Z2108⟩,⟨(R u90 Z3011 90),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u78 Z704 78),Z4074,(R Z7424 u92 92),(R u78 Z704 78)⟩,⟨Z1494,Z5220,Z1494,Z1494⟩,⟨Z2329,Z6100,Z2329,Z2329⟩,⟨Z3218,Z6848,Z3218,Z3218⟩⟩,⟨⟨Z864,Z4516,(R Z7529 u88 88),Z864⟩,⟨Z1786,Z5484,Z1786,Z1786⟩,⟨(R u113 Z2529 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z6971 u92 92),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3393,(R (R (R Z6977 u44 44) u92 92) u108 108),(R u1 Z5 1)⟩,⟨(R u90 Z905 90),Z4526,(R Z7540 u88 88),(R u90 Z905 90)⟩,⟨Z1798,(R Z5589 u102 102),Z1798,Z1798⟩,⟨(R u113 Z2534 113),Z6342,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z176,Z3639,(R (R Z7115 u92 92) u116 116),Z176⟩,⟨(R u22 Z1077 22),(R Z4736 u72 72),Z7695,(R u22 Z1077 22)⟩,⟨Z1940,Z5743,Z1940,Z1940⟩,⟨(R Z2774 u56 56),Z6520,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3810,(R (R Z7267 u44 44) u108 108),(R (R Z480 u14 14) u26 26)⟩,⟨Z1287,(R Z4884 u72 72),(R (R Z7810 u44 44) u108 108),Z1287⟩,⟨Z2115,Z5947,Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R (R Z6685 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4088 u102 102),(R Z7430 u92 92),(R u78 Z709 78)⟩,⟨Z1500,Z5241,Z1500,Z1500⟩,⟨Z2343,Z6118,Z2343,Z2343⟩,⟨Z3224,(R Z6866 u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z6999,(R u65 Z31 65)⟩,⟨Z961,Z4568,(R (R Z7565 u88 88) u116 116),Z961⟩,⟨Z1825,(R Z5623 u102 102),Z1825,Z1825⟩,⟨(R u49 Z2550 49),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,(R (R Z7163 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u22 Z1093 22),(R Z4779 u72 72),(R (R Z7718 u44 44) u108 108),(R u22 Z1093 22)⟩,⟨Z2004,Z5766,Z2004,Z2004⟩,⟨(R u120 Z2888 120),(R Z6558 u116 116),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3866,(R Z7295 u92 92),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1341,Z4935,(R (R Z7845 u44 44) u108 108),Z1341⟩,⟨Z2153,Z5992,Z2153,Z2153⟩,⟨Z3086,(R (R Z6726 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z727 15),Z4252,(R (R Z7469 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5268 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2375,(R Z6180 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3250 127),Z6902,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,(R Z7034 u116 116),(R u65 Z64 65)⟩,⟨Z980,(R Z4618 u102 102),(R Z7643 u92 92),Z980⟩,⟨(R (R Z1870 u108 108) u116 116),Z5671,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u49 Z2610 49),(R (R Z6431 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3710,Z7193,(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),(R Z4827 u72 72),Z7742,(R Z1176 u88 88)⟩,⟨Z2032,(R Z5798 u102 102),Z2032,Z2032⟩,⟨(R u113 Z2952 113),(R Z6590 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z565,Z3971,(R Z7342 u92 92),Z565⟩,⟨(R Z1390 u92 92),Z5002,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2183 u108 108),Z6043,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6776 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4366,(R (R Z7498 u88 88) u116 116),(R u79 Z752 79)⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6222 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z6930,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,Z7078,(R u65 Z126 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z4668,(R (R Z7670 u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z1923,Z5715,Z1923,Z1923⟩,⟨Z2700,(R (R (R Z6473 u44 44) u92 92) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z406,Z3758,(R (R Z7235 u92 92) u116 116),Z406⟩,⟨Z1235,(R (R Z4859 u72 72) u102 102),(R Z7767 u116 116),Z1235⟩,⟨(R u120 Z2062 120),Z5843,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2997,(R (R Z6656 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4020 u72 72),(R Z7400 u88 88),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1453,(R Z5027 u102 102),Z1453,Z1453⟩,⟨(R Z2240 u108 108),Z6079,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3199,(R Z6827 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z791 79),Z4476,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u79 Z791 79)⟩,⟨Z1737,Z5457,Z1737,Z1737⟩,⟨(R u49 Z2509 49),Z6308,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z6949 u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,Z6982,(R u65 Z19 65)⟩,⟨Z925,Z4534,(R Z7545 u88 88),Z925⟩,⟨Z1808,Z5600,Z1808,Z1808⟩,⟨(R u113 Z2538 113),(R (R Z6354 u88 88) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z183,Z3647,(R (R Z7123 u44 44) u108 108),Z183⟩,⟨(R u22 Z1081 22),(R (R Z4742 u72 72) u102 102),(R (R Z7700 u44 44) u108 108),(R u22 Z1081 22)⟩,⟨Z1945,Z5749,Z1945,Z1945⟩,⟨Z2806,Z6532,Z2806,Z2806⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3842,(R Z7275 u116 116),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1322 90),(R Z4889 u72 72),Z7817,(R u90 Z1322 90)⟩,⟨Z2130,Z5964,Z2130,Z2130⟩,⟨(R u127 Z3050 127),Z6695,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u78 Z713 78),Z4108,Z7435,(R u78 Z713 78)⟩,⟨(R u22 Z1515 22),Z5247,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2348,Z6134,Z2348,Z2348⟩,⟨Z3229,(R (R Z6877 u44 44) u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7010,(R u1 Z36 1)⟩,⟨Z966,Z4584,(R (R Z7592 u44 44) u108 108),Z966⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨(R u113 Z2574 113),(R Z6394 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R Z7167 u116 116),(R u65 Z233 65)⟩,⟨(R u22 Z1097 22),(R Z4800 u72 72),(R (R Z7725 u44 44) u108 108),(R u22 Z1097 22)⟩,⟨Z2010,Z5775,Z2010,Z2010⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),Z6566,(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u15 Z519 15),Z3875,(R Z7307 u88 88),(R u15 Z519 15)⟩,⟨Z1355,Z4964,(R Z7852 u116 116),Z1355⟩,⟨(R Z2158 u44 44),(R (R Z6010 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3096 u44 44),Z6748,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z739 15),Z4326,(R (R Z7479 u44 44) u108 108),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5277 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u78 Z2381 78),Z6196,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u127 Z3254 127),Z6907,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3553,(R (R Z7048 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z984,Z4628,(R (R (R Z7647 u44 44) u92 92) u108 108),Z984⟩,⟨Z1893,Z5686,Z1893,Z1893⟩,⟨(R u113 Z2635 113),(R Z6438 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3722,Z7200,(R u79 Z346 79)⟩,⟨Z1181,(R Z4838 u72 72),Z7747,Z1181⟩,⟨Z2039,(R Z5803 u102 102),Z2039,Z2039⟩,⟨(R u113 Z2958 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z591 u44 44),(R Z3990 u72 72),Z7351,(R Z591 u44 44)⟩,⟨Z1400,Z5007,Z1400,Z1400⟩,⟨Z2187,(R Z6056 u92 92),Z2187,Z2187⟩,⟨(R u127 Z3163 127),(R (R Z6788 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4428,(R (R Z7504 u88 88) u92 92),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5308,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,(R Z6247 u92 92),Z2454,Z2454⟩,⟨(R u63 Z3274 63),Z6935,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R Z7085 u88 88),(R u65 Z130 65)⟩,⟨(R u22 Z1027 22),Z4680,(R (R (R (R Z7679 u44 44) u92 92) u108 108) u116 116),(R u22 Z1027 22)⟩,⟨Z1928,(R Z5720 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2727 113),(R Z6478 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7241,(R u65 Z434 65)⟩,⟨Z1254,(R Z4864 u72 72),(R (R Z7782 u44 44) u108 108),Z1254⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨Z3003,Z6667,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z656 79),(R Z4034 u72 72),(R (R Z7408 u88 88) u116 116),(R u79 Z656 79)⟩,⟨Z1469,Z5043,Z1469,Z1469⟩,⟨Z2312,(R (R Z6084 u44 44) u108 108),Z2312,Z2312⟩,⟨Z3203,(R (R Z6834 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4484,(R Z7522 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1760 u102 102),Z5462,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2518 49),Z6314,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R (R Z6987 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z940,Z4546,(R Z7553 u88 88),Z940⟩,⟨Z1814,Z5607,Z1814,Z1814⟩,⟨(R u49 Z2542 49),(R Z6362 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3663,(R Z7134 u116 116),(R Z190 u72 72)⟩,⟨(R u22 Z1085 22),(R Z4771 u72 72),Z7706,(R u22 Z1085 22)⟩,⟨Z1978,(R Z5755 u102 102),Z1978,Z1978⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6540,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3849,(R (R Z7283 u44 44) u108 108),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1332 90),(R Z4899 u72 72),(R (R Z7833 u44 44) u108 108),(R u90 Z1332 90)⟩,⟨Z2135,(R Z5975 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6706 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u78 Z717 78),Z4210,(R Z7441 u116 116),(R u78 Z717 78)⟩,⟨(R u90 (R u78 Z1532 78) 90),(R Z5259 u102 102),(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨Z2353,(R (R Z6150 u44 44) u108 108),Z2353,Z2353⟩,⟨(R u63 Z3237 63),(R Z6889 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,Z7015,(R u1 Z40 1)⟩,⟨Z971,(R Z4596 u102 102),(R Z7633 u92 92),Z971⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨(R Z2593 u116 116),Z6408,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z244,Z3692,Z7177,Z244⟩,⟨Z1129,(R (R Z4804 u72 72) u102 102),(R Z7730 u116 116),Z1129⟩,⟨Z2022,(R Z5789 u102 102),Z2022,Z2022⟩,⟨Z2912,Z6578,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z544 79),Z3881,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u79 Z544 79)⟩,⟨Z1366,(R Z4982 u102 102),Z1366,Z1366⟩,⟨Z2169,Z6022,Z2169,Z2169⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),Z6753,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4336 u102 102),Z7485,(R u79 Z744 79)⟩,⟨Z1606,(R Z5281 u102 102),Z1606,Z1606⟩,⟨(R u78 Z2390 78),Z6211,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3258 127),(R (R Z6912 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3561,Z7058,Z88⟩,⟨Z988,Z4636,(R Z7653 u92 92),Z988⟩,⟨Z1911,Z5698,Z1911,Z1911⟩,⟨Z2656,(R Z6450 u92 92),Z2656,Z2656⟩⟩,⟨⟨Z369,Z3737,(R Z7208 u88 88),Z369⟩,⟨Z1187,(R (R Z4850 u72 72) u102 102),(R Z7756 u116 116),Z1187⟩,⟨Z2048,(R Z5812 u102 102),Z2048,Z2048⟩,⟨Z2977,Z6622,Z2977,Z2977⟩⟩,⟨⟨(R Z613 u108 108),(R Z4002 u72 72),(R (R Z7378 u44 44) u108 108),(R Z613 u108 108)⟩,⟨Z1404,(R Z5012 u102 102),Z1404,Z1404⟩,⟨(R Z2212 u44 44),Z6062,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,(R Z6799 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z765 15),Z4444,(R (R Z7508 u88 88) u92 92),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,(R (R Z6276 u44 44) u108 108),Z2478,Z2478⟩,⟨(R u127 Z3294 127),Z6939,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z159,Z3617,(R Z7091 u88 88),Z159⟩,⟨Z1064,Z4704,(R (R Z7686 u92 92) u116 116),Z1064⟩,⟨Z1932,Z5728,Z1932,Z1932⟩,⟨(R u113 Z2738 113),Z6494,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,Z7250,(R u65 Z446 65)⟩,⟨(R u90 Z1262 90),(R (R Z4869 u72 72) u102 102),(R (R Z7798 u44 44) u108 108),(R u90 Z1262 90)⟩,⟨Z2096,Z5864,Z2096,Z2096⟩,⟨Z3008,(R (R Z6675 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z660 79),(R Z4048 u72 72),(R (R Z7418 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1481,Z5056,Z1481,Z1481⟩,⟨Z2326,Z6094,Z2326,Z2326⟩,⟨Z3214,Z6841,Z3214,Z3214⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4500,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨(R u113 Z2526 113),Z6326,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z6958 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z6991,(R u65 Z27 65)⟩,⟨Z950,(R Z4554 u102 102),(R (R (R Z7559 u44 44) u88 88) u108 108),Z950⟩,⟨Z1819,Z5615,Z1819,Z1819⟩,⟨(R u49 Z2546 49),(R Z6372 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3671,Z7150,(R u1 Z200 1)⟩,⟨(R u22 Z1089 22),(R (R Z4775 u72 72) u102 102),Z7710,(R u22 Z1089 22)⟩,⟨Z1990,(R Z5760 u102 102),Z1990,Z1990⟩,⟨(R u127 Z2847 127),(R (R Z6551 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u78 Z498 78),Z3860,(R Z7290 u116 116),(R u78 Z498 78)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z4928 u102 102),Z7839,(R (R u90 Z1336 90) u92 92)⟩,⟨Z2143,(R Z5982 u92 92),Z2143,Z2143⟩,⟨Z3071,Z6716,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z721 78),Z4228,Z7454,(R u78 Z721 78)⟩,⟨(R u90 Z1539 90),Z5263,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2360,(R Z6158 u116 116),Z2360,Z2360⟩,⟨(R u63 Z3242 63),(R (R Z6896 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R (R (R Z7028 u44 44) u108 108) u116 116),(R u1 Z44 1)⟩,⟨Z975,(R Z4604 u102 102),(R Z7637 u92 92),Z975⟩,⟨(R Z1866 u108 108),Z5659,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2597 49),Z6418,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z300,Z3701,Z7187,Z300⟩,⟨Z1154,(R Z4808 u72 72),(R (R Z7736 u44 44) u108 108),Z1154⟩,⟨Z2028,(R Z5794 u102 102),Z2028,Z2028⟩,⟨(R u113 Z2940 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R Z7332 u92 92),(R u79 Z555 79)⟩,⟨Z1383,Z4989,Z1383,Z1383⟩,⟨Z2179,Z6034,Z2179,Z2179⟩,⟨(R u63 Z3127 63),(R Z6761 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4352,(R Z7490 u88 88),(R u79 Z748 79)⟩,⟨Z1631,Z5294,Z1631,Z1631⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6215 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3262 127),Z6917,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R Z7068 u88 88),(R u65 Z115 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4652,(R (R (R Z7662 u44 44) u92 92) u108 108),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z1918 u102 102),Z5709,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2670 u56 56),(R Z6458 u92 92),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z376,Z3743,(R Z7214 u88 88),Z376⟩,⟨(R u22 Z1194 22),(R Z4854 u72 72),(R (R Z7762 u44 44) u108 108),(R u22 Z1194 22)⟩,⟨(R Z2054 u56 56),Z5824,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z2990 u26 26),(R (R Z6634 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4012 u72 72),(R (R Z7391 u44 44) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1414,(R Z5021 u102 102),Z1414,Z1414⟩,⟨Z2235,Z6067,Z2235,Z2235⟩,⟨Z3195,(R (R Z6813 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4466,(R Z7512 u88 88),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1733,Z5452,Z1733,Z1733⟩,⟨(R Z2502 u108 108),Z6298,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z6945,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3632,(R (R Z7102 u44 44) u108 108),Z165⟩,⟨(R Z1071 u86 86),Z4718,Z7690,(R Z1071 u86 86)⟩,⟨Z1936,Z5736,Z1936,Z1936⟩,⟨(R u113 Z2745 113),Z6512,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3794,Z7258,(R u65 Z452 65)⟩,⟨(R u90 Z1268 90),(R Z4878 u72 72),(R Z7805 u116 116),(R u90 Z1268 90)⟩,⟨Z2109,Z5879,Z2109,Z2109⟩,⟨Z3012,(R (R (R Z6680 u44 44) u108 108) u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u78 Z705 78),Z4076,(R Z7425 u92 92),(R u78 Z705 78)⟩,⟨Z1495,Z5236,Z1495,Z1495⟩,⟨Z2330,Z6102,Z2330,Z2330⟩,⟨Z3220,Z6849,Z3220,Z3220⟩⟩,⟨⟨(R u22 Z876 22),(R Z4518 u102 102),(R Z7530 u88 88),(R u22 Z876 22)⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,(R Z6972 u92 92),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3394,(R (R Z6979 u92 92) u116 116),(R u1 Z6 1)⟩,⟨(R Z913 u86 86),Z4528,(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z913 u86 86)⟩,⟨Z1799,Z5591,Z1799,Z1799⟩,⟨(R u113 Z2535 113),Z6346,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z177,Z3641,(R Z7116 u92 92),Z177⟩,⟨(R u22 Z1078 22),(R Z4738 u72 72),Z7696,(R u22 Z1078 22)⟩,⟨Z1941,Z5745,Z1941,Z1941⟩,⟨(R u120 Z2781 120),(R Z6522 u116 116),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3813,Z7268,(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1319 90),(R Z4885 u72 72),(R (R Z7811 u44 44) u108 108),(R u90 Z1319 90)⟩,⟨Z2116,Z5954,Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R (R Z6686 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u78 Z710 78),Z4092,(R (R Z7431 u92 92) u116 116),(R u78 Z710 78)⟩,⟨(R u22 Z1502 22),Z5243,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2344,(R Z6122 u92 92),Z2344,Z2344⟩,⟨Z3225,(R (R Z6869 u44 44) u108 108),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,Z7000,(R u65 Z32 65)⟩,⟨Z962,Z4572,(R Z7566 u88 88),Z962⟩,⟨Z1828,Z5630,Z1828,Z1828⟩,⟨(R u49 Z2551 49),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,(R (R (R Z7164 u44 44) u108 108) u116 116),(R u65 Z226 65)⟩,⟨(R u22 Z1094 22),(R Z4780 u72 72),(R Z7720 u116 116),(R u22 Z1094 22)⟩,⟨Z2006,Z5770,Z2006,Z2006⟩,⟨(R u120 Z2899 120),Z6562,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3868,Z7296,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1343,Z4953,(R (R (R Z7846 u44 44) u108 108) u116 116),Z1343⟩,⟨Z2154,Z5994,Z2154,Z2154⟩,⟨Z3089,Z6729,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z728 15),Z4318,(R Z7471 u116 116),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5269,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2377,Z6184,Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R Z6903 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,Z7036,(R u65 Z65 65)⟩,⟨Z981,(R Z4619 u102 102),(R Z7644 u92 92),Z981⟩,⟨Z1871,(R Z5676 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2632 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3716,Z7195,(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R Z4828 u72 72),(R (R Z7743 u44 44) u108 108),(R Z1177 u88 88)⟩,⟨Z2034,(R Z5800 u102 102),Z2034,Z2034⟩,⟨(R u113 Z2953 113),Z6598,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z579,(R Z3976 u72 72),Z7343,Z579⟩,⟨(R Z1392 u92 92),(R Z5003 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2184 u108 108),(R Z6047 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6779 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4368,(R Z7499 u88 88),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5303,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6230,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6932 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R Z7079 u116 116),(R u65 Z127 65)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z4672,(R (R (R Z7673 u44 44) u92 92) u108 108),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z1925,Z5716,Z1925,Z1925⟩,⟨(R u49 Z2706 49),(R (R (R Z6474 u44 44) u92 92) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,(R Z7236 u92 92),(R u1 Z414 1)⟩,⟨Z1247,(R Z4860 u72 72),Z7768,Z1247⟩,⟨(R u120 Z2064 120),Z5845,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u90 Z2998 90),Z6659,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4024 u72 72),(R Z7401 u88 88),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1454,(R Z5028 u102 102),Z1454,Z1454⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨Z3200,Z6829,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z794 79),(R Z4478 u102 102),(R Z7518 u88 88),(R u79 Z794 79)⟩,⟨Z1752,Z5458,Z1752,Z1752⟩,⟨(R u49 Z2511 49),Z6310,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R Z6950 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z6984,(R u65 Z20 65)⟩,⟨Z926,Z4536,(R (R (R Z7547 u44 44) u88 88) u108 108),Z926⟩,⟨Z1809,Z5601,Z1809,Z1809⟩,⟨(R u113 Z2539 113),(R (R Z6356 u88 88) u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z187,Z3651,Z7124,Z187⟩,⟨(R u22 Z1082 22),(R Z4747 u72 72),(R Z7702 u116 116),(R u22 Z1082 22)⟩,⟨Z1948,Z5752,Z1948,Z1948⟩,⟨(R u63 Z2820 63),Z6534,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u78 Z486 78),Z3843,Z7276,(R u78 Z486 78)⟩,⟨(R u90 Z1323 90),(R Z4890 u72 72),(R (R Z7823 u44 44) u108 108),(R u90 Z1323 90)⟩,⟨Z2131,Z5970,Z2131,Z2131⟩,⟨(R u127 Z3051 127),Z6696,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u78 Z714 78),Z4120,Z7436,(R u78 Z714 78)⟩,⟨(R u90 Z1527 90),Z5251,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2349,Z6138,Z2349,Z2349⟩,⟨(R u63 Z3232 63),Z6884,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R (R Z7011 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z967,Z4588,(R (R (R Z7624 u44 44) u108 108) u116 116),Z967⟩,⟨Z1837,Z5643,Z1837,Z1837⟩,⟨(R u113 Z2575 113),(R Z6398 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3689,Z7169,(R u65 Z237 65)⟩,⟨(R u22 Z1100 22),(R Z4801 u72 72),(R (R Z7726 u44 44) u108 108),(R u22 Z1100 22)⟩,⟨Z2015,Z5779,Z2015,Z2015⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6568,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R (R Z7308 u88 88) u92 92),(R u15 Z531 15)⟩,⟨Z1357,Z4979,Z1357,Z1357⟩,⟨(R Z2162 u44 44),(R (R Z6011 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6749,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z741 15),Z4328,(R (R (R Z7480 u44 44) u108 108) u116 116),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5278 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u78 Z2384 78),Z6202,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u127 Z3255 127),Z6908,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3555,Z7049,(R u65 Z69 65)⟩,⟨Z985,Z4630,(R (R Z7649 u92 92) u116 116),Z985⟩,⟨Z1894,Z5688,Z1894,Z1894⟩,⟨(R u113 Z2636 113),Z6442,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3724,Z7201,(R Z349 u72 72)⟩,⟨(R u22 Z1183 22),(R Z4839 u72 72),(R (R Z7749 u44 44) u108 108),(R u22 Z1183 22)⟩,⟨Z2041,(R Z5807 u102 102),Z2041,Z2041⟩,⟨Z2961,(R (R Z6612 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z593,(R Z3992 u72 72),Z7356,Z593⟩,⟨Z1401,Z5008,Z1401,Z1401⟩,⟨(R Z2188 u108 108),Z6058,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3164 127),Z6789,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z758,Z4432,(R (R Z7505 u88 88) u92 92),Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5309,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2475 u44 44),Z6255,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3291 127),Z6936,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R Z7087 u88 88),Z139⟩,⟨(R u22 Z1031 22),Z4692,(R (R (R Z7680 u44 44) u92 92) u108 108),(R u22 Z1031 22)⟩,⟨Z1929,(R Z5721 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2731 113),(R Z6480 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R (R Z7243 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R Z1256 u26 26),(R Z4866 u72 72),(R (R Z7787 u44 44) u108 108),(R Z1256 u26 26)⟩,⟨Z2084,Z5853,Z2084,Z2084⟩,⟨(R u90 Z3004 90),Z6668,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4036 u72 72),(R Z7409 u88 88),(R u79 Z657 79)⟩,⟨Z1470,Z5047,Z1470,Z1470⟩,⟨Z2318,Z6087,Z2318,Z2318⟩,⟨Z3208,(R Z6836 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4488,(R Z7523 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1761 u102 102),Z5463,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2522 49),Z6318,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3325,(R Z6955 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z6988,(R u65 Z24 65)⟩,⟨Z941,Z4548,(R Z7556 u88 88),Z941⟩,⟨Z1815,(R Z5608 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2543 49),(R Z6363 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3665,Z7146,(R Z192 u72 72)⟩,⟨(R u22 Z1086 22),(R Z4772 u72 72),(R (R Z7707 u44 44) u108 108),(R u22 Z1086 22)⟩,⟨Z1980,(R Z5756 u102 102),Z1980,Z1980⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6544,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u78 Z492 78),Z3854,(R (R (R Z7284 u44 44) u108 108) u116 116),(R u78 Z492 78)⟩,⟨(R u90 Z1333 90),Z4924,(R (R (R Z7834 u44 44) u108 108) u116 116),(R u90 Z1333 90)⟩,⟨Z2136,(R Z5976 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3062 127),Z6710,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u78 Z718 78),Z4216,Z7442,(R u78 Z718 78)⟩,⟨(R u90 Z1533 90),Z5260,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2354,(R (R Z6151 u44 44) u108 108),Z2354,Z2354⟩,⟨(R u63 Z3238 63),Z6890,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R (R Z7017 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z972,(R Z4598 u102 102),(R Z7634 u92 92),Z972⟩,⟨Z1851,(R Z5654 u102 102),Z1851,Z1851⟩,⟨Z2594,Z6410,Z2594,Z2594⟩⟩,⟨⟨Z247,Z3696,Z7178,Z247⟩,⟨Z1130,(R Z4805 u72 72),(R Z7731 u116 116),Z1130⟩,⟨Z2024,(R Z5790 u102 102),Z2024,Z2024⟩,⟨(R u49 Z2920 49),Z6579,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3882,(R Z7318 u88 88),(R u79 Z545 79)⟩,⟨Z1367,Z4983,Z1367,Z1367⟩,⟨Z2170,Z6026,Z2170,Z2170⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),Z6754,(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z745 79),Z4338,(R Z7486 u116 116),(R u79 Z745 79)⟩,⟨Z1617,(R Z5283 u102 102),Z1617,Z1617⟩,⟨(R u78 Z2393 78),Z6212,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u127 Z3259 127),(R Z6914 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,Z7062,(R u1 Z91 1)⟩,⟨Z989,Z4644,(R (R (R Z7655 u44 44) u92 92) u108 108),Z989⟩,⟨Z1912,Z5704,Z1912,Z1912⟩,⟨Z2657,(R Z6452 u92 92),Z2657,Z2657⟩⟩,⟨⟨Z372,Z3738,(R (R (R Z7210 u44 44) u88 88) u108 108),Z372⟩,⟨Z1188,(R Z4851 u72 72),(R (R Z7759 u44 44) u108 108),Z1188⟩,⟨(R Z2051 u56 56),(R Z5813 u102 102),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2982,Z6623,Z2982,Z2982⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4004 u72 72),Z7387,(R (R Z614 u92 92) u108 108)⟩,⟨Z1411,Z5013,Z1411,Z1411⟩,⟨(R Z2214 u44 44),Z6063,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3182,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z766 15),Z4448,(R (R (R Z7509 u88 88) u92 92) u116 116),(R u15 Z766 15)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R Z2479 u44 44),Z6280,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z6941 u44 44) u108 108),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨Z160,Z3618,(R (R Z7092 u88 88) u116 116),Z160⟩,⟨Z1065,Z4706,(R Z7687 u92 92),Z1065⟩,⟨Z1933,Z5730,Z1933,Z1933⟩,⟨(R u113 Z2739 113),Z6496,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3771,(R (R Z7252 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u90 Z1264 90),(R (R Z4872 u72 72) u102 102),Z7799,(R u90 Z1264 90)⟩,⟨Z2104,Z5865,Z2104,Z2104⟩,⟨(R u90 Z3009 90),(R (R Z6676 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u78 Z702 78),Z4062,Z7421,(R u78 Z702 78)⟩,⟨Z1482,Z5211,Z1482,Z1482⟩,⟨Z2327,Z6095,Z2327,Z2327⟩,⟨Z3215,(R (R Z6843 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4510,(R Z7527 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1770,(R Z5473 u102 102),Z1770,Z1770⟩,⟨(R u113 Z2527 113),Z6328,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3341,Z6960,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z6993,(R u65 Z28 65)⟩,⟨Z951,(R Z4556 u102 102),(R (R (R Z7560 u44 44) u88 88) u108 108),Z951⟩,⟨Z1821,Z5616,Z1821,Z1821⟩,⟨(R u49 Z2547 49),(R Z6378 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3672,Z7151,(R u1 Z201 1)⟩,⟨(R u22 Z1090 22),(R Z4776 u72 72),Z7711,(R u22 Z1090 22)⟩,⟨Z1999,Z5761,Z1999,Z1999⟩,⟨(R u127 Z2849 127),(R (R Z6552 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3861,(R Z7291 u116 116),(R u90 Z499 90)⟩,⟨(R (R u90 Z1337 90) u92 92),Z4930,(R Z7841 u116 116),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2144,Z5986,Z2144,Z2144⟩,⟨Z3075,(R Z6717 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u78 Z722 78),Z4232,(R (R Z7456 u44 44) u108 108),(R u78 Z722 78)⟩,⟨(R u78 Z1542 78),Z5264,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2362,Z6162,Z2362,Z2362⟩,⟨(R u63 Z3247 63),(R Z6898 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R (R Z7029 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z977,(R Z4606 u102 102),(R (R (R Z7638 u44 44) u92 92) u108 108),Z977⟩,⟨(R Z1867 u116 116),Z5661,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u49 Z2598 49),Z6426,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3703,(R Z7188 u88 88),(R u15 Z308 15)⟩,⟨Z1155,(R Z4809 u72 72),(R Z7738 u116 116),Z1155⟩,⟨Z2029,(R Z5795 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6586,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R Z7335 u92 92),(R u79 Z556 79)⟩,⟨Z1387,Z4991,Z1387,Z1387⟩,⟨Z2180,Z6035,Z2180,Z2180⟩,⟨(R u63 Z3128 63),Z6762,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4354,(R Z7491 u88 88),(R u79 Z749 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5296,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6216 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6918 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,(R Z7070 u92 92),(R u65 Z116 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4656,(R Z7665 u92 92),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R Z1919 u102 102),Z5710,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2671,(R Z6462 u92 92),Z2671,Z2671⟩⟩,⟨⟨Z377,Z3745,(R (R Z7222 u44 44) u108 108),Z377⟩,⟨(R u22 Z1196 22),(R Z4855 u72 72),Z7764,(R u22 Z1196 22)⟩,⟨(R Z2055 u56 56),Z5828,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2991 u26 26),(R (R Z6636 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4014 u72 72) u102 102),(R Z7396 u116 116),(R u15 Z630 15)⟩,⟨(R Z1420 u26 26),(R Z5022 u102 102),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2236 u108 108),Z6070,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3196,(R Z6819 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4468,(R Z7514 u88 88),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1734,Z5454,Z1734,Z1734⟩,⟨(R Z2503 u108 108),Z6300,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z6946 u88 88),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨Z166,Z3633,(R Z7108 u92 92),Z166⟩,⟨(R Z1072 u86 86),Z4720,(R (R Z7692 u44 44) u108 108),(R Z1072 u86 86)⟩,⟨Z1937,Z5737,Z1937,Z1937⟩,⟨Z2750,(R (R Z6514 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z455,Z3797,(R (R Z7260 u44 44) u108 108),Z455⟩,⟨Z1273,(R Z4879 u72 72),Z7806,Z1273⟩,⟨Z2110,Z5915,Z2110,Z2110⟩,⟨Z3018,(R (R Z6682 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z706 78),Z4080,(R Z7426 u92 92),(R u78 Z706 78)⟩,⟨Z1496,Z5237,Z1496,Z1496⟩,⟨Z2338,Z6103,Z2338,Z2338⟩,⟨Z3221,(R (R Z6851 u44 44) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u22 Z877 22),(R Z4520 u102 102),(R Z7532 u88 88),(R u22 Z877 22)⟩,⟨Z1789,Z5495,Z1789,Z1789⟩,⟨(R u113 Z2531 113),Z6335,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z6973 u92 92),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36145 ok36145)
