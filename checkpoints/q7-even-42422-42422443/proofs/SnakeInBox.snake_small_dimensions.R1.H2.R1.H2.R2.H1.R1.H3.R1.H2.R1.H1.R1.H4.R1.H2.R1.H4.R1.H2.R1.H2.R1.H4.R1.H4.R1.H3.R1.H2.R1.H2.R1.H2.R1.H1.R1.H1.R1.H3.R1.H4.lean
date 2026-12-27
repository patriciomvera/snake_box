import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 9002956945263654748180) (lf 57349)) (node (lf 1286285) (lf 1135014320159031342) (lf 1286285) (lf 1286285)) (node (lf 1026937276495052932) (lf 117659019165736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 122608700391460) (lf 6778560549) (lf 6778560549))) (node (node (lf 79790579942186610048679940) (lf 3309875) (lf 111062083518506) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 1135023667417153620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8191291231262545068174) (lf 8265069182209072152622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484331) (lf 16376389748) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222795) (lf 3375457) (lf 909835981346619448) (lf 11745222795)) (node (lf 11611234445) (lf 864783491727163416) (lf 11611234445) (lf 11611234445)) (node (lf 117112149942421) (lf 117661569302606) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 1062964968028889170) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910035) (lf 1008895936393117712) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 9297915703657241051164) (lf 67623924949035) (lf 67623924949035)) (node (lf 14698586269) (lf 122604942032908) (lf 14698586269) (lf 14698586269)) (node (lf 2072701) (lf 765688906225369100) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3490065) (lf 13959299108) (lf 1597575)) (node (lf 1269911) (lf 864793393975787578) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 9298167911833444024360) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 129757338239012) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3473729) (lf 13153894456) (lf 2885787659)) (node (lf 57727112241189) (lf 9663873040) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085573265) (lf 131953610063926) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449960495) (lf 122610042732600) (lf 7449960495) (lf 7449960495))) (node (node (lf 114908697059469) (lf 3178861) (lf 8707755023276515573828) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 1135001672419213336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 138553095848026) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443547861) (lf 7674512142180183867400) (lf 16443547861) (lf 16443547861))) (node (node (lf 48932092846101) (lf 864780749122306076) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953542813) (lf 9298023790048298139676) (lf 12953542813) (lf 12953542813)) (node (lf 778319) (lf 936853735249412108) (lf 778319) (lf 778319)) (node (lf 16980549869) (lf 945832893065134092) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 909835981346619428) (lf 4630683653)) (node (lf 4362346521) (lf 1008911880586788928) (lf 4362346521) (lf 4362346521)) (node (lf 1712331) (lf 8855301941074556616748) (lf 1712331) (lf 1712331)) (node (lf 15638257833) (lf 909820589593149482) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944059559941) (lf 3162443) (lf 134153572876356) (lf 15944059559941)) (node (lf 32438747504683) (lf 6420241635954756255760) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 119859250413626) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926084153425) (lf 1044942872669577284) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 5570207763) (lf 3342709) (lf 9003074072938827055186) (lf 5570207763)) (node (lf 1466517) (lf 963875879145439256) (lf 1466517) (lf 1466517)) (node (lf 1777753) (lf 115461539487826) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 111059801817096) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107127819) (lf 1080956280485314600) (lf 6107127819) (lf 6107127819)) (node (lf 2072733) (lf 7084324435803647606824) (lf 2072733) (lf 2072733)) (node (lf 876645) (lf 14966489108) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 936830091722522644) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 108862791794726) (lf 9597689991)) (node (lf 417827) (lf 16107462768) (lf 417827) (lf 417827)) (node (lf 1613965) (lf 8855419034664868462636) (lf 1613965) (lf 1613965)) (node (lf 16846250187) (lf 13960208464) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246853) (lf 3227987) (lf 134154378182736) (lf 10537246853)) (node (lf 129205167055019) (lf 116557896908816) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 7896134310629814681664) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731804368) (lf 1004418179181199434) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 15944596496403) (lf 105564055560256) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418983) (lf 963886874261880856) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844702937114) (lf 105012487716872) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615723) (lf 666609713080860684) (lf 8389615723) (lf 8389615723))) (node (node (lf 1279039888305635340) (lf 963864889196724268) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 8855256902879259574312) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 1044916484390510612) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 134150351650836) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 90119) (lf 3178761) (lf 91263223513124) (lf 90119)) (node (lf 778273) (lf 12215148598) (lf 778273) (lf 778273)) (node (lf 12027664488512300269574) (lf 138549740404776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443613413) (lf 111057050353700) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740061028098951421956) (lf 3211577) (lf 129753781469226) (lf 9740061028098951421956)) (node (lf 100616656707719) (lf 1008926174237950042) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712209) (lf 7822257256844736544822) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 1004413779524010034) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892968591) (lf 3490145) (lf 945866977925742648) (lf 13892968591)) (node (lf 129753983303820) (lf 963862685005709336) (lf 129753983303820) (lf 129753983303820)) (node (lf 14564368533) (lf 138552290541646) (lf 14564368533) (lf 14564368533)) (node (lf 68727329415253) (lf 1062968266563772504) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838921751) (lf 89620666875928) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124557991190806554) (lf 7600842270470639566876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843413) (lf 12818939916) (lf 1843413) (lf 1843413)) (node (lf 1711436586065756268) (lf 107761535320076) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335443) (lf 3195157) (lf 15838576676) (lf 1335443)) (node (lf 1237135) (lf 963877535123947578) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 8264925065921484406828) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781927) (lf 14966636582) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3178821) (lf 14093533240) (lf 5033517067)) (node (lf 31338833158153) (lf 1080943082922508304) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174948497) (lf 8855392018564662329398) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 134155384815672) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817677) (lf 3309933) (lf 7969939303522319876164) (lf 114909770817677)) (node (lf 11289668611578869858322) (lf 12214255640) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804250415315) (lf 8043735292514105196622) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 9127100424) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 981874339434151964) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072763) (lf 123155772080156) (lf 2072763) (lf 2072763)) (node (lf 1827023) (lf 972854491702034444) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 8707745985290935238668) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 972888576092618788) (lf 13221568645)) (node (lf 6510092321) (lf 1135012667535679552) (lf 6510092321) (lf 6510092321)) (node (lf 15906463941) (lf 119858310889516) (lf 15906463941) (lf 15906463941)) (node (lf 16175145129) (lf 1062972119015325738) (lf 16175145129) (lf 16175145129))) (node (node (lf 9887652997286160605194) (lf 3293515) (lf 118760544075846) (lf 9887652997286160605194)) (node (lf 32438747488267) (lf 7600833256674315042832) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 7896161328929044070458) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242064) (lf 1099000917779185732) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16376021140) (lf 13825064984) (lf 16376021140) (lf 16376021140)) (node (lf 53332287332377) (lf 630578720997998600) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577798361) (lf 129751499767816) (lf 16577798361) (lf 16577798361))) (node (node (lf 14698127515) (lf 783720897659125804) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 9297933724652820332584) (lf 516155) (lf 516155)) (node (lf 942183) (lf 81370236256276) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 7748380189865518874644) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 127554489745446) (lf 11208351879)) (node (lf 55528357437477) (lf 16912769148) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 7822239238048180518958) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 14966997074) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3408215) (lf 134154512400466) (lf 1171471)) (node (lf 8633913991695816810658) (lf 8855446040869469945872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48933972254741) (lf 7896161332227578953792) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 1062960569982378058) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 756694357259911184) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220161174) (lf 1080981565829988376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16846119115) (lf 909832137216704520) (lf 16846119115) (lf 16846119115)) (node (lf 8255332411) (lf 7674512144379207122956) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361557) (lf 1135001675037114412) (lf 10537361557) (lf 10537361557)) (node (lf 680003) (lf 7822257249148155150376) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1099000914557960212) (lf 1990819) (lf 1990819)) (node (lf 2105569) (lf 972858889278521364) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1062940778772611108) (lf 1106053)) (node (lf 188431) (lf 954870335600754742) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 7896161319033439420456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 115461539381284) (lf 1892455) (lf 1892455))) (node (node (lf 79174032212100) (lf 3391803) (lf 1098971775351849002) (lf 79174032212100)) (node (lf 6715398561535624495238) (lf 1135026965952036954) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192721) (lf 7822284278442500816950) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 1062972119552196658) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361898509) (lf 3228003) (lf 972891874627551288) (lf 44531361898509)) (node (lf 11142328850567594852390) (lf 783720896249823256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443416773) (lf 131955623329876) (lf 16443416773) (lf 16443416773)) (node (lf 13724936101522781798484) (lf 630578717038575624) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642887) (lf 105564055535640) (lf 14429642887) (lf 14429642887)) (node (lf 12550758555) (lf 7896026204447548293148) (lf 12550758555) (lf 12550758555)) (node (lf 2072789) (lf 105012756152332) (lf 2072789) (lf 2072789)) (node (lf 16980599021) (lf 115458116829196) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 872488965) (lf 3375385) (lf 114354578456612) (lf 872488965)) (node (lf 1826959) (lf 1135009371618508858) (lf 1826959) (lf 1826959)) (node (lf 15772278987) (lf 7822239236948668891180) (lf 15772278987) (lf 15772278987)) (node (lf 62129454227497) (lf 1004418176765280294) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624254603) (lf 3293509) (lf 16375513144) (lf 13624254603)) (node (lf 128104447402121) (lf 7822122127965194256400) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 8855446061760190873654) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 909834889686761540) (lf 16040943791) (lf 16040943791))) (node (node (lf 936828446616682632) (lf 3408241) (lf 9003056050843736145988) (lf 936828446616682632)) (node (lf 12282388627) (lf 1080963973643681816) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 8265105231896812109908) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 1062924286098178056) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210760) (lf 1134996726765027356) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1581229) (lf 8855364982673246896156) (lf 1581229) (lf 1581229)) (node (lf 12987084341976450662432) (lf 1062972117002059788) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 7969939272735994298380) (lf 1007727) (lf 1007727)))) (node (node (node (lf 882786900221427845) (lf 3195173) (lf 1098992666072973348) (lf 882786900221427845)) (node (lf 12953329809) (lf 14227767331) (lf 12953329809) (lf 12953329809)) (node (lf 15906463885) (lf 8265069181109560524844) (lf 15906463885) (lf 15906463885)) (node (lf 7315742763) (lf 13154902084) (lf 7315742763) (lf 7315742763))) (node (node (lf 95117487743115) (lf 3539279) (lf 114362765934666) (lf 95117487743115)) (node (lf 90068884532267569981440010) (lf 8855220860888101011472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043744303020015894674) (lf 8855419042361449857082) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 945864779774967878) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 15033171992) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509781) (lf 74773166325768) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248887001) (lf 7969876220142187741192) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698111115) (lf 864785697394393132) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 8855220874082240544808) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1004410478975811604) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 9932570644) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 1062940778772758566) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 963883583041880142) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 105564793733166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 15570821224) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 3211609) (lf 129757942218856) (lf 5301739535)) (node (lf 1417261) (lf 10469212184) (lf 1417261) (lf 1417261)) (node (lf 14564368595) (lf 8265105220901695832128) (lf 14564368595) (lf 14564368595)) (node (lf 7718199347) (lf 972891875097378896) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187332) (lf 878301992559493136) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 1135030259721961496) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855771) (lf 945830694914506760) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 882782497342259212) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286299) (lf 11678277678) (lf 1286299) (lf 1286299)) (node (lf 1728707) (lf 105564391079976) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 778276) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 7748515297854340235284) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 458788) (lf 1597573)) (node (lf 1319063) (lf 1080963977066709046) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 8265105207707556298792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 118753631862820) (lf 6912794663) (lf 6912794663))) (node (node (lf 92368641532036) (lf 3350935) (lf 11945836594) (lf 92368641532036)) (node (lf 8486322024707295297670) (lf 702640708586242064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271053890756624) (lf 113261912113206) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584211051) (lf 114355585286200) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035389081661512728588) (lf 3211625) (lf 1098993765584617528) (lf 10035389081661512728588)) (node (lf 131403384971431) (lf 11543085080) (lf 131403384971431) (lf 131403384971431)) (node (lf 9002984002601856041108) (lf 131955757547606) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007283) (lf 8707493781512778776584) (lf 2007283) (lf 2007283))) (node (node (lf 48929945346069) (lf 774708756574732316) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001260044443) (lf 7822284264148849655836) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 891789698409218060) (lf 1826911) (lf 1826911)) (node (lf 17249050861) (lf 134149814779916) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1409392645) (lf 3522841) (lf 891820483057057828) (lf 1409392645)) (node (lf 2214830097) (lf 13087801408) (lf 2214830097) (lf 2214830097)) (node (lf 15772246155) (lf 105564659515436) (lf 15772246155) (lf 15772246155)) (node (lf 1621353597059760168) (lf 11409285162) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 115461874925636) (lf 7453250302387237781643)) (node (lf 127554691580040) (lf 92368640737296) (lf 127554691580040) (lf 127554691580040)) (node (lf 63227757748243) (lf 7600923351756606799930) (lf 63227757748243) (lf 63227757748243)) (node (lf 8855513644349823500462) (lf 945863680263340100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3539313) (lf 9002956978249003581520) (lf 1204243)) (node (lf 16308920467) (lf 927843783054671896) (lf 16308920467) (lf 16308920467)) (node (lf 8191327264458147414166) (lf 8265123247394833252438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023607) (lf 8707628889501600137224) (lf 2023607) (lf 2023607))) (node (node (lf 6107144219) (lf 864783498371137576) (lf 6107144219) (lf 6107144219)) (node (lf 16980123821) (lf 8265105201110486532124) (lf 16980123821) (lf 16980123821)) (node (lf 15101272225) (lf 81370236092436) (lf 15101272225) (lf 15101272225)) (node (lf 2105595) (lf 81367618846740) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 1099008059235991588) (lf 2617319431)) (node (lf 1335331) (lf 14631329882) (lf 1335331) (lf 1335331)) (node (lf 1941713) (lf 8855392013067104190508) (lf 1941713) (lf 1941713)) (node (lf 15906726091) (lf 14966898758) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940485) (lf 3260753) (lf 115462680232016) (lf 9731940485)) (node (lf 102815948431499) (lf 105562780467216) (lf 102815948431499) (lf 102815948431499)) (node (lf 1744981) (lf 119859653066816) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 1062972120894373958) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 963883575726948376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687700) (lf 12818907144) (lf 123159866687700) (lf 123159866687700)) (node (lf 135256306680024) (lf 7969939270536971042824) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 15944730714125) (lf 13087637548) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047669792) (lf 100066832859176) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925351) (lf 1004417076045676564) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 115458653700116) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13745036271621) (lf 3506479) (lf 97867943788586) (lf 13745036271621)) (node (lf 30239321546759) (lf 1008919579315667022) (lf 30239321546759) (lf 30239321546759)) (node (lf 131405532717255) (lf 119858445107246) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358828) (lf 15838576735) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731956875) (lf 3391835) (lf 945863679390810168) (lf 9731956875)) (node (lf 59926403915789) (lf 1008892084880637976) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916741) (lf 8855446067257749012544) (lf 14295916741) (lf 14295916741)) (node (lf 16443662515) (lf 1062972121565462608) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474325) (lf 13087408144) (lf 14295474325) (lf 14295474325)) (node (lf 1405154423445192728) (lf 7084306414808068325404) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16980386011) (lf 1098983321566609416) (lf 16980386011) (lf 16980386011)) (node (lf 16846250203) (lf 91268860657676) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805813389) (lf 981891932828155950) (lf 10805813389) (lf 10805813389)) (node (lf 1459221259480481796) (lf 8855301938875533361192) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693637) (lf 12818251812) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 7748569341049868779540) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 8707836061681529323540) (lf 90117)) (node (lf 270363) (lf 837769597188259894) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 119858042454056) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 108864469516324) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740061023700435124228) (lf 3326259) (lf 114360618450986) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 981902379597906006) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125297806) (lf 8855446057362144362542) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726061) (lf 105015306289202) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892706443) (lf 3408225) (lf 936857579513495608) (lf 13892706443)) (node (lf 15906218155) (lf 11274616856) (lf 15906218155) (lf 15906218155)) (node (lf 134704470319253) (lf 119860592590926) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 1062972121699680338) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910023) (lf 1080953530431176720) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957909034) (lf 94568469331996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2072795) (lf 1004393985764278284) (lf 2072795) (lf 2072795)) (node (lf 14020102025499227619436) (lf 7674611223571009454092) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1204363) (lf 3522833) (lf 14093533220) (lf 1204363)) (node (lf 1269903) (lf 12483584058) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 9298239969427482083368) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911047) (lf 134153237332004) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3506497) (lf 13288128568) (lf 5033271307)) (node (lf 31338833174537) (lf 927820693310210064) (lf 31338833174537) (lf 31338833174537)) (node (lf 132505178595473) (lf 138550679928886) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927727) (lf 129755190755384) (lf 7449927727) (lf 7449927727))) (node (node (lf 114908697059465) (lf 3195245) (lf 8707773037675025088580) (lf 114908697059465)) (node (lf 8781505959233624260750) (lf 11677319192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 131956428636256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 7969660047360073564168) (lf 2007269) (lf 2007269))) (node (node (lf 31338296188937) (lf 10940022812) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980123835) (lf 113260167282716) (lf 16980123835) (lf 16980123835)) (node (lf 1843423) (lf 945860934504169484) (lf 1843423) (lf 1843423)) (node (lf 2072821) (lf 1098955282677432332) (lf 2072821) (lf 2072821)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 936857579513495588) (lf 4630814725)) (node (lf 6509830169) (lf 1080969474624847936) (lf 6509830169) (lf 6509830169)) (node (lf 15906513099) (lf 113261241024556) (lf 15906513099) (lf 15906513099)) (node (lf 16175145189) (lf 1004418177033715754) (lf 16175145189) (lf 16175145189))) (node (node (lf 24740957921293) (lf 3195211) (lf 111063962566726) (lf 24740957921293)) (node (lf 25841543503883) (lf 6715389541134645952528) (lf 25841543503883) (lf 25841543503883)) (node (lf 133605092925651) (lf 123157785346106) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 1062957271447494724) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570224147) (lf 3252619) (lf 9003074076237361938520) (lf 5570224147)) (node (lf 2007219) (lf 981890277923356696) (lf 2007219) (lf 2007219)) (node (lf 53332287348821) (lf 127556167467103) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 114358336749576) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 1080956277062393896) (lf 6107389979) (lf 6107389979)) (node (lf 16979959965) (lf 94569274638376) (lf 16979959965) (lf 16979959965)) (node (lf 942181) (lf 860285395295158292) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 945837291111481364) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 111061815083046) (lf 10134560903)) (node (lf 1368227) (lf 16107044931) (lf 1368227) (lf 1368227)) (node (lf 15906414733) (lf 8855446056262632734764) (lf 15906414733) (lf 15906414733)) (node (lf 16846250155) (lf 13959422032) (lf 16846250155) (lf 16846250155))) (node (node (lf 11610988677) (lf 3277139) (lf 118761349382226) (lf 11610988677)) (node (lf 129204361715851) (lf 123154966773776) (lf 129204361715851) (lf 129204361715851)) (node (lf 46734814781461) (lf 8043708263219759530048) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011597586640) (lf 972888576562495562) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 46731190509587) (lf 1597475) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968320663) (lf 1008922871206674456) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569931) (lf 122604673761288) (lf 14698569931) (lf 14698569931)) (node (lf 8389615707) (lf 81373255860236) (lf 8389615707) (lf 8389615707))) (node (node (lf 1279038238836817932) (lf 981879287706239020) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 565315) (lf 9297978760649094119464) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1062930883168428052) (lf 1925315) (lf 1925315)) (node (lf 2105597) (lf 882786895388934164) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 909818389160312868) (lf 155655)) (node (lf 221207) (lf 13087719478) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 7822347321140702724136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 122609103093796) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454791) (lf 3277113) (lf 134151828045866) (lf 92918464454791)) (node (lf 127005875314855) (lf 1008926176385433690) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192783) (lf 7896044233139708969014) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517101) (lf 1004417078058942514) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 972888576092618808) (lf 7600842263877932630150)) (node (lf 1433647) (lf 1008898681950502936) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 117661971955796) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675407238955417700) (lf 1062972122102333528) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12282159251) (lf 94568939094040) (lf 12282159251) (lf 12282159251)) (node (lf 12550824107) (lf 8855220867485170778140) (lf 12550824107) (lf 12550824107)) (node (lf 2072801) (lf 9396019212) (lf 2072801) (lf 2072801)) (node (lf 1711438235534524524) (lf 108861046964236) (lf 1711438235534524524) (lf 1711438235534524524)))) (node (node (node (lf 1597587) (lf 3277077) (lf 16375513124) (lf 1597587)) (node (lf 1564823) (lf 1008908582051905594) (lf 1564823) (lf 1564823)) (node (lf 12175328519691862294538) (lf 9297942734051098345516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15503777959) (lf 882796792805621798) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3195205) (lf 14496235576) (lf 9597722763)) (node (lf 57728185999397) (lf 7084252365015470014480) (lf 57728185999397) (lf 57728185999397)) (node (lf 132506252353681) (lf 8265105215404137693238) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 891820491177246788) (lf 16175194319) (lf 16175194319))) (node (node (lf 114909770817673) (lf 3342701) (lf 9002956971651933814852) (lf 114909770817673)) (node (lf 11289920813158002606098) (lf 954863182198259736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311441748119) (lf 8265096221399022469198) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 74770549080072) (lf 7986896951) (lf 7986896951))) (node (node (lf 84628054144109948558278664) (lf 1008895937198424092) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12550774941) (lf 131951865233436) (lf 12550774941) (lf 12550774941)) (node (lf 1843297) (lf 1004421473555382284) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 7748569336651822268428) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 1098989367538040868) (lf 10000375941)) (node (lf 10805813393) (lf 13825064995) (lf 10805813393) (lf 10805813393)) (node (lf 13624713357) (lf 123156845821996) (lf 13624713357) (lf 13624713357)) (node (lf 1080992019110461608) (lf 12819251250) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887652997285959254020) (lf 3342667) (lf 127556637229126) (lf 9887652997285959254020)) (node (lf 58827831894059) (lf 8264916043329066860560) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410953375891) (lf 8043735281518988918842) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323209296) (lf 909835982755938374) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 14227767320) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977364) (lf 860268901815189512) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17248985321) (lf 134149546344456) (lf 17248985321) (lf 17248985321))) (node (node (lf 12550627475) (lf 819749701120606252) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 95668786282536) (lf 516151) (lf 516151)) (node (lf 942187) (lf 122605479067668) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 9002758786880050085908) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 129753513033766) (lf 13355835527)) (node (lf 10773096719422698307588) (lf 16912449603) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535523139655) (lf 8264961095818015064110) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930667) (lf 14497079384) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973579) (lf 3424599) (lf 127557845188696) (lf 1140973579)) (node (lf 8633859947400709554314) (lf 756690501989793816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610133) (lf 8265096213702441074752) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 1099000918181838922) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187346) (lf 774708755769425936) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1107989974220062870) (lf 1008926169741606936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16846119067) (lf 909801897895477256) (lf 16846119067) (lf 16846119067)) (node (lf 8255135803) (lf 747674506507878412) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361557) (lf 878301994572759086) (lf 10537361557) (lf 10537361557)) (node (lf 1614019) (lf 8264979106917989695528) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 122606686879780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105537) (lf 1062930883168108564) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 11408850980) (lf 1138821)) (node (lf 778255) (lf 981884785264377910) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 8265096200508301541416) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 115455096930340) (lf 7047274567) (lf 7047274567))) (node (node (lf 756683911430455428) (lf 3473723) (lf 7305793452179133595690) (lf 756683911430455428)) (node (lf 8486322024707362447522) (lf 1135030262339436640) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513271053890756686) (lf 8265006136212335362102) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484269) (lf 122608700391480) (lf 16980484269) (lf 16980484269))) (node (node (lf 44531361882121) (lf 3309923) (lf 1062963868517138488) (lf 44531361882121)) (node (lf 11142328850567594852366) (lf 819749693805658136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14295802005) (lf 138552693194836) (lf 14295802005) (lf 14295802005)) (node (lf 1675407238955302996) (lf 6272523563778688778248) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 14429905047) (lf 1597464) (lf 14429905047) (lf 14429905047)) (node (lf 16845856939) (lf 9297978754052024352796) (lf 16845856939) (lf 16845856939)) (node (lf 1745053) (lf 882810539720867852) (lf 1745053) (lf 1745053)) (node (lf 16980599021) (lf 118756651761676) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1409359877) (lf 3408153) (lf 118753161838628) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 12885426211) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197963) (lf 8264961094718503436332) (lf 13893197963) (lf 13893197963)) (node (lf 1621357445551800420) (lf 1044957720237375526) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476787339) (lf 3342661) (lf 108864805060676) (lf 11476787339)) (node (lf 11342758024) (lf 8264843985735028801552) (lf 11342758024) (lf 11342758024)) (node (lf 63227757764691) (lf 9298167919530025418806) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911055) (lf 909834883244310596) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233932) (lf 3457393) (lf 9003074065242245660740) (lf 936836693155233932)) (node (lf 16308953267) (lf 1135007169977434136) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 8855401042256591503444) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023667) (lf 91268592222216) (lf 2023667) (lf 2023667))) (node (node (lf 84628054252200188107194376) (lf 774711497837576227) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1581213) (lf 7896161312436369653788) (lf 1581213) (lf 1581213)) (node (lf 12987084341976450596896) (lf 1098983321835044876) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007711) (lf 9002956940865608237068) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3227941) (lf 1098997064119549988) (lf 1105927)) (node (lf 15100813457) (lf 14228676692) (lf 15100813457) (lf 15100813457)) (node (lf 1712325) (lf 8855364991469339918380) (lf 1712325) (lf 1712325)) (node (lf 7181262891) (lf 13154115652) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940491) (lf 3178833) (lf 118760812511306) (lf 9731940491)) (node (lf 102816082665643) (lf 100065222246416) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929188018558074372242) (lf 113262583201856) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 1004418178912763974) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 16107044888) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 122604673597448) (lf 14564384981) (lf 14564384981)) (node (lf 1153056760913527000) (lf 9002893888271801679880) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14698373275) (lf 11543085091) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 9297942731852075089960) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 891794096455729172) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 107762072190996) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1122313) (lf 3408175) (lf 7748515307749944885286) (lf 1122313)) (node (lf 10773348923200854310916) (lf 981897979403911246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100949364644900102929432590) (lf 8265006131814288850990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144620) (lf 15570108511) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301723147) (lf 3227993) (lf 134155988795496) (lf 5301723147)) (node (lf 24741897609229) (lf 954848888546885656) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 8855401031261475225664) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896691) (lf 1004421478118785104) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312403) (lf 837759150552727568) (lf 10537312403) (lf 10537312403)) (node (lf 31339772715033) (lf 6346436651858344083484) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 972882532000006152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 936825693676011532) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 11677491246) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 7600923341861002149928) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1826852) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 13153894436) (lf 1138823)) (node (lf 1319055) (lf 1080971125167358006) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 8855401018067335692328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 122610042732580) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3375425) (lf 107764085456946) (lf 1138699)) (node (lf 1384489) (lf 756683904919994384) (lf 1384489) (lf 1384489)) (node (lf 15101206735) (lf 116560447045686) (lf 15101206735) (lf 15101206735)) (node (lf 7584211047) (lf 115461539381304) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035389081661512728584) (lf 3228009) (lf 1062968266563715128) (lf 10035389081661512728584)) (node (lf 855780147877691534) (lf 954857684640038936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 138552827412566) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 666607514057605128) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301641) (lf 878297595318222876) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227823600260169882) (lf 7896071240443822080028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1004411577950584844) (lf 794719) (lf 794719)) (node (lf 17249050861) (lf 882782497342423052) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 1044942872669356068) (lf 2483134469)) (node (lf 4362346525) (lf 927847087293972544) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 7600923344060025405484) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621357445551800360) (lf 14966669354) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 1155085) (lf 3260743) (lf 118760409858116) (lf 1155085)) (node (lf 127554691580040) (lf 7822176171160722800656) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222141603906) (lf 8265006138411358617658) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 1004418178778546244) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3178869) (lf 9002983999846767853648) (lf 1543675923)) (node (lf 102816619585683) (lf 1080966172666970136) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 8855446079352376918102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 97865662087176) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644179) (lf 11275624488) (lf 3959644179) (lf 3959644179)) (node (lf 16980123805) (lf 8855446047466539712540) (lf 16980123805) (lf 16980123805)) (node (lf 15101206689) (lf 122605478903828) (lf 15101206689) (lf 15101206689)) (node (lf 2105591) (lf 882786895388770324) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 93469628776486) (lf 4764803079)) (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 1712269) (lf 9298113870836938735660) (lf 1712269) (lf 1712269)) (node (lf 15906726059) (lf 13556768842) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293082253) (lf 3293521) (lf 118761215164496) (lf 95118293082253)) (node (lf 129205167038635) (lf 7822284257551779889168) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972369477) (lf 123158187999296) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731837160) (lf 1099000917913403462) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 3539327) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 981897974504865816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 9127583752) (lf 1794139) (lf 1794139)) (node (lf 140753999036632) (lf 9002956938666584981512) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 10477894764999764770828) (lf 927836092177694764) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11806492703664705568800) (lf 7600878305864728363048) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 945837291984273428) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 118757188632596) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 22541129293829) (lf 3522863) (lf 11408965674) (lf 22541129293829)) (node (lf 56628540153895) (lf 1080977171206242382) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813078204559) (lf 123156980039726) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 15839518828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956871) (lf 3490139) (lf 972885277557686328) (lf 9731956871)) (node (lf 1351104630041640972) (lf 774711497837576216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16443416787) (lf 9298167925027583557696) (lf 16443416787) (lf 16443416787)) (node (lf 16577880275) (lf 1099000918584492112) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 927831143100301328) (lf 14295408773) (lf 14295408773)) (node (lf 1405158271937216536) (lf 92369446043676) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 15101288605) (lf 666609717040283660) (lf 15101288605) (lf 15101288605)) (node (lf 16846250171) (lf 747674507715854348) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312397) (lf 1008913530592428078) (lf 10537312397) (lf 10537312397)) (node (lf 11953940565910645915652) (lf 9298023796645367906344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 14965735460) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 7969930269934786052116) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 765703198936973348) (lf 155653)) (node (lf 270359) (lf 878304194132918326) (lf 270359) (lf 270359)) (node (lf 56630687883271) (lf 123156577386536) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443580645) (lf 108858027065380) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740061028098481635332) (lf 3359031) (lf 118758665027626) (lf 9740061028098481635332)) (node (lf 96218610196615) (lf 1008923975214694486) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125265038) (lf 9298167915131978907694) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 1004410480989077554) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 3440993) (lf 1062958370958917688) (lf 11745222791)) (node (lf 130303739125901) (lf 927833887449874456) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564368581) (lf 123159127523406) (lf 14564368581) (lf 14564368581)) (node (lf 9224480056519836713138) (lf 1098993770618060882) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 1134996725959720976) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957909018) (lf 7084333436405832597532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794205) (lf 860280996711710732) (lf 1794205) (lf 1794205)) (node (lf 1711438235534573684) (lf 97865930522636) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 1335435) (lf 3391763) (lf 14496235556) (lf 1335435)) (node (lf 1564827) (lf 13087752250) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 7084333445201925619756) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911015) (lf 134155384815652) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 3522881) (lf 13556596792) (lf 5033287691)) (node (lf 57728185999399) (lf 954842291477086224) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079633) (lf 8265069186607118663734) (lf 16175079633) (lf 16175079633)) (node (lf 7449731119) (lf 129757338239032) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520417976457) (lf 3244397) (lf 7748569367438147846212) (lf 88520417976457)) (node (lf 1466419) (lf 1008901980485435416) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 138553498501216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007253) (lf 8707529810309797806088) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233353) (lf 13087506460) (lf 48930482233353) (lf 48930482233353)) (node (lf 1532077) (lf 116558702215196) (lf 1532077) (lf 1532077)) (node (lf 1827035) (lf 945832893937762316) (lf 1827035) (lf 1827035)) (node (lf 2072813) (lf 7969876222341210996748) (lf 2072813) (lf 2072813)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 1098987168514752548) (lf 9463472261)) (node (lf 4362346513) (lf 1135012667535654947) (lf 4362346513) (lf 4362346513)) (node (lf 14027415693) (lf 116559775957036) (lf 14027415693) (lf 14027415693)) (node (lf 132506789388457) (lf 1044928579018416170) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887580933094851559428) (lf 3244363) (lf 114362497499206) (lf 9887580933094851559428)) (node (lf 32438613270539) (lf 7084324422609508073488) (lf 32438613270539) (lf 32438613270539)) (node (lf 118211795902611) (lf 131953878499386) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242088) (lf 1062972120760156228) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422773267) (lf 3449251) (lf 9003074085033454960744) (lf 3422773267)) (node (lf 16443138197) (lf 1008911876090232856) (lf 16443138197) (lf 16443138197)) (node (lf 48934106603545) (lf 134155384815679) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896681) (lf 118756383326216) (lf 16577896681) (lf 16577896681))) (node (node (lf 10537361555) (lf 1134999476013858856) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671697289372) (lf 7600833269868454576168) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 827459) (lf 1004400583371014164) (lf 827459) (lf 827459)) (node (lf 2056431) (lf 972858889278357524) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 114360350015526) (lf 11208302727)) (node (lf 1400995) (lf 16107724912) (lf 1400995) (lf 1400995)) (node (lf 1941645) (lf 9298167914032467279916) (lf 1941645) (lf 1941645)) (node (lf 15772246187) (lf 14966980688) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611119757) (lf 3293523) (lf 127557442535506) (lf 11611119757)) (node (lf 129205167022219) (lf 131951059927056) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158293) (lf 8265069192104676802624) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 1004421477716131914) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496389) (lf 89619861536784) (lf 15944596496389) (lf 15944596496389)) (node (lf 855784546461073558) (lf 1080980466318344216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16846119123) (lf 882810539452432392) (lf 16846119123) (lf 16846119123)) (node (lf 8389615675) (lf 666609714423037964) (lf 8389615675) (lf 8389615675))) (node (node (lf 1279039888305586188) (lf 1008900885470511148) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 581699) (lf 7084387486198430908456) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1062972117538930708) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 936830091722686484) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 936839987327189028) (lf 155659)) (node (lf 221199) (lf 927841589735833654) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 8855364989270316662824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 114355585286180) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454789) (lf 3326265) (lf 882798990016839722) (lf 92918464454789)) (node (lf 100617059360903) (lf 1080983768276009050) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412305) (lf 8043618185729653817398) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177901) (lf 1044932977064927282) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 3539297) (lf 1098989367538040888) (lf 1187857)) (node (lf 25841409253391) (lf 1080956277062172696) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307415701) (lf 119860995244116) (lf 119311307415701) (lf 119311307415701)) (node (lf 1675407238955417684) (lf 1062977062656868447) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 14429642899) (lf 107213926793240) (lf 14429642899) (lf 14429642899)) (node (lf 12550824091) (lf 7084369465202851627036) (lf 12550824091) (lf 12550824091)) (node (lf 1843357) (lf 14966423564) (lf 1843357) (lf 1843357)) (node (lf 139105067245805) (lf 111060070252556) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 108856349229092) (lf 7158066364012550996100)) (node (lf 1826967) (lf 1008913531397734458) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 7084369473998944649260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 1004410480183771174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3227973) (lf 15570108472) (lf 10403029131)) (node (lf 57727112224777) (lf 85771570872336) (lf 57727112224777) (lf 57727112224777)) (node (lf 1080987069898670224) (lf 9298122883533751631926) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194287) (lf 891820484734795844) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 3285391) (lf 9002983993249698086980) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 963870381587218456) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804250415303) (lf 8265105228598277226574) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 882780298319003656) (lf 7986798679) (lf 7986798679))) (node (node (lf 84628054252200188107210772) (lf 1008913529384468508) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980074669) (lf 138548935098396) (lf 16980074669) (lf 16980074669)) (node (lf 12987084341976450662480) (lf 1044912086343999500) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 1056863) (lf 7969930265536739541004) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 945870276460675108) (lf 13221601413)) (node (lf 12953329821) (lf 13825761358) (lf 12953329821) (lf 12953329821)) (node (lf 1941707) (lf 131952938975276) (lf 1941707) (lf 1941707)) (node (lf 1925227) (lf 14966734898) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605188) (lf 3359055) (lf 129755660517446) (lf 9887652997286160605188)) (node (lf 90068884478223274941366282) (lf 8855211853688846254096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 8265096210403906191418) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132188991568) (lf 936857580520210502) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 14362001432) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438565912) (lf 666607518017028104) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17248985305) (lf 936823494652919816) (lf 17248985305) (lf 17248985305))) (node (node (lf 14698111123) (lf 878301994438541356) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 7822203205952626606120) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 882810540257738772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 93468420816916) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208417415) (lf 3375405) (lf 909818389160460326) (lf 11208417415)) (node (lf 10773348923201055662114) (lf 16913031292) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 61028331806795) (lf 102266258800686) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930661) (lf 14496292952) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973575) (lf 3539287) (lf 129756868477016) (lf 1140973575)) (node (lf 8633913990596238000266) (lf 837755296490422296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 8855392024062220468288) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 945870277333106768) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981044251920580612) (lf 878297594512916496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 1080983764853276696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 936853734980976648) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 9395535884) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361549) (lf 878304193596047406) (lf 10537361549) (lf 10537361549)) (node (lf 1630403) (lf 8855274917277769089064) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 122606955348004) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 1098959680723943444) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 936842186350477348) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 981891933365026870) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 8855392010868080934952) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274535) (lf 122609640030244) (lf 7047274535) (lf 7047274535))) (node (node (lf 92368171745412) (lf 3506491) (lf 7748524317148222898218) (lf 92368171745412)) (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513262256791076880) (lf 8855301946572114755638) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9298240007368016167084) (lf 122608834625592) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035172900632860393480) (lf 3342691) (lf 1098992666072973368) (lf 10035172900632860393480)) (node (lf 11142328850567594819598) (lf 837764092583575576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443416725) (lf 119861129461846) (lf 16443416725) (lf 16443416725)) (node (lf 16980549875) (lf 76974940848136) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870385950048390) (lf 123156241842200) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16845856923) (lf 105563585773596) (lf 16845856923) (lf 16845856923)) (node (lf 2072733) (lf 1004410478438940684) (lf 2072733) (lf 2072733)) (node (lf 2072827) (lf 127552744914956) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 129749620293668) (lf 2483101701)) (node (lf 1318945) (lf 12886237248) (lf 1318945) (lf 1318945)) (node (lf 15772377291) (lf 102266124582956) (lf 15772377291) (lf 15772377291)) (node (lf 13282160193960349040680) (lf 1062972118746890278) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476885643) (lf 3162439) (lf 111063828348996) (lf 11476885643)) (node (lf 15570641062) (lf 8855139796094808195088) (lf 15570641062) (lf 15570641062)) (node (lf 47834460741651) (lf 9298239977124063477814) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911023) (lf 936856487451033668) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233928) (lf 3482023) (lf 7748569370736682729546) (lf 936836693155233928)) (node (lf 12550824083) (lf 864793387331960856) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 8855446078252865290324) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023655) (lf 8707610875103090622472) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 774711505823563816) (lf 1269787) (lf 1269787)) (node (lf 2072769) (lf 8265096193911231774748) (lf 2072769) (lf 2072769)) (node (lf 106390194929471083827036192) (lf 1099000914021089292) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 909407) (lf 9002983962463372509196) (lf 909407) (lf 909407)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1062977062656868388) (lf 1006706695)) (node (lf 15101075617) (lf 14362894422) (lf 15101075617) (lf 15101075617)) (node (lf 15906513093) (lf 7896161321232462676012) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 14966882372) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 3211601) (lf 127556905664586) (lf 11610988683)) (node (lf 96218878664843) (lf 7822239221555506102288) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206032956583854226) (lf 116561118134336) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507057856721) (lf 1044943972181205062) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 16912449560) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272279) (lf 860280996443275272) (lf 15101272279) (lf 15101272279)) (node (lf 140753999134952) (lf 7969885227341442498568) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 8043618171440365453450) (lf 11544059948) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 6863008542915004121128) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 909808494965243924) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 111060607123476) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13745036271623) (lf 3440943) (lf 9002893904764476096550) (lf 13745036271623)) (node (lf 1368103) (lf 981897981551394894) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 113261375242286) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314407980) (lf 15571083368) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5301723143) (lf 3277145) (lf 134156257230956) (lf 5301723143)) (node (lf 59926403964965) (lf 963856087935844376) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704738771155) (lf 8265123235300205346880) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846332147) (lf 1044949469739343952) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408787) (lf 864780748316999696) (lf 14295408787) (lf 14295408787)) (node (lf 35737953443865) (lf 6715371533333206204444) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101288661) (lf 1062954524547579912) (lf 15101288661) (lf 15101288661)) (node (lf 16846315739) (lf 972854491231846412) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805813397) (lf 13087653934) (lf 10805813397) (lf 10805813397)) (node (lf 1459221260487139394) (lf 7822284270745919422504) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258149) (lf 105015306240036) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 13288128548) (lf 1204359)) (node (lf 1564833) (lf 1135007172595253302) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 8855419032465845207080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 127550328922148) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3408193) (lf 114361155321906) (lf 1006739467)) (node (lf 31338833174565) (lf 774698303697911824) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174948559) (lf 117659958689846) (lf 16174948559) (lf 16174948559)) (node (lf 7584211023) (lf 122609640030264) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512712200) (lf 3309929) (lf 1098997064119550008) (lf 10035389081661512712200)) (node (lf 1071961176664260774) (lf 963864884028997656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 123159932829786) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549845) (lf 81372987424776) (lf 16980549845) (lf 16980549845))) (node (node (lf 31337759285257) (lf 819744752848519196) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581243) (lf 8265006121918684200988) (lf 1581243) (lf 1581243)) (node (lf 778331) (lf 909832137485139980) (lf 778331) (lf 778331)) (node (lf 2105597) (lf 891789696731381772) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 1062957271447273508) (lf 4630618117)) (node (lf 6509830173) (lf 954868679756480547) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 7822284272944942678060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621357445551783976) (lf 1004400584847409194) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 15944059559947) (lf 3293511) (lf 127556503011396) (lf 15944059559947)) (node (lf 15570641032) (lf 8264898028930557345808) (lf 15570641032) (lf 15570641032)) (node (lf 102157552558725185994768402) (lf 8855301948771138011194) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722695761) (lf 972885278027612228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812111379) (lf 3277173) (lf 9003074071839315427408) (lf 1812111379)) (node (lf 133603213598867) (lf 12885426200) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 9298167937122211463254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 9127264264) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127827) (lf 13087604776) (lf 6107127827) (lf 6107127827)) (node (lf 1417373) (lf 6715389554328785485864) (lf 1417373) (lf 1417373)) (node (lf 9445746397715736690848) (lf 12819005460) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2105583) (lf 891794094777729044) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 11140530214) (lf 4764852231)) (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 15906513037) (lf 8265105209906579554348) (lf 15906513037) (lf 15906513037)) (node (lf 16040943819) (lf 14966931530) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537279629) (lf 3342673) (lf 127557308317776) (lf 10537279629)) (node (lf 129204227498123) (lf 8265006115321614434320) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327403610195) (lf 131954281152576) (lf 64327403610195) (lf 64327403610195)) (node (lf 1085498367919587536) (lf 936859779543466058) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7748434236364146507923) (lf 92369916026920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 1008919572671741976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287405265141786) (lf 14966390792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140753864818904) (lf 8707836055084459556872) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 10477894764999764770828) (lf 954857684640038947) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441222253865320480) (lf 7822239234749645635624) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892547) (lf 1004418175557320724) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 127553281785876) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 22541666164741) (lf 3162419) (lf 107763548586026) (lf 22541666164741)) (node (lf 88859811084653856798556166) (lf 1135020366734786638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532684431) (lf 131953073193006) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177963) (lf 16376127604) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745239183) (lf 3539291) (lf 1062957271447273528) (lf 11745239183)) (node (lf 1351139264859291660) (lf 819747494782369816) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14295916693) (lf 9298239982621621616704) (lf 14295916693) (lf 14295916693)) (node (lf 16577880243) (lf 972892974609006674) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 954870333050617872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 7822176177757792567324) (lf 1531963) (lf 1531963)) (node (lf 1794261) (lf 1004384090159480844) (lf 1794261) (lf 1794261)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312397) (lf 1080959575597105187) (lf 10537312397) (lf 10537312397)) (node (lf 11953940565910645915652) (lf 113260972589096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 107764957872164) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 9002947938064399990804) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 11140382756) (lf 548869)) (node (lf 270351) (lf 864791194952532022) (lf 270351) (lf 270351)) (node (lf 12027736550504854511682) (lf 131952670539816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241477) (lf 122608834625572) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740061028098951421958) (lf 3424567) (lf 127554758180906) (lf 9740061028098951421958)) (node (lf 127005338443943) (lf 1008923977362178134) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 102266795671606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 1004411580500721714) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706439) (lf 3473761) (lf 936859778536783928) (lf 13892706439)) (node (lf 15906218125) (lf 954855485616750616) (lf 15906218125) (lf 15906218125)) (node (lf 16443449557) (lf 131955220676686) (lf 16443449557) (lf 16443449557)) (node (lf 2007157) (lf 1099000918718709842) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1135014318145765392) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957843482) (lf 95667980976156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980336797) (lf 1004396184787566604) (lf 16980336797) (lf 16980336797)) (node (lf 1711438235534573676) (lf 9395699724) (lf 1711438235534573676) (lf 1711438235534573676)))) (node (node (node (lf 1597579) (lf 3178773) (lf 15570108452) (lf 1597579)) (node (lf 1826971) (lf 927843788759089210) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 95669054717996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781959) (lf 12819152934) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885902347) (lf 3547567) (lf 13959299128) (lf 2885902347)) (node (lf 57727112241161) (lf 1008885487810838544) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206673) (lf 8265096208204882935862) (lf 15101206673) (lf 15101206673)) (node (lf 16175194347) (lf 134153237332024) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 3260781) (lf 9002947964452679057476) (lf 114908697043081)) (node (lf 63225878470707) (lf 864791188308672536) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748167) (lf 138554572243056) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549845) (lf 765686706262540296) (lf 16980549845) (lf 16980549845))) (node (node (lf 48932092846089) (lf 927831143905607708) (lf 48932092846089) (lf 48932092846089)) (node (lf 1532061) (lf 119857237147676) (lf 1532061) (lf 1532061)) (node (lf 1827031) (lf 1004418175020449804) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 8560172032700990390284) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 945866977925742628) (lf 10000343173)) (node (lf 6509830161) (lf 1135012670153392192) (lf 6509830161) (lf 6509830161)) (node (lf 1663173) (lf 117659287601196) (lf 1663173) (lf 1663173)) (node (lf 15638241449) (lf 1062942977796333610) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887652990688889487364) (lf 3260747) (lf 115462009143366) (lf 9887652990688889487364)) (node (lf 58827831877675) (lf 94567664025616) (lf 58827831877675) (lf 58827831877675)) (node (lf 133604958691475) (lf 138550948364346) (lf 133604958691475) (lf 133604958691475)) (node (lf 13577312605488510992464) (lf 1098986074036666436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570453523) (lf 3187075) (lf 5570453523) (lf 5570453523)) (node (lf 2007189) (lf 1135012667535654936) (lf 2007189) (lf 2007189)) (node (lf 53332287348761) (lf 860264503768612872) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577896665) (lf 127552476479496) (lf 16577896665) (lf 16577896665))) (node (node (lf 10537361547) (lf 783720896249823267) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 8264916056523206393896) (lf 532543) (lf 532543)) (node (lf 876647) (lf 105013293023252) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 7231871355800711905300) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355786375) (lf 3244331) (lf 118758396592166) (lf 13355786375)) (node (lf 1466531) (lf 16912449571) (lf 1466531) (lf 1466531)) (node (lf 1062963874826322060) (lf 100067235512366) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9224444023324234301610) (lf 14094426194) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 3539285) (lf 129756465823826) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 138548129792016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327403610181) (lf 9298086860234290741312) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 1044946171204460618) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 734172510832263184) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 1008923970718318616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698569883) (lf 891817738707189768) (lf 14698569883) (lf 14698569883)) (node (lf 8255332443) (lf 7231790286609372577804) (lf 8255332443) (lf 8255332443))) (node (node (lf 86322065875085) (lf 1080958479508570156) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 102265856147496) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1098983322371915796) (lf 1990851) (lf 1990851)) (node (lf 2105585) (lf 945837291111645204) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 972868784883023908) (lf 77978150488493595035746308)) (node (lf 778267) (lf 927848737836482614) (lf 778267) (lf 778267)) (node (lf 98531217821735768159698950) (lf 9298086847040151207976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008067021611204) (lf 122609505796132) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 756683911430455428) (lf 3359035) (lf 936842186350592042) (lf 756683911430455428)) (node (lf 127005875364007) (lf 1135026963804553306) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 105565330604086) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484325) (lf 1062947375842844722) (lf 16980484325) (lf 16980484325))) (node (node (lf 9346855575561) (lf 3162467) (lf 945870276460675128) (lf 9346855575561)) (node (lf 11142112669538808283150) (lf 1134999473395925016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134704738771093) (lf 123159530176596) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675403390463279188) (lf 1099008066416705644) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12282159239) (lf 102265520603160) (lf 12282159239) (lf 12282159239)) (node (lf 16845856947) (lf 100066027552796) (lf 16845856947) (lf 16845856947)) (node (lf 16980385949) (lf 1004400582834143244) (lf 16980385949) (lf 16980385949)) (node (lf 16980599029) (lf 114358605185036) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1089541) (lf 3326229) (lf 111055640920100) (lf 1089541)) (node (lf 1564815) (lf 1080966176089964602) (lf 1564815) (lf 1564815)) (node (lf 14698537163) (lf 100067101294636) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 1004413778718703654) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3260741) (lf 15838576696) (lf 11476770955)) (node (lf 57728185999369) (lf 7600761199080276983824) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 8265123229802647207990) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 1004411581708681284) (lf 16040943823) (lf 16040943823))) (node (node (lf 7674566190327676371080) (lf 3375473) (lf 8707908145663846449220) (lf 7674566190327676371080)) (node (lf 12550856883) (lf 1008906378532012056) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 8265123242996786741326) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 972852292208590856) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252196339615170568) (lf 1080953531236483100) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980074653) (lf 8265069172313467502620) (lf 16980074653) (lf 16980074653)) (node (lf 12986944728738332016672) (lf 1062926485121916940) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1007735) (lf 9002947933666353479692) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 1062963868517138468) (lf 13221666949)) (node (lf 15100813469) (lf 13826023502) (lf 15100813469) (lf 15100813469)) (node (lf 1663117) (lf 138550008840236) (lf 1663117) (lf 1663117)) (node (lf 7315742795) (lf 1564728) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3490127) (lf 134153707094086) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 95667175669776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056162730178) (lf 8265105217603160948794) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107241) (lf 1004417079401119814) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508531) (lf 14630469656) (lf 65424767508531) (lf 65424767508531)) (node (lf 1549287205854937112) (lf 105012487553032) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16443580633) (lf 1062924286098341896) (lf 16443580633) (lf 16443580633))) (node (node (lf 12550627467) (lf 837764099630121004) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 8264925063722461151272) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 882786897200971796) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 765693304271880212) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 936839987327336486) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 954876383787122766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535523139599) (lf 7822257252446690033710) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727060930605) (lf 14967046232) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 3178841) (lf 134154915053656) (lf 3154255887)) (node (lf 8633913991695749628042) (lf 864776894657298456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544182333624451366932) (lf 9298113881832055013440) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8255332403) (lf 1004418179583852624) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981046450943836164) (lf 819744752043212816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 1080987063388209176) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 945860934235734024) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 76969572335628) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361549) (lf 11677319203) (lf 10537361549) (lf 10537361549)) (node (lf 1663171) (lf 9297996775047603634216) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1564708) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 7674728321559367811092) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 11945787428) (lf 1335429)) (node (lf 1319067) (lf 1008913531129298998) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 9298113868637915480104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798631) (lf 118760074313764) (lf 7986798631) (lf 7986798631))) (node (node (lf 92368641532038) (lf 3522875) (lf 9002902914162754109482) (lf 92368641532038)) (node (lf 8486322021408760414342) (lf 1135039058432458864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513271052884099088) (lf 9298023804341949300790) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1957999) (lf 122609103093816) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 3178857) (lf 1062964968028782648) (lf 10035389073414974177288)) (node (lf 96218744414351) (lf 864785690750451736) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 123159664394326) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 7231754255613330292744) (lf 16443662549) (lf 16443662549))) (node (node (lf 13745439023113) (lf 138549404860440) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109995) (lf 7600923335263932383260) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266031145116) (lf 891817738975625228) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 17249050869) (lf 129751768203276) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 134148203675684) (lf 4630585349)) (node (lf 2214830105) (lf 12885450816) (lf 2214830105) (lf 2214830105)) (node (lf 14698504331) (lf 7822257251347178405932) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960349040680) (lf 12819185706) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624500363) (lf 3211591) (lf 114362363281476) (lf 13624500363)) (node (lf 127554691580040) (lf 6346436645261274316816) (lf 127554691580040) (lf 127554691580040)) (node (lf 63228026216531) (lf 105565599039546) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 936856481008582724) (lf 16040714415) (lf 16040714415))) (node (node (lf 936836693155217544) (lf 3506545) (lf 7969930299621600002122) (lf 936836693155217544)) (node (lf 16308986035) (lf 12482723864) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571270) (lf 9298167936022699835476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023639) (lf 93467615510536) (lf 2023639) (lf 2023639))) (node (node (lf 3959660571) (lf 774711499381112872) (lf 3959660571) (lf 3959660571)) (node (lf 12953428125) (lf 8855392004271011168284) (lf 12953428125) (lf 12953428125)) (node (lf 15101272273) (lf 105013292859412) (lf 15101272273) (lf 15101272273)) (node (lf 115457138689183988937637950) (lf 9932406804) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 1099005860212703268) (lf 1543577607)) (node (lf 1008911880453062800) (lf 14631067738) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027366541) (lf 8265096202707324796972) (lf 14027366541) (lf 14027366541)) (node (lf 16846266603) (lf 13289119814) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743109) (lf 3244369) (lf 129755928952906) (lf 95117487743109)) (node (lf 129204361732267) (lf 102264245534736) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206034056095482002) (lf 117660629778496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419314385) (lf 1062958370959122502) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 954876376337989656) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 9127321608) (lf 15101272277) (lf 15101272277)) (node (lf 140753999134936) (lf 7969930263337716285448) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1286173) (lf 11543273516) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7084369471799921393704) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 936830092729516052) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 114359142055956) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 22541129293831) (lf 3457327) (lf 9002956955159259398182) (lf 22541129293831)) (node (lf 30239724216359) (lf 1008919577168183374) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967755) (lf 116559910174766) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788191944845590572) (lf 15839256684) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301985295) (lf 3359067) (lf 936856480001851448) (lf 5301985295)) (node (lf 59926403964941) (lf 981870486713761816) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530389) (lf 8855419045659984740416) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 1062963868517261392) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 10939924496) (lf 10537312389) (lf 10537312389)) (node (lf 1405158271937331240) (lf 6862945485923151052828) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1843419) (lf 1062924286098661384) (lf 1843419) (lf 1843419)) (node (lf 16846315707) (lf 6272640659568023879692) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805813397) (lf 927848737299611694) (lf 10805813397) (lf 10805813397)) (node (lf 1459212463387459588) (lf 8265006128515753967656) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852630117) (lf 122607492284452) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 9002893894868871446548) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 13556596772) (lf 1335431)) (node (lf 1826977) (lf 1135014320695902262) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 8855446054063609479208) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 129749620613156) (lf 15638257863) (lf 15638257863))) (node (node (lf 1812045835) (lf 3440961) (lf 118759201898546) (lf 1812045835)) (node (lf 22542605918217) (lf 864770297587499024) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448465) (lf 123157516910646) (lf 14027448465) (lf 14027448465)) (node (lf 7584210991) (lf 118760074313784) (lf 7584210991) (lf 7584210991))) (node (node (lf 79724190736521) (lf 3342697) (lf 1099008059235991608) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 1008900880973791256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587159) (lf 131956025983066) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072821) (lf 7231790284410349322248) (lf 2072821) (lf 2072821))) (node (node (lf 48929945329673) (lf 837759151358033948) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953542829) (lf 8855301932278463594524) (lf 12953542829) (lf 12953542829)) (node (lf 778327) (lf 909804096918732812) (lf 778327) (lf 778327)) (node (lf 16980549869) (lf 936825693676175372) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 1098986069003108388) (lf 2483200005)) (node (lf 2214797329) (lf 981890282822516800) (lf 2214797329) (lf 2214797329)) (node (lf 14027415749) (lf 8265006130714777223212) (lf 14027415749) (lf 14027415749)) (node (lf 16175145191) (lf 105014769418282) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740152582155) (lf 3342663) (lf 129755526299716) (lf 24740152582155)) (node (lf 1400875) (lf 9297915697060171284496) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 116560715481146) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186193) (lf 1004421477313478724) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3422724115) (lf 3309941) (lf 8707836095766389784658) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 927847081589604376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 107764958093380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 107761266884616) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644171) (lf 981877088682983464) (lf 3959644171) (lf 3959644171)) (node (lf 2072749) (lf 6862963506918730334248) (lf 2072749) (lf 2072749)) (node (lf 843877) (lf 9932890132) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 909808493555646484) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 107763280150566) (lf 4765048839)) (node (lf 352291) (lf 16107044899) (lf 352291) (lf 352291)) (node (lf 1941701) (lf 8855401020266358947884) (lf 1941701) (lf 1941701)) (node (lf 16040943787) (lf 13959299135) (lf 16040943787) (lf 16040943787))) (node (node (lf 11611021453) (lf 3162451) (lf 129756331606096) (lf 11611021453)) (node (lf 102816082649227) (lf 113259361976336) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369429) (lf 138551351017536) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837136) (lf 945866978798223434) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220629) (lf 94568939282476) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1080977167783411736) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002650) (lf 860285394489851912) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056315) (lf 9002983960264349253640) (lf 2056315) (lf 2056315))) (node (node (lf 1279039888305635348) (lf 954857684640227372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140750441922720) (lf 8264961092519480180776) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892515) (lf 972882532805312532) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 129752305074196) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 108863060230186) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 1135020368882270286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 138550143057966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 16375513183) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892722831) (lf 3318163) (lf 1098986069003108408) (lf 13892722831)) (node (lf 1351139264859242508) (lf 837761893560287256) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 134704470319301) (lf 116562057658446) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 1044950569250971730) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 981874338628845584) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 8264898035527627112476) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980336853) (lf 76972189581324) (lf 16980336853) (lf 16980336853)) (node (lf 9298289549712696230074) (lf 6567806579146423091212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286293) (lf 1080959575597277230) (lf 1286293) (lf 1286293)) (node (lf 14295801989) (lf 116559507521576) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 107758515421220) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 7969939277134040809492) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p36221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6e1e8839a852f098c14b429384c60a4a14cc26305310bb613282eca2a302cc8a844d787e2135a268c3f109a10a46131829088370fb420d453f8b4e14fa29ec5a70a7914ee2d3853a86cb0f4c1b2436987a60da219fc267067d0bbe13282ee883b0fb420e441987da106220ac3ed0829105e1f6841689ab0fc426a45378b4e14da29cc5a70a7115ce2d28572a2530fb4894523d87e248f2913c265244d46562d39194a3430f4c8d052698d5a1b82933c0dd2409499609a8069052924164828835928a20d2907c2c120250c7e14882970c4a0c7a423c847042905be0b7920f07f5221e4a28886a4c71ab436d526180fe3cf292fc70f24bb0fec92dc8b1127d3f2e09f90749f8f3f1c7e55259905a24fa92bc06920ee0a5292ac6290c421d5291ac67b0d0a17aa894c0710c56107283bc105020200b2839d1e920ed0fee1f183fa9fff177401082949fe7166c3f085b09fe31f842a4816720ee47a49284fc99f92137427584e71fe13f267e484e509c23fca7e4cfff09da44a25eccfc920e62c0c1b88bd8a0e70dd491a4fc9967a323c1b98bf089a70fc42694fc79f8e3f2427690729f8f13942708fc6a4a70f5407e86e2a4a308ec927c1b703bd49360db859f249212c447b88f912ae253c41d88e903be0814291524b847a24340ef8843914e210a922c249248949260e1876b0962157a2dac59b0b6910060248400a2571aa435385eaa0ef166c11e85b09fef3fdc89684df225541d61f1804102da483c1fd44d38e06134a7e5cfcb20ee138c83a5247a1823f8427190e889a7056c26952458b361f842d891d322b524561f786650bd521ae32880a10b9a0b3448a889910d5490e0a884d4a48348ec91fc065052d48f62d285a7099d48ee31486250fa50cae130832aa4730fc40a884d2a3931f948e4523787e2134a91acb2906de2cf2919c61300b618e40429231923a203e47f880ea45f011c04a522d86d6063c04a522b87da187c20c517d84c618841494871a2fa21c2914c0ef0629185e30b86ed06aa173413f88071229489e33280b705d90c861ea8320a44b17cc31c5223863a488635a86b10bd5153e28e854e87ef0f8c1fb47f184be028416743df8fe20f7a90fd17b102548767e88f3d033e42aa90dc7c30f721d6a90cc7d70f0948561e886f50df20e6a8bac3e70ca645d490a5217807a0ff290ac25f01520b3a1fec5f907f922c647f88b0a427050401f84e5232e48468c8816c905b23fc416520f916620be44c882ea41b17642ed877ea41717442e9877ea2bb18ac8ae52098c0618848f352078d3e0f340778312926325344a78930a40b03f409943dd8fb20f1c12483dca4071a7c33786c8a4031f6c1ed51ff8b361f7424885b2a3fb0f8c2fc83f8a3f702848d951f9826e209a8fbd1e70fc61f4a8f2c25323c916f63f885bc90fb02a41664137928e21f2098c137043604c22dec5a304aa16f28fac0ff025d47ce8f985ff0bf644ca8f9d03d0bee40fa8f8c15b09ad0d661e58358a3df202c4555147878e451a694c03707f1132e26284cb1a5147b644d91eb92ae21c28f4c903107b253c41e51e78ede1db42f551e581fa04d28f1d02120ca0a7c7a151e18cba1ae214ac26305294576131915ca3bf0f3c3f583dea3bb0f3c1ef51db841a04628ecc1b90ac1475e34f86ca890716a40848482a3ab166c12491470b66474e4518909921624228e8c3cb06de451a8e7c04b230200b28e6c76b03860e128e5c3d10ef6472635387d2a38f09541ef51ad8b9a46b433b51c589da04fc0b751c38bea09c28e0c61900be10328dfc0b50bbe17742ec82ef039600b28ded14d2377020c8dcc85110172524405475d8d5a1b7a3acc75d0f761d628dbc92510a546d6156914ca36700c408980c6a3631fd445451af8b9a46b64908947121d468e12d803b234546ae35e91a98c9e19ca415c65105ee19ca3ffc8af0ffe20ac0b751a781ce079c0f98232a34b22b4492c9431249467e0fc812501cd21968cf8864a3470be413951a18e86064c1b448c19182467e4a388a8a33b23044a3884e84df00f412f82f30c0209ba8cdc5fd008213b41fe51998da61b3c3e951978bfe09ca8cac743032614ea8c9c23d042a16c442289571201464642a918f925a20aa8c6c7450e961f4a8c5c49d23131aac36f51878436086419087c906d51b8e3568320813302bc07340978132004404b46798b4616f233ac7490ea21f4a2e0c6790b8219d236ec6dd0f7a1b8a8c2c64f0ced460e2e38636a30305340a5823289071adc241517f87aa0c7a8bbc5a90d6e121a003c007000645da431c5a90905201e4038862917b23fc45e517d92ae24ba45ac94711811fd63fa88b4a2f7251c4325179916e230a446c8071119238e3ff88e29233001c000861308151fe63fc891890ff1ffc43f48b78ff222da8bbc64f085145d62149173900621a28b8c67722df23044a3892091931f5c365485d9292217218dc3d50635200e40188c8a2db14348b5485b928e216a8b5c3eb0801219e4a18866a2d304748b3c907103f24d440f5165831a06440165163831e062c016516181de046a8afc6df0c061b828aec071052d456e1e383dca2b3022c046802ca2af030c08a51559efa0be484451539eda40a417b9012a2a3098c18b82e6a29f0be47cc514d84b609ba8a5c06900da08ca8a4c3e309d20fda8a3c24907b5) (ReplayFast.packedGroup 6 0x4c8e3c393219226227298fc2c1070d1b36074820d0d994a5e94b86c8a63b16d448281b0a4f31f7493c91fea61b030c986531b86360c8435882eca633180498bc043262b0fd4989c27126232164459530fa2ce16d2986c0ef05820464903930ba3d6206a06bc08d01ae04c2984c83703614c1e8b1836aa60b03dc23953038efa15ca95bc23d0922030c8ff92b7120e083440f81188d131a242f540d181ae034401653018d1a1b72351c765036e0f243ec823d0b362404481888f107a244c1c3838503be07843c38785238e028432886eb027e19cc490917b026e212c166832b0e5e1a8c42652ff89224aba322c4a50fda094c2bb85890c894ab634e92aca5fb03bc97dd15b257a046297bc77725ed4be607d8134a5ef072c19e839aa5e71a7c97952f585a645fa979d2c125421b22971c83d108d1916971868d01be1b7c36e813102661a9c32280f908024bc621e8466a5df210c4a94f8385f23e0a976c1c30ed60e1a975c29f02294ba61778308a5cf019414a52e585d60e6a971c6ab01fe462c099845110c54b8617a905aa5bf49e42d951dba3b6078296ec62105294b6e0c381b0a24b139489252d9844604ba96bc5fb25ab0be48d192d3a36e19da95bc23d256d4b4621980b8a59f10bc24152958eca461c34f82c1125e47ac447929506254b3606e8132a59747ac18952c9926e1b2a963c16703bd4b1606f81328f5706ac41c88fc8d9b0e1c15f917e8d8f1b343d586c6a58708f42d952c184764afe3ef915aa57b208445152bb81fa45fa95cc7e122b54ade8ff92b5a3d20782959c1b903c14ac607e928ca55f1f848ad91d30b654ab60788470a55703c493952a9925a1b2a953c1b703c1496e92d83f4a54b496c38952a38f4e456a950c8a512714a7e3f988a8a53b20f4419529ba156139c850529986ea0f6294bd28f0b6920de41b88a2a52b08341c352938962157a948c5b3251f242449b528d8d5a45fa945c6b722fd4a263528314a50f3f2492352859e8a3cfc2738f4aa507207c41f528191c622ba93fc7630abd49f64988786a4f716c493cc78724ef244c4815275a3fe49ce8b3811aa4e30a9c81343df879e0f7a937c187035949b64028900849b09348ee525780c2018c1195249900221228b4c49122d247fa920c215121d48b608c86c9104624e2914c6ab0909488e2fe925ea4271d8c4a3520981e2046a901d01b0bfa40aa900c7d90b6147ee2708fd2a3b31a343ae51d58d5a0c7244bc897121947464478384a3933d242fc8f3ea38f1e142fb8786a34f012c8d3486b84be21aa8c9c59b23250c7e131831ea38b0f4c916461784ba185a8e1c3d52445467e1319240a32f098c92b4ff79f923fda8c3c7d7240545d61e391d4a2af08e48ab51618b3a49228a4c76f239134a6054917492b70f34914495984c648224abc3c72401255612d921287fb0f8c1fe494f87c634a243ec65310f9253617b91fa92931fbc36f49478b3a47624a2c21d230d250e3f691c6927b00fc8cb493584b6470a499c7e123a1242e022919e91ff01048e2432984c20ca2135c25b04d50c4e1e68312859f097c16742d184be0b42166c25f059910b61f3842c91f709148b045b38b3616ca203c3e5080d10361f2840c86b70f2c1ad427f84ba09fa13ec25d04f90a0612e8280862b0f3418a430f879a0c3a214c3e708510d761e5835c87070f241c14311879a0c42138c25b04e109b612d826c84e7096c139432d84c20cb21edc3c707b50f661e383d887f30f8c1fc48a7808245221fac3e307e912fe1f484be88130f94204440b87ca102a207c3e5081d12ee1f484ba897b0fa425e455d8b3a15722b0c59d0ac111c62d08470908b229c42248a5914e229244bc8a7112d21ee453887a9073229c41c4823914e208a10ac90b042921064858840919f242c4674899921623ea410c90b104120de4858836801f226400748599132216240cc8991031204644c881091072264441480191fe200246dc8ff11b5205e47f881691cb23fc472492d926a24ca43bc93510ed23ae4a288ea8293253c0a44913929e253247cc94f11f122464a7889090df253c437484d92ae2132402c957100923de4ab88f6919b255c466488f92ae223a442c95711092446496893c91eb24b447a488b925a222a46bc94311ad23164a188c4902b250c40a48f1929223c246ac94911a922264a488889097251c42547f3928e1fca46fc94711bd1ede4ad87b6921f25643db484d92aa1eda2e6c9110b99212e48785cc9093244c2e6421590960852422c84d042920964248214900b211410a4149904a0522007c805001d2006400800e8ffb1ff400747fb8ff6003a3fbc7f7001d1fce3f9800e87130f241c4438587920e121c3c3c9070d157e2ce855e8a47167c29145258b3e1492239c5a108e5109e1f3842688570f9c215442587ce10922d8c59b0b6116b62cd85ac8b5f166c2d74ff384923fca200c3eb08010f7e12a83dea47f098c91f491584ca2452921c3f1248547fe12391fea28f1f848a3526b84a248128f8c70323e1466e1f1919aa34717ec8d151cd879247328e0c3e523811b8e1ea86e2a2db181c8b6431d87aa0c72191c3d50645121e2d4848685cf099417342eb84ca0baa174c26505d110f61f7843c890316a4240447f8b5211fa242c5a909090d9e1e9836686d70f4c1b5436d87a60db2267c3f1099d)) (q (ReplayFast.packedGroup 6 0x13a43a78e169beb04fc0a08df528f63842a6ad1ef07f5534e01b83fb23de020aa68d4852299212645e8848a44b22ac3fc922490cb21941fc549d87a20f4c1ea82e9293a0b9aa67c80f298d53361e883d3029e0cfaa65c1fd02f953262b184ce9f9713b47e554c38086530c13854c780b60212a62c03f033a0aa4a0e4635a68218d2a61c8510ff25162a60c05b297f067404254bd8142031a308d4a307a60f543088613053201946b354bb8f8e0f443e883d307aa0bc4a5d85d90cce0a6400d82e6a9770f441ea82f105ea0ba471b54b98bb20a62a5bc8b310b224d2a5ac665016e0bbaa59c03512694d0e2fa82ab268552c63298428a95f00d40198db6a95b12fc47188baa95717d49a1d343126952a68dc8084a94f46e48a654a58b4203dc10a5461827e5182a51c3d307aa528631580710531527e0ce941ea93b176400d8298a937213c42b8853116a205c4928429018e123c33954878c02010ca435499a6b6077aa4bc1a7010952060519480a92b4d5c13954938c26101aa48c6bd0ce5523e293948d80ce106aa45c0a90ca610aaa44c5b70ab1521e139948590ae520e45883f8a903215ca3fc817019551f642a89110e1551ee1e883d328f3056c381833ea8ef013c8b6547584d651cea3380c6a8e30f441ea9462a8df0f441ea932aa8d71bac09f946b065604dca36c93b0e1d51ae1b9925982da496438754698142032aa33c81510a55136027944ca8cb181c8b55463815e0b9aa30c16d232224d2a2fd1830ce55176309840d80b61032a2dc03f02da464413854598c264892a2bc5272471515629394538c3e106aa28c6f1028e12faa27c60d0a161002a26c60d26cd512e13994498e1e244442a5447809e45aaa22c60d0801510e375870ea883181c200543f87a60f54a1ec065052150ee34f86c8a453128c914543987921d944264885910a226aa1bc7df25f7091497d4adfa86e2b7c682848f15c52b7e248848b15bd50de5728d07091a348aa1ac04307ea4c448a654318bb61064a18543384ca098c18e5431899a14faa17c7e70c921b6a37ec7010df950b63b28786a8570ce40ae86f706914e3e0169077271d50a601f826aa84f45fc19082d7050e17aaa12c25309561fb433c5423844215caa10c7bb0f921b6aa0fc035055217fca0ec085283746e413853a78fb24e9aa0cc7e90ead505e07c80fb00594af695e83daa82b06dca09c76507094d66123848d26b15046398818906b5503e160932ca81b129c692540b8552409aa04d4032801501e30083faa80b500c8575397836e4e5c9965403a0520aac87854019e7a42b41569018a7ff458c016833106d1473e0578265239d3fae7a7819f1fd54ff62458baaa7f708f40dc92b5a56a16c29fcc7eb27d14fde7ca82f9204d4fd67c382f920314fce81290ed05f23e4a9f8c66f0f154fbe0c9853ea63b090c98e53ed8ec64b7a8a7d02b229e43d20acc15902aa08ca9f5c04901294fa612891dca7cf004c00d809499a31d943b18cd0a7cb09449f1c7ef23b94f863dc87770ef6457c2f553df8a9249129eec7dd0cde4eca9edc28306454db617586af26d94ae6124889b25714f6635b810909094f5e1798deea5a3040c968435983120d629eac2c125d94f4e0fa9180a7a30e1c9e5915aa79f0b043b581c325724f361c393cb912222729e4c0af278d4de69bc83f8a78f196c17553c5a3da0c4a9e1c24925714f060618f6ca72b1dac9ca5397a72e07829a8c84d26a1476e11c88211082476a9dfc0f1047212349ded33122cf459c08c53bb820a0a3419053b9898214ea936c59b0a8e061c93685b4a76f016413f53a18d6e4e829dac66305d94ece3b18786a7634e5c0ef53af808e02429d6c18704294ea612193a8a757064c29e53a98a924e9e2d89277a4ee1e129d2c28526354b7e3ec92dea74741dc19053a182120c829cac2c1240e4e541c343598e620d629cfc483244e4a2a9cec7d7047219bc061922ca73747743dd87bd27114e6697781e0a72f210444a5395912221ca412c83510494e4e9778784a723012c073538f85aa45fa9c6c3870ac2226444a538b8372157a9c3c283063a0c6c3e49386a7130a0c190938784520daa9c2c4c123294e0e315807108354a2e084928aa7032064459537f900221a29bec7b10f0d4dee30a93798c721fe445553778a923fca9bac0dd23e94c2698483daa6e7011c92b802ca6e3088c09a536f906a227c1ed536d8cca218a9b5c62708354a7611b816703664a740ee5369907a0782188d1eb06214d9e28b916aa55f0924957536581f204ca9b1c16703b94d8647c8902a6bf01fc08d535da2b607849adc84111454d660788118a6af4c441fd51d981e248b243fc7ed23b107160e281c722b11ff60c18181065621fc3fe5355838a071c0165353830a06c29a8c92f0d914d1634f80ef11a22334411887b125e4d129a7c69f01de240448391eb103e24b49a2d207268a04629a6c67712572064495534b8fb64bea9a4c73b0fa51bf637e87d2a68f1a94189534585ee1b229a1c63926831fe4428533f914624242da48039006212299ec03d01954cee0338090a673198c17753378fb6456a99ac2390d464cc2999c0ef02314cc63ec85b2a3af241c496881f120247ac077869f23ae256c153811aa65f0afc903532d836e1d941c3532b8cb60ba2994c60d22d54c9e3ed9325a2b6) (q (ReplayFast.packedGroup 6 0x3a6a753c61300b6102a74dc64f0851114630984508fe3194417b87f09d0718549db4c898c2618e242ecc8922991fde42e87f69c4f4cb43ed93cb07b537d6417816c9b8f48448d14dc38e864fba6bcc0a30c9e45c42144d75807600d478b4c8990ba2142637c563248531a6021940682df39440b78def0c02010c26c93570c0235d20b7c16f1ca12f5e2ff86eb04e20cac163c137109d05be6f78d6d02de362213dd337100a226a0b7c16f1c9509e6969827082df05bc13c827b1b7a13a47388e111cd509ee6de813f09da080400382a10c02010c138884f026e0f441e7827b078a1e8c73e42c584764d7213dc62f0fa21f0418386db1c9e001c13a83d3079e0d3415a832917ae2dd45f0837f04761f7c9ae416f82de09e671b830128e105be7258dbd04f205bc73e4279827e180402183e3000e09741e883d50dd64d5c49e827105e231a413c827b04ee31bc16282c7249105be0b78dc30c02010c6fa800718d20d346e3416f8c02010c00383d1079e389c6bc813f1d0631a41a68ea30f4205ba634c3d107a60f546448c69058230c2741c3071ced35e63008043000e35e47414e578c02010c1394e2785ea385e30080432929380e0cf80849bfb180402183f89beb0bc4a4a4de78ca219da493c911124d05be1e281d702dd36de09b832a9b6709149a54da38c3e523a6d0c19d15f936762e4832a9adb37bc6b686010bfe0d0c7634d75808609c46ba80069b2f0fec8d286729b27016414f941c9b0b02441594d6d9ada36f47278e5128f636142718e669b0b001c0218d789adb394400380431ada250442c82711aeb0a747274d6d80860d14a3d80071ada368c6d98d9109c235e26b6c14f1aea010c0038d6d1af30a7498a4d7589b2012ca654d6da99a1b941928ea71ada1c3a6b0c007053a0a7c6b04d6da8f60c9475384e11d3535a617c914c9abf184c02d86370106123c2054d55923e2164136461184da17168db867288a3016c6f340079c4e528c22880071cad11462e28def1c4e0a6c1568d54800f17146af8611000e37bc2fa914d10a21fe46b3845108a639826b3c6131acb1af431b4d5f9cee117c22846118c2211426a3c083246218da308c3f31bde389c6b286111abd11462288d471b12359671382f1293a37bc1798e369a8f001c6f785c50bea09cc0038def0b8a17d442b88b107f23942228ce5108a2001c6a34d55a87e35626a3cdef0b8a17d4a428def0b8a17d41394451800e389c7288451287e0a6c6f785c50bea52dc1fc4451800e394471382f1293a37bc2e285f529460fe445488b51a8e359c6aa82f51aea114422e8d691ada02a4329846b0851351e4598859000e37bc2e282ad1269001e6f780430076001c6af8d471ca1357e71382f1293a37bc6c282f51abd351e6f780431c4e1846231844b2976357a003cdef006a00ec02185c50bea389c0038611117e2164136829b055650fc6c884631ac9184671385c51bde00d4308803b00860004a518d471d56364c228845d1d62379c75a4d479c4e17146f780350c2200ec00094a308c611542248d971b42379c6ce40079c4e17146f780350c2200ec02185f5000e50fc14d826d10a21fe46c48d791b6d001e6f780350076010c2e28e27294635946a38d671aea115c2258d6d000e35a26f3c46b0815377e0d0816c9b9b51cc8a64919814610a2003c46b000e45e448c4db79ca2118c73b4d798bde18e26b9c6130c6d35be065892b2309353e03293ae9a9745e4214486990d2205ca3445c59ce2389c1e983d522fa1884158829b053200440298f050b8a353c6fc8db7295e06746fa8085101a20448c788b302da352c6fe919b1c05352e26c94648b8b3c1471383d307aa188414c8053002245f414d82b11ae635bc30085ff0bf6357c13588570b8a203c6e68d4b1b8e379c70b94971bbd357e71382f1293a394473b8e3708c60bcc6c445c59c4e3c141e983d522fa35bc2ff8e4f0bf618042e282b11ae6096c3108299003a014c14d884f10ae35e46af8d651aea1fcc23184491a8e028c6b44d79901e52fa6b7c3d31c4e0f548be82b11e0a35cc14d8d6f04e135ce01f94af1a9535be9b38f051c4e0f4c1ea862105320074008917d0562528c11587cd10ae20b445894d71ac2352c6bc803f07f235946af8e170a7a35cc0d0816d09b2137c6b794d98dee48da70bc6050a1645aa6afc13f0282385c6af54d79c4e3c1472783d307aa188414c8053298a36f29b3cf0507a6389c1ea917d05364d9ca57827126ce215c458894f1c9e535c9b38f051c4e0f4c1ea86210532014ca628dcca9af1c1c71383d307aa188414c80110f821f34303916b0a0a1d5a9b3cf051c4e0f4c1ea8621053200448be829b0562352c01f827110ae22c48cd8d650c0e535c8b6c50522d53c161e98e2707aa45f414d82b126ce37bc2ff916d29b235947829312a9b337bc01a916d26ce17fc71383d307aa45f414d827110ae22c44a78e50a2db4d9c71383d307aa188414c801122da535e3e087cd0e0e1d5a9b3c3d31c4e0f5431082990022535c30393671cf92b0e1b88ac29d4f3a9c1a28e82a9af39446f7860107a6389c1ea917d05623c1414d9313a6260fe2782c043006e353a711c5e105dd385e1e883d328f60cfc37c8f049c231d3c1a44e0387a60f548be82b10536528c7018d4f1b6e388c01b819d298e20348c78df502da) (ReplayFast.packedGroup 6 0x1062ac4c6b72ab1561e24f86b88c6f185431b55858b6e165aac1c24b0259560609f9530aaff0c6417453798be64de2308c5fb0c21371e01d8dc6a71f50cc9c75427a442509a9f0c7c527c149b6121926c90d70bdc4354d678076359aabec5f3262d35962f78d64aaf700f41fc54918bde5242a1ac6012869518601f9460a98717cca6153f7a7ee43c29f8c7d727e14ea63ec93a8a5e71f7c97952fd848a4bf28cfd43f233d55a62739568aabb186caae5167848e459a6b4c03b1ad155e601f8270a697096c9a553678c2a4d9aabbc03d07f546162fc9184a35717bc8d554a5879a529297fc24725fd4a6611f9298aad70bdcab55555831e55529bac49f26e948f626c923ca36b00d48da4e83854e3a0aa4ac60d292935d60218d74a8af13dca2b557584764cdaab9c23d2661485e1f1921690fb097c43e4943879e250a49ec25b12794f2618293c8a45303fc9144e339d8a38caab8c217044604caab7c017003244aaab6c5f3129d55ae0508651059955a62fe83faaacf4c6c17355658866040c2404ea58be6010c75253ab8e864eaaab1c61b0c3a1f4aab0c0af015645faaafc06f082d50c600e818d2861557632a86030bd5556e2c9858509a955663118418aaaf01ac119555585120daaa05c2af2815554e69295519a2615245aa554f8b5203fc119554d848206b254cc23b048a090454c554b8d5e17aaaa4c7c510c5459e077849122ce47fa9aec23d0fc24d728bac7e122e9551e33787d70d9111ce078848f0d3a11caaa2c0af05d9550e3f18752aa83094c2558132a58b0944962537584964dd2a9fc7250eb154f634e94cca47b137c27584e91d9248f475d553b837254d2a9cc23d03bd54de123848d266154d611e81e0aa6708ec95340f381e203cc40980c6aa631bac195552f91be12faa28c51d28a154b62a28d16a72307ec0578301272154ae68585471a1d54960d0819f1ac5361e17a8d869acf0be46b3551988ca3882a87c7f90c71530601994c0a9d3169c2d49518a253169c2d48e59225238a2a59c5a70b52543a8bcd19122f14c4e0fd93909bbf050426f8ddea4bf13943875179807e05b28b4c04324bd3b1676287cb0c5e1efc3ad4ec58f7e1f2c3178e7b0ea93a9615582709cf7168c2d38e658e4a156272ec2ad2965360e2d385a91b0538ee05782ea9c6b010c9894dc59bba47c46e24e0f8fea47026f9c24722d112de6f9844d096d318627d923c896f318425b8df31cea53cc6f6865105ee17bc2238e01007a0fe44568925088252447074c61896e388262fc6e90e1d12de6f98e751cf638ec25b8c5f0b4e16a430a86131c69317e2d485f529e6392401d85a318be453442b8851102e22c43fc94bd07f218dc0868ec50d7610fc72e4c5f85563a9225bcdc11c7637cca798e7b1c9239d405d87cf0f7e1b6c18484b7297639a225bc25b0bea12dca748e58896f194430984b70882399225bc3e90b4e169435e917918be12dc630551191662064a5e4e3b9be653cc71d4e4985f20bcc7244e7b9be653cc73d82f31c7539ee01d8e750bea544445983f91cf5544673a88592a0939ee6f984491ca9397656f8ef89be737046f9952b007639d42fa825b1cba39ec17c91a30c9e028ca5d952509b2144c28a9510aa5754ac8ecc5a30b4a4762a95ce7509b2145422f803b1caa3a04a5d8e690bea1ba492f54ff88d653faa88c3e7109e215c45883fb1d763b24a8886e9109554a645a8eaaaa4f147474a55258b46169442b8853102e249406586772a47075ca90c7810b2d46d62fa91b49c6b3b648948e34aa3f07fc2d185a50a2a53baa8ec65b05d9546e1a68e2ca97713f4a5d55199bd644a4703551784921f841ed91d31fe5545600a916a904b20940d55513891a03c4123930fa61e046aa88c5a70b521854309950f9c5a44a4757550d809e542e305916aaa1300f4065881911660fe2a83c65b0d2954162fa803b04e5540e15589348fff1ffc1fb55019a2e122c68c54ff80be186420547fb8ff62314755405d80ba1fcaa7ec5d105d953ee306850b288d53e6a0d94c6a9ef169c2d494a2a9eb13cc20054f38b4a16a4a78c0b70cca10f2a77c7a30b2d53b600d80e681eb168c2d3855881e703cc07a87f2a9d7169c2d291f0a9d3169c2d285a9082a105c2ec801b0879539e1b4836b0666539614585ea9beb229c6fa88b2a68f03dc9a354e3847a538694785b2a9bf1a2c36d54dd91e222aa9e2c0f70d4a4f12a6dc7df0d3a091424794d7a5520f6aa66c7dd092247fc947d28f0d95205640a87faa5534aa44504d5f916620446af54cb80ca02526afcd5f298d52fe26c84db2976369a6c7c5a70b4a04e40a0813f1b4e363c38184d6a907520c48e54bb8b4e1694a5d523d8dee48f2a5dc15109a152be6d38d8f23e30fc48f851d98f4a07fc2cb4d5f91561fe4459881111521fd43098d5f1d4e016c31b80830d3a08fc8ec4d839b3644a46c154a380ce105a992c7db0ec64c926cbc64f0bf2365aa4dc26305694ff69fe8ba2a92b13fc200541d8fce1d6a9f7c13f0dd605b48fc832ca6cf17cc9abc2a50c714b6610b92d884fb017c13e534b85f224f279cc2f31e714c568d192d38146193ca4d52118716489a8d7c859234545e68d79490a2e30bac2ec82949acf17bc6b38f17a6824532782c309074a0bba763c0a3018d3ad60e485729d631cdc2ac4eab8146)))) (q (q (ReplayFast.packedGroup 6 0x9044ca5701a19243ac85d94c3204954e60dc953886b334ec1ac8cb0addf336cb778cdca74b1f143e49221005a4e94382815128555bfe2f584cd22b15bf63ef83daadf742eca689024991b06e40db8c8cadf31f7c36451fb9942122c64c4fd9a3f63f62b7bc24103555bd6658837116dd5bce0a7817cade3098c15c56ef8916334a94bc7dd252d4d8e11b9362addb0924b75c7e10b6a474e8e993c2add31f7c36256e78f7a1f24b72c71f0ea95b8e38f8756adc310bc24056df8fbe1b14b6ed2a1257d5b6eb568704abe3034caf854e7ac96539aa72d64b0326579cb1394e4a8cf0bcca3356d9843208a409756d7ad46090411d8af8adab037c23356d38eca06dc97756d18ec64e2a977d2ef0f0d5b3eaf5833ead9b037caec4897aae6225c99656b38fa21f3c32f82ef2d6602cc11956cb891a334ab64c68d2d295b1e02f827e9557090411b8aaa8f07244c3c156c5abd600b2b4cd6992b160acab61c15b09a95b060af8348ad7f0e94b0254d18c025342b5ec0450121529e1278678a223529c0424ffba3ba08641b54f579eae3fec88846118ca21842b5dd65b06d9585e3e287c92c2d5ae62548466acf359e45a855eb8fa21f3c0a995eaad6f0b6405c55cf839e573ab5ac25301fe128409956b3816a5a7ab58c26702ae4562b57c5df0bca1ae2b55c3ed2d555ab60a8817cad570fbcb2996a981fe1202adec5f92b7946f601a91bcad4f17e4ad144c5898a14eab52c3ed0f920accb5080712d0d5a8e124823d04862bbab50d55527fd5a7e32f82ee9ff706747fd569d84a619e206dc24b01b604b2b4dc623082956ae10c95aaad23173cb48569980e2556264ec187030a3272b0dd6312c35597e10c965e87570c241d582eead2f2d1411b8b9cad0b1be4b42569584ca0c22b49c0df02615a462e886b8ad1f17e48f744c78f8a1f242f38705098e00b2b29c5dd2ca55a1e3e887c50f9e1ef4b4340ad815a02ac119568d80d61062b45c65f05d55a2605a8232ad0f48ec14c53718c36189415d4217842e4dc2b42d62d0a315a0e011817cad0309941338a3f2b822882b2dc2192cb559fe0dc8214acfb06e48c9567b8cbe0ba2403c807128159e62458b48a74b17a42f38339066e4e94016494586322512b3bc549163159d62ab9424ace727644ea85eaace316442ac566f8c36192ab36c01f083159aeb1786dcacd3098c1595667848e12342da56658bb6178435c41ad846e06b41ed495782ce09044ab81ad913e228c41a88410359598e10c853aacc30da41b3818f0529597e1148134acbb0fc429f565b845204cab2cc4c30a75595e2ab96558e4a5062b29c5e30d71594612580ff01ba127c099564f8caa1a52b26c7652751592e131826706cd575e32f8e3a835b575c0d65649a82a06dc9d856478e4a1d5ab22c3332341552e359954a920b1f24b1b45af82ce16bc48281aaac871f443e7918102f9590638c9418ac7f0a0cb1c56378aa658dab1ec2832bcd58ee025817cac730ccc1b356238f7a1f24b115637898658d629d853703221062b19cc3906e230bab18c3f107da14dab17c465026158b613383f10e0617aab15c547188d4e6e9cd9629850625124c6cc4b0916310a4c5c98b131a17aab13c33306d158960228094ac471c643aa56218f7a1f2438c8756ac3f1dac0e1855eac3b09941319598ac37459429e55fd8a7a57f429b561981660baab0bc573044214fa977d2ef03bd0e0e3b28382a4cb4b9c932561582ce06ca40ac8150195584e1c582e8ac23208444a560f865e4682b06c19306d9582e0c48522ab5b56b498d524d82ce4932925d24b0b652b26248848b15915826121823f1579581e1ce9605867e0d22b01c06709014b3612592ccac031f243de8754abff092caa755ef8916090caf755fd831a1352afdc4652bb157e614182b4abef08f4953541b8fba16d2040d41b0101569e30994aa9a67151c6994d7380b6569c6b955f586920cd41e255f3a3020652af8c0d922c557be3ee95970b6957b641b81aeabd7055c11955e981fe02b4058954f2b76120242ec85d04f9579e0c9836aabcb15543ad55e3808609c2af0c01d0121534602194d084fb186413e55df8476255aaeec8f91139576e384884aabb3094c2538132a8cf00ec10294bca33b00ec0648205a8ce45320f2c1b927324eca0f1d19d085506ce0f1820303c906be0d98205035d575e10581deabab13b470b55d38832041418d5589ab7e01c4ac455a9a40a56a2ae8ccdd19420dc45a955cf83964562ae6c38b0691572e036829697c32c345fc837117c157262a9817d069156a6ad48132ab6f02b4adb55c780920242ae2c0630a7d30565868c150a92307aae1c4a71a4557060e9839aab7f01c414a55ad820256b2adec05923dd56c611195b1063556ee037852f083556e6032806306d953b600894ecab6f07b4073533f84924cfaac8c0132b2156d63de87c90e46191c3aa55b380663cb2ad8c391016a4c6aad7c39105d956b6057831aab5708a409655a981fe1ae299fc7e1267e451aad3d2310105569630a9378ab47016c8f755a18046039a066c28306d503260668003019147be01b91eeab3f019c9154c53891a314a8f7c08323de253aacec0fd2b37092c06e812cab3303f418d5597920e24b4361559586321ae2ac9c24b0269564600d8090ab1f085c111812cab1b1bac911558b80ce) (ReplayFast.packedGroup 6 0x4c4685790a11f0e40642fc97572622468ababc3f91bfa00f47b751a5a34a0fd2a88c03d2a220fe2847d0ad20324174bab90a0a0633e7c84782f32061455600a801d0129454e8a98f2722aa0bcc7cb576180ce0252bafc61b0c0e192abaec1d524ad5d6e58d8c570a8e3152bacd7351fc3139c2748fe0963b150c2a48b1caeaf0a8471a5755802e007c04a5001891629827fbc0672ab13f2630d86b89a6b3fdc7e484e909b64002699cd331a695d4e31184792b155cc603297409c1f383c4544e358c0238d2ac6d2052e8146e62fe804109da46e2923c03d2b193f66b988fd9248d40467ca82a11ef13fc67f890112dce1b440985751a48a2dfc1ba8af8a3eb094c25091f4adf303f409656e98c4a0a4a950d2a12df934ce6998b652d87150c5b44d338a9234ca948c7dd25221b22808c3bf2021565e0bd80509833151460c55958fba565c2d955438c4a565280acf3d215a0a9c82e50118b165b9c30d827d0c96174c2e890c31fe204c4ad59011093e550c7c1c7c91f0540461d487c92cf60bb435b801b2ab23e0e2c885832d8526364c68c4c9e6b3cd417a8f829e6b3dcc17b90149e633cd481a90111e613cd6b749011053a3cd2b74cf4f053e41c2808c2a905464042793d15305ea4552789cf1305ee0be4793567997fa30142458c06a5434a84b7452a5a54a4afaa58d67916a54a9695096f8a49302a4a5851b9a54a0fe282bc05f24913fb68dc826a9fcf17f482b4d97806e365a7f1cfe31fda13847f3574f85523cca83ac14109c641d2ba6c0372b195d2e70b8f3eae93138491157478bfe43d2ba2c2a3200d41562fc85f320a95d0e2fa85fb0c0244baba0c62505295cfe87a84ed1fbd52ae30a82a129555cf601b9222a40713dcb565119a40617fc30090c0a1f343e427684e3223143e687f84e521f1450e14f9142ae771af47a45739a10a0bd48765737a1de13b47ed5735a18242ec2758fd2ae5f012c27e96aca4e349c47a3972f1e5149c6b9a9271200d5cd6156829f20d1502ea00940b1e8e0aac7945733915222d42155731a48e139427690b8ae5f0ab41508f32abd723042144ff1adce57ac36886ad2cbe1ef43e4871f0b1616442c1875704fa0ed43e4972f2d863fc4b13917cae5f186c3e495891fe15ca67a48f2905ea3cda83fc29f20fd57aeb73861b076a09f43de87c90c961c7c2e885d3077e0ea4aa2858b0b22160c22d844f2cbe57ac10d97290d6e550cb618756ae5b344467f848b1a1d5b0eb618558ae53186c32587bd0e3e1f24b4884812b121d5c7f8c5411fe20dac5ec9719a0ba3cf414f9018adff3ccc794829d1e795b8e7a29067053e4092b67d0df05ea420ab62c44f2d515a9e30d96998c06192ab2ec2ad1eb5590e85e8e17204d550e31195892a8557aeb2f82170fa204d4aa780fd2d21568eb2f8217026a553cb465543ab321ae29d2cf45204a0ab48755371967a152466a534d9a2e15145a8531b8fba53828ddc71f2a853fc65f8924518093ce6512899314ba294c51c8ff1134909f61df827d21853c4e78982f51e213c6678c8f391e61450e02c8f5aa0ff016483f514186325a2a89fc64f2101430e3de87c92dc541fe2fd8f5aa0c73f140ce90329eb700d48dd8270900f136c2738f5a8fef1fdc26d84e722811fde8a184e1227d1c2e13396c484fb1e942c8858b05361e043e495eb20fe02342ac871f2b6a5b9cb8c83c10802186c15883a92bce4d3418586b72c3a03f498d95992b16026c0118027244e05f491097270dca1fdcb8d880721864e94831827d10c2217c4588911242e1c2c9235063a00e4dc483153a587c63db47b18f8d1f223de412d80430c9e050402f86192491430e80e8f8b21864dc632792d48fef43348148f9720d6439c7ef83e504b600ec02f827d02821fda9a6c08d0b224d3424f812302565994b2196cf2e394d362c187a50b2210043e484672cb65aac32e91e1086611e429f96ff0bd2597283fd5eb0f4a16442c5810d0262563cad5849f0e3e56d42c1844108a65cb4b0e80fd20fe1562403d0b32182417c13e85f7100e1c2a83fd37105361e0415996992e520a1418c85e701724e9401795a32e3641fcb9796a71e2a4d3479b572fa0363e24a3a907ca0ff40747c5947520fd5cb6af581310b1616442c19371093e12a4ad596652e521562b95d07b269a3e1ab94c7c92d325b0e29f965da4865b0cb8e55eb8b22037406980d92cba047c09281272c865b9cb8c82b107525c7498d82672bd65aac8ac56a5808213b4911506180b6016483055a3a17e43347a490f50bfa568ab2ec0d901a616442c587c92d4a1adcb0e80fd057a0acc142922b0e3e56d422d82172cbe4e94b2e8558ad4b036406980dd0b221f2415e82b304c65a94324871f0752116c22796ab2d525a84b329687003a05f4b0257278b065c7438184d4ae4b1c0cb61547581420bcca3a5723890210bc0ea5721807e3c7ab8fc5fb04e15c763d18348a69b194417b80a1269a031ab8dc5f923e55c6632496e6ae2f5c246315715a0420be47c7549f9e8a4324877902521563f6c02d949eae27409c84382f521e15c4683e82f520355c3e80e82f520fd5b5e2938558ad2f5b5cb4b570d8fba4a3ab85caf106e22e3ab84c7df25524b02b83d1eb268d33060db82c4912706e40db8cc090ef224c43b9346ad2f5a8cb4b5705849209045a857038492)) (q (ReplayFast.packedGroup 6 0x21642e98db9283e084c6e48e5705e2350c98980b1015e39026dcc07f1c69350e6d28dbf1b3d10266d28d7b1b32515c6d4421391662164109426f8bda253c6bb8d51008647f205fce7f017e174c2f685a10b3e350c02980671b720fd445487f5116a237c204842509763b447658dbf04dd374e27e92429b73350c0338053017e16842cf84ed09c236e445487f5081238146e98ed09b7337f48fe8db91c2600f4af38d7e9a87350c9d7826e9c3f13642738efd18de3b8a6dfc4fd18dd09be1378df09b5f04fc1a6953084df02fc167826f0cde46e46df426f9bfa22cc42c893d1b7d084e17a8e56817f350c03985ed0f6a16842ce820904261eb470f80432f265ec46fe82cf115222cc45a882f10b21fd472286031e023b541378de3127a0bc43628937104204548ab80bf05e623fc2138e471d1e4844774426f8bae17542d0859d008e0544016809b084e3ba405880b71b5e391c137829b011d3b562d0859f00a6019c2048ed69c8b387c6fe88a90fea22cc42c882f116a01cc2d0859f1c8a3784be0805300ce102476a57c1808e023c746c29b1c6939163da85a10b3a082410987ad127a0bc43628937104204548ab82f3017e23fc72284271d1a0e2c9138ee6af271384be24e1f9c3e38726a1c10d1a86014c03385a10b3e166cbd8849511a61fd42048e049a8704342e985a10b3e166cbe084e709da13846a197b1092a234c46a87f5115647f400084091c0a36e470994571c31350e08685ed0b42166c6a1979307f15f0608685ed2f815f161fd928109755f0e6d7844f1dd112ee2ce859f0dd212ea6a1c0431a86387e3018e1eaf8316842cd84952f1e0fd26a1c041007a00bc2eb85d50b32350c6d68de1024a047c8c080d300590ff62ce859f09c21ba4be083fc9ba7010c2e985ed2f86366417c8e571c2e4b4c26c84ed1d9631bc6e957c3af860ff445488b5084a113c76557c389da579c6e957c1a50212ea477c8df11dd02ae05580b110c510962d0859d0c9e1092408c08310222372a49c5a10b3e524abdfc2ab2af15ef60518426af7717ecabc44bd8b3a167c0a084bcaf731af424957b782a200b2bdac59b0b423412bd9c05b08115ec62d0859b1bfa5e4ebc78494859f16842cd9792814f45ec05382cf03761fcabd7c6f106555eb6327842aaf5759eca5a8862af530f4c39c87d28d131ca43e4835b04ea0c8233fc67f0d115e8e03897a2af4f190c31f85eaaf4b1cdc3aa514ba2960a62bd1c62b08315e8639f853caf3f0e4c9da57958d5a1b8cbca831caf3b12942de544b8bfe512abcdcb7b00fe2bc29d8c1b727624cb2bccc01b02020a5c37146fb8dfe1bec3e957978e761f4c37f853eaf2b040417657939bfa5e3c24957918c420a5abc7c8d711595e3625286e08deb1bd437987d2af1708e406181e0a5131f9c3ae4ea181ee4a2274fcea11d3e08cabc4c6a504ee256abc3c1df107a22741ec57858e6a1ccc2f557838d3e256a91ac7e7246a1ccc38a87548d931a7424786c8906f20dcb7e57818fba091c24885b48a6714cc037841a81131cdc29e408781120004043577f809a5192bb4c5d90bc2135400e8418aebb5d74bb482ab054a401abbec4152d365dee31387d290e303dc4385779a7060c8435b969aaeef126c9ec5775a86600b483b806506415dce00b801f01255dc612292a4aedf09148ad48718d3e1b244388314a32327644fa8a25252a29b20b4c03f04e246440b457598bce17a4a15802cae6f5d4423f5735aeb25cdcb9a566d8bbe59b24eac9d513b200b2b46c5db2d195db63b28202aed7173c2ec8694aecb024c030806709095d8e2479436aebb42b4bb19018aeaf1054ba8c41b00d6218a7eed0e5217a138c7ee572f8cae1a52b93c7c50f721b6a9e8c7c50f721b7a8f3c6430c7e479a101c2c10fbe1a7c1018313040e08349e8420390e647ac448889b070e080c95f571b919e21e2b8bcec51ce95c363f48678adcf1924b38c7e70dc105c630084e30282516a0b5c171000a05aab2cc61f0c95538e3ee94e2ac7f0fb4bab4b2f86ea0dbc597563d86325cc267ec7dd0fb233f2b13c2f3210d4f3e12493ceaa87197caa150558c024152af3c1fd2e5d5716334971a955708fc55555bf8e765962abfc73d2c4d55be39e963eaad31ce4b1e53058d4a4c12a99c65f2afd50c639d9430a5ab00dcab44d698bf635a2861c7432bcd03ce31595be813b027407947fd830a1ff213ec3bf04f93fc603395c484fb09f48614f8385f254ca13ec58b1fe25b9c13e8c418a0a510213ec10d0f025d947f896e704fa4f9c38f83a92eba4b541da83c12d2e186c31785410d2e3e0c24486d10c96174417691532ade30fc6209589ae1a506aab7d2af2e2e5d427c1cf830e3e5d7413e8ff12dce186c3e887cf2cb655c4099954f24ae5a3404a922f2b120d24b37956f0e0659c27c1cff12dce09f41e0915504323e0c35586431fee5dacb3884f12d5a5c9ab38c7c92ce15dae3558ff70e3e1f24023956f06921c0cb38c53f2ce13e0e30d864b0ba6562404a80671f055cae2848348ab131c7c1d485d322aa186c3e4804706920cfc1b595891f054b5688c90af203242847c3804325aa5cac32682ecaebb0ea41e0827d1fe245549f387d10f9e011409280950b065d72bb4d069053a409abb3c6252b115d9613e96e72d4f1b3cb53576385424172babc6230bd5) (q (ReplayFast.packedGroup 6 0x226c33391eb265d2a16aa5847f090a10ec11497a10bd511ee68a842f1a2a109c244847b0ae6088c43188b98f921ef43ab447b891234542cf859b08f62a145438003016239fc3e288dd08fe187c45c857d1a6135c611082292a9215ca23dcd15084e12246a6847b0f921f1423c94230a7511ee2448d1508f608a46a8447b8912109c6a68d150a761f0c23d8d51885e218a23dc22308f615ca6a6c5390a6e08a43e484849a9317f43874d41ae1a1cdcb314d2fa6460f6a696d35b07b534562a584270b3a167c68a8c6f8e6e5062479c4310bd5109e696859d0b36109c68e48b989b23bfc27084e51171109e69684270b36160c69244279a5a167c2cd8d17084e352424480b11a5a35042cd88f307da34bc52d8c6e9a5f12242138d411a9223cc29683ed1a7e34bc69680b10412166c3e28eb514b62ea4661954b0e0a2d4419281672c91352624480b1084e34b46a0859b07e2350c29384c908fe296caa54d438b3e166c68b4d418b42166c6968d049a7f074c9814d2f9a5a16742cd8d1d0afa34b42cd8d0e9a5b15dc2aa82129a5716746814c6f88fe218c2938411044623742b948f3ac2e11fa477c59d0aee343246ec7750ef217aa46cc6ab10c5235e07f848491733b04a238de0884f16742cf84271a2a16842cf859b0aee10bc69644278aaa109c2a5c59d0b363472213c427000602c473f88b90ad2158c1f785a10b32166c2bb842f0afa29dc69584ed09c23bfc6a08ddb085a152a45cc5690ac6109c1f78003016239fc2d085990b36111c2bb842f0afa3b0469f8eb914ee34ac272842d1b9e152e1a087510e0a558c2f544bb802e00a40be443580265a0a216c61d0e7617aa213c4350b4216742cd84310aaa34ba204c6bd1b71000e2138e7f000610247294427884e000c058850508021184223842d0d7a36e46a88e08885b352446e8d7e884f39fc00184090d7a16842cd84271b7212eca49842d117112ee75684471d95109e73f80030812109c25d859f0b363af475c84dd11de152a25dc42700061af46dc84bb088e3b8a25dc0030d7a36e473f84bb09ba111c76f44bb80061af42d0859b1ae223cc216c8d70925109e73f85f100061af473685a10b36124c46d891d0c6618f414d84091b72236447a8615084e11842238e091aa2367a213cd7109d613647598dcf1c5631bc2b1815122ba591426844098d7a17c41fe8db91a86234c46a87f51156524c8cd83f523fa253c270803d1b52113c6e440039cfe17c472080031d86350c784842709da13846f18f01085a149c76b94930fea10244548ee907f200f470c442d82a213642cf859b09a215dc68b44278be23b0c6a18f090b3e166c1fa88a90fea237ca4984bb1dae3c0429382130aee13c4698400388ca000a204c5a10b3a3532001ce8f1c8239fc2f885a10b3a11347238e5308123664a4988b90fea231445483f9000600f42138d9e881339fc2f884e11b4a13b42a085a10b36100c29384090d76124c46a88ab07f2253c01e8da8881339fc2f884e11b4a13b426c80b11cb610b47098d7b081205442f084d10b061a526d2cda51c263b7a723ce411ca611347478e7f0be20fd445487f511be524c25d8d991b16167c7098edf09e2391a6cccd991c263b2a768c04726753a3e7368e411cfe17c46a18e529ce7384c7714e478a4e342a722c04d22d5390622f8e7891df23bc25d4e398cb217aa70fc8d71171386620f97c2885b17c470c83051c3e0fe445488b5085a38e270fc0431be138662f88d8b1c2700f405f8e0591820fe26d4cda5081236646a485db1b5137266cf8edf2bce3752216c5a10b3a02a4329842c9b53523c6d448dd8d7a16842cd849311ba216472e4db98b42166c21284931ad7235446140b1816236e46b54dbf8e6e1d4a6dcc6070c1636fc24486dd0d7a36e26dfc60b1cf136e62ce859b1a4615dc68f4dad803a05f26b8c59f0b36152a6a8c5a10b361af46a884929ad702c46b586071c3a182c2f68d709aef16742cd85850b1a34726b8cdad00763c3417c8447262a3b9a6b5c461016135468d788dc98df167c2cd854b09b213ac26e8dcf18de3ae2058c0b11ca50ff62d0859b2f71084e2ce859f1a2902c60588e7f0ba617b41fe8213007a350cbc983f911521fd445a9493017e384c7028e091c32158c29384f1099d084e73f85ed0426138425d88e3115e0fd2109c3fd1afe11941094d4d91721fd446288a9084e000c1fc42139cfe02c41fe8d7f0ba617b42d0859f0b363534a498d43042613b48cd88ab11aa124c35e8f011e123b5c29384f1099e15dc6984d438b3e166c27383f529ba152a109c5d30bda16842cd821307ea22ac46a8d429a9b17b42d0859d0b3622e43fa88d7118a22a424983f90d7a000c21397c28427174c2d0859b0426350e24986bd1e02378c78494571dad084e2e985ed0b42167446988d5116a22ac1fc8003084e084c70f844f1dbe515c76543fd816218bc30783fd092b11946c543fd8bda010c1fc88a9116a02fc137c44d1cb502fe2d0859d2f7902c673f85d3017e39cc301826f115222cc45a8859016235dc6a8842500860ff46b58d710ac6113c6e98d4926963532058c8ab11aa22a445a85a10b3639e421284950926044c0588d7f089e3822058c0b100ee38d2109c44f1ba902c64598859016224f433791b8816322a408688b5084a17b401b97931166) (ReplayFast.packedGroup 6 0x1e669d09559064115b63e9856d2d051e463cc87910fa55d3e24f9743889a218ab7ac49f2f455b861978d2aad6f5e3c24b56898e461d62b41c6fb09a959fe1b586270e865232b31c1cf2d6d59162458bfca49708f492556179ffa138c89c560d893e567a96fc23d25bd57ce3f187550eb61c742ac55eb8c4e1cdca4655e78cc60e4c177554984a65c32aa0c6550cae1f4aa98c6910d0617aaa6ed2210bd6196c8bf40cfa6aa092c1198133019e458a631c6550cb64aea629c7230c1d2b365668c5318c5536e06a83089a77152469d54cf89d24c62a53c18d2805525e37b84d4898b1cdc26250558f921ef43ad503dae86415481e85ef20751c5638a871b0bd5521612981329f6b10c44314fb18862199a6a1cd431f6213847da545d8c4e1cdc20e542380120b32a01c7370a75084e3f38212a6df196c9b753cd86064f1a98ac5e126294e9e02083f8a733414c1a38fc4a7271eec3e486e0a6df547417480b3064145ce924917310f94d86a018e3496bf12345af535781fa0c82498c0ff0d56128c43143058cb60c14aa246c592621b129a9cbc3158e01fc58c53498e865832912d2252ad94cbe2b1972490d321a43f8532385b61dec1cd531585ae470a986c61526ad4c0e0d394c6a597016496552e980b60fa43fa87f309725172965c2a3292d1b2627d86c8a51f0c2cab5447588ea5e8a92cc6432f09484614b9145a2fa01a48bf50f9a99e215a364c6f70ac61352238c0f104760f1c2d096fd29b6228cb3f847083b303c42d0889f114620d441082150352076408a4471914224b445188cf10421f7c12286c90d3a03c42f784710232193c06180bd0cee45bcbd6505785ce040cbd54fe7802601149744fe386e24d4a7d9c03d0bf252148d14f0d8a2610d2784c5a726913c0699681b7112e2254244884102663bfe05d95349dfb1bf419f4ee98fda1a34773c4a50dbd3b8e07e95410fda12ac23286de9dbf123c952472f81fa5b32395c88f0eca06dc9969439285a471ca9a872b0e5e21aa1c6c6e902824962103c38d067d047602397b6822f045c103811c9daf0f2c0c288449dab1f6c0dc82c49d9703c4bb145618b664d842b04ec1a58206dc9e64ebd8d5612743704eb9add245f43704eb5840e4b2c4974ead85ce02ccb444e8f853a0a7c79e4e6dae9e4172723c71f0eb1390639c875a9c731a7c3ee978109224a3a715c7dd2f0212449a74e1d84724c3269cc5fb1a71386687c8fe29bc35c946e14ddb835e373e120936e9b93051cbd742c7828e0b1cbd74db98bea09b26d4c7c92e620daa6d2c6410c8e17aa6cfd5f3046536661fc8d7fa70203126bdc5f90be617f48a24d4d8be63f9a6a1c4db09ce3eca69cc03b05f24c523d6c46b0f5934c69d580f3218534ae39c83689a2b44ac36d4b678aae1d62543c5fb0b8a35a2542c30328dd26563f386de92a709041228aa681631c7c05848f986de09dc82e48f38462168c10f85a902662b7a477c25d20ad23a62d385a903a11ed622b86de8f6711ac28e8d008f5b57ac6fe4797847a4e9a36cc21923b9166639b85368a9723e447444c98e421c5c2f54213a2561b82001c5a10426000c69542138aee084a23ec3432341074630f8414839b07440e64425a7321e12109d7b50007084c212847d0006166c2c287970afa343c692859b084a2ea45a880030e0e1ecc10782090f5a109a23ec54b084b1fa4109422b88965b62109c4250456084c2cd857d1a1d10962a5822b8b1223bc109c2130b3e08ac2cd842516cd11e64a9843b914a456a212c22b0426000c2cf859b084a2ee42ce85851a7110962cf859b0e0e1ecc10782090f5a1c7c2138d3c842715dc10942cf8c3e5232109c21304571224115821b059e152c2aa8678859f1094244842f08fe08ac2c1822f0b32000c37a87b3041e08243d6859b0e6e1f4c3bc841107da15dc38385850f6a0b3a212c22b0452000c2cd87c90d661abc23e853d0a7e0fc437b855514b60b3a115c4250912354421287c5045610ec264852708f23ad42c186d88f6b2a4c4ca842713551b662cd87ad0412083c3d980030e0e34945a88427175114c6b7a8cf889931224b70443b8aee1092213d393258d109611585550a950ff60f5817c859f1c8c2f5422b800616742cd848907fa08ac3e482cf0dee14ec10c86791a390b3e3e496310d5e136400195fd08f20b3c306916b002e58fa167c6ab00061674264954b0c12181421382cf084a347a115c3fd09b2000c2ce85990b36122443184850456104423d843b0cd2132429886050db23474a53848909b216745a78ba71a3e059c35e8de124863502298c3ef11e513262ce8a5688f70fbc306916b002e23ca21dc44d084f13647618f0909d2136c6f192431e0110261f786091c710ff624483fd1aa108ae37a86f70de608ac29d43fd881210bc1fe44258d7a3b02204c003091210ec37b87c92c621abc35984270bd50ff6001860d0c0a11ec1678eb308123b02167c3fd084a3b9c70486bd059d0ff645a88a9118623541fe8dfd1c3911ee00186091cf110ee3e48d4d0a7611e46b844278b3615dc52d40039a2a15dc00141cd839a00b2058c7e30ead000e2d0859b1a0a3454213800301621ed42cc82090f5a166c244847b07e2350c2648a5b2a962a14298841111ba17ac21d848310c631ec11780ff0fa62b8c3f38d230fd6336cb6f976f0cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x17542ee8019012201e421d8fff137a0dd41b98a390962192c93844b18fce477410c9813141510ee03c97b906ea26f203cc0210032024403c97b906e2282c0d5c283056501e6b1880210032024425981e107da0fc44f6843b1b8601e4512897913ea29540dd823f01de167c0c38805108a20c440d88fd035612c452e980d023512c6b1884b30aae294c0b389a50af6458452c43e18dd25f9a164c619028223ba0dfcf131e31068e47d930b12b50526444885080f327d403c82750336068c1f683f10876370c0f089ed2c62008400c8091096628944bc8a5501de167c0a48a650376085443c8ea1225906ee0e181b714b226942c0857b0ab1052607796310d3e0c5443c8909042a5e040e181b714ba29642bd89a480f3066c0d1819d08760fb41f88dc30696009c0f085e305de27b414d96310042006404884b330265f9410c832512f201d403c8a2513ea258c52a80ef0b3e0aec31786490e9e06ec532869f1c7229742ab8a53096a06fc16082c923be05242588a38837f0fac1f683f1212a424c2709096837703bc4b1829b2c620f8431786490e9e299434f8e3914ba155c25a96c70c32218442f88bd1116102c1bb848f2ffa24dc10a81bb037e200225aca5300560fac00c83f1062a3f1c43c817d042a15ec0e18a5889634edc396852511da229495f41498b3e0f841f583ed10c2217c42d88011222213c0dd826b108e052481c9045097212d46a4443b92f227d40f089871472282c01085dd053200ac2f3833f004e178c1778019144a0ecc1d889a501ce276416080c31efe0d347bb41e1b0220dc40f08a0a86fb0fb41f797da83c312c439c96e1302210ec291965707da0fc46e197b102fe0fc41f78d3f150609041e3837d0372201441d81e1258e25f20f0c241078e05fc0dc8805107608a40f080bb2bb10df61be97ce8a470df4be783a92dc205fc1f883ef1a7e0fb46e18a830482148c1d49801048258c48e985b0896360441ba896d13ee0fc41f68dc30876604452a832f2fca09d4b70817f075209041e383f107de34fcb1884b130021ea4b33890123d63a844fc967d074e266a3d4c3a92dc205fc1f883ef1a7e0fb46e18a831516148e54a827b074e26b2258c9f50e72595c19797e504ea5b840bf83a907e20fbc69f8ea110ea47ac475889b2ede58c43d487db0a462a442588a80940309d418a49f7804e0fb41f796e1065e088411497e5149e6054243427b878e06e413d443b887660444c3c371141525c61259266887760441b8824106ea10ec4b6c32f2fca0a0c4de443b92e225b41d4843a92db03a401385e307da0fbc07780f113ee5b841978a6e887725c44c3897101d2009c2f183ed07de283c500896d2dc20cbc21d8a6f8442121c3e283a525c928064b897dd13ea10ee3ed8739041a0fc41f78d3f01ee29e453a8a712cae29bc258927f087623f24c3c0271402261c07b96e1065e29fc11097e5301660563e283a522820e6a507d631248925c64f580ef01ee25c4bee8a0eb0271ce41b552e381de4b8cbc55811873a28e2bdacdc3141544b6bda8a4ea24f449c2db912c94530fb41f88a291b862812b05c27d0dbd152eb05854b22c1603e12096fcac1712c4b05580d92f212342488a4f2f6a2992c05c3ed07de5fe24f6c3c9079a27b2c04d07b20320bd48574e2b848e38aac03d07b20320bcc7c35805848e49ca8c8d80323212a0e2cf859d15055f761f683ef2fb929c61f683f1141e370c53847838f06240a76fc69d1dbd600e1f683ef0912122cb548a4eb0031f843ed8a94afff4064a6890a0aff303fc24357f789ce42e2b18d7f914ba5fdcb1857fd8fbe1b2abfdc57315155fe6b18858913261514529563194aa1504b18559589161a74aca5499a9325dbabfbc54713255fd611d81b903bd5fce3b187db0f095fc61549318a7974f2ca0a57ef81860b12bf6d7eb20495ce6b9c9024afd742141798f92afd3089c3e955e38c02578abf3d5e309c25122bf2c73906cd53e6346864aa56b0fac1f78466a4b711acabd90ef91823aaa864c4e321c5029692d870e80bb029402e509f8fb259f2833d067290e4092833c3eb217536de3ec92b4896740947a283eb07da419c14d90bb006e432402d83f121c6180485582b3298a3f6ca7c834b1b86295425990ef09c24c62259c3eb217618041f890e3263209c41a284b3096a213c6db909ea9f300842ee8a0b05325ee41b894f8a0cf26f485582a320ce3ffcbdc837513255f8e2fc894eafc318048a657df8f861ee43ab56c78c325b1a793c6691e4d34d62a08d34af6b12741f683ef2f695f7624f96a8afb71284b544ee38d5a3b8abecc5591d6214fabdcd7b92faf4fe451c57cd847e4d7abdcd7b92f9a28e2beac81f120e16cabe6c3b313495ee651c97cd2f715f4e05d92a6af730ec4bdc89d8afa300ac010802700322752bdcc3df12f25ee452e8a4f047229b4061848d2ae6240c41e92a72a765f3e1f783f1144a34fc52c57cd876a28e2be5c07f1e294a0e941953aaf93454c4ea57c78aa658c2be2c0c3277d5f0e3519572af83202404256318e6e58c2bdec7370aaa58c2bdcc6b707da0fbc0848486af6f0b049ac57b58d5611fabd8c58d13494d669ac930b268d45de0849176af5f1ce41b4821923bd5eae2e785db0c7e3452bc9c6ff099d5e3e9e595dea9474e0c9d094a2aec7005400981f103a9) (ReplayFast.packedGroup 6 0x18046a64a8b8fde1d72541c5f52f7d254e124895295030914b7e4a7f8aaa350253cc7e119f90fbe05783ee94eb000c6eb4a718006398a537c0031d6d29b60018ef494cb000c74c4a5d8006383252cc0031ded29560018edc94a7000c7764a4f80063b3251cc0031de128b600c830b11de41da263c5e9098d1ff62ed96848b5f08dc2d7426184c21ff2514c03b28e9289611b92c6920b176c4824a1f8bb658da50dc69d2bdd285e3999640942b09944754a118876401c80c82a31e51283e1328a0bad9e4082475c8eb210528161d989d09403404c82d829f01263cda4fdc1c3272927e607f886293ef098cbae49f5a78647b418a49f1944206dc4d049ed8582288a4f5ca4112ea123451d49d98ebe1d8c3b29680939b226c8f588a3079a03bc122895b06ae085230bc7db2ede55d44b34385870a185c1c346c591de290c51f869f0d8926f6b818a4104862642362c7d70d8926b611d9326934b099c13197e49337007c13180171b091b1636293b29327267c0618972930f175c2ef864a8c2f0b2c30b478b81761e2a4bec21b23b90e06133826302fe0d4c1b289ca86ab0e041a98355248125e6394836c92db4bfc957848b12f5258e0618ed49267091476f48ef93e223b613182652c3a475400f8263002e024447685d704c6177c159864a8e6317a42eb85e50bbe59ca2a5c7310a9523b693882b7137523ae7c782f3204122260e983c490eb067ca30478b8cd25a521f5c0bb2d29074e0e983ea8f131e2c3d3878890c308dca0a88952c9224240d0920090bf18048a148378c420ac491f48018a4e4e0a3d4c6631c751e7e124848b0d3a07823a3c55301111cb63a3874d0fa51b6681284df2045191630a85f5054218e2316c6010be6409a2f3c7c90f7a1d4a2eec7350c5917560248092896700643bb877b2f4d0fc630c88ee87db08f411d823915b90fae13382650efa0e6a1f0c23b047225d21bec19d03423d120f0c7df29ad009e29f85588043090441b954c803307844de8019004202542ea85dd06fa1aec3258027280107860f0829b07da0fac01390a107e242a414d874f216244641f0901889571f9c931437d86fa12ac14d83ec895712ac1be43ed804e0fac1f690ad2142428ca61901886fb299425989bd00420df42ee82970bce009c1f68a0b12f248a49298a4f13ea03dc3528277062a21d48f58887113650444998a552f7a29722f3ca3927ca25e2259c0190042043404984b3004e3cf2259c37d096629943f393e9147200842ee829724a626f450588f913e9178e45083d8896725e44de807f13250fbe180979e86fb0fbc1f6837d03c20fc46e1802100320254259802707d60fc485490a11e7a42c401b857f8dd25d221f7c37d03c21ce41f683f11b8629941f784b39cca155c4c98a53004e58c42c5858d14da255c4d2437d94721facbdc837d1ffe12c636c981286fb0df4255c64914c90df615e8a39004200649fc809083c3009cb1890aa83770ac432540798e7212e2015c4870959009e4c98079004e26f41ba97d6804f01e401580270376299425586492cd506ee03c93f9147209041b8802b06fa5ef4b188027096607845128a0b14aa293c0dd81870d3a06ac4fa80f7294a21e418a8275056500ae03c802b27f228e412084b114b91496954915a805701e49fc802b004e28e41ba89bd2c6212cc1f683f11b861564392873914ca0fbe3f386490ea900ae0158987147100ae9fc8078804f01e49fc8a3906e20784b1880210032025401382f120ce00ac15a85250afe0fbcafc8a1b0fce4ac4181926287df00842ee82990e720fbc3aa87e714c915fe292802b0032008404a807927f228e41b8857f2bf23b8c50d457f80f20df43f485a300560064010809503c20ad413a80070bce178c2ee82990e7212e432296530afe1f4a322c079004e00640108645012914960158019004202540f08079004e0ad413a80070bce178c2ee86bb0a4a168c3f4837d0e5e0a64b2987390fa612e42bfc5770efd149652e807927f215fc51c43ef87da0fc4383871f0e4a156428d8dc31452285c50f964d142100ae01380190042025403c93f914720dc40f086490562299401587df2c620bc4833824107da0fc45128a0b14ba600c6e197e50b6a06ec1928901111e0efc1c2876514d900ae03c93f914720dc400c8021012a0ac40138a0b302608a4b6640278032008404a807927f228e41ba837103c2009c2f182ed0a4a1cb401582b12fa22994acc89f527f228e41f783f10afe28b450b820330261d7c3b582212ff515fe12084b1ac62600cb75402b804e00640108095005612c43cf857f13aa1ea4532457faf8e009c2f182ed27f228e42bf95f30f924aea3d4c0270bc60bb49fc8a3914164e1c8c88a2d13f65db454a479f87da0fc4bda85588aff5f1c2bf95f30e7228144e689eb142e4f3c50a472d80f212a400c8021012a192403c81e10fce14949fc96e70f9241543aa872d01ba1c9479c472d87da0fc4b2d853f1cc9149600c8021012a01e49fc81e10fd2149432484ab2dce1b743e487550f3e16341e245258b16129c2ea85e30d2a094cbde87e90b46009c1768019004202542f3802b07d65c342ab92b50176047c2c6857702fa07543bf816f046606549c396ab2f51148e34f8a0089731f8cb7244b581860b047be44b1ac620fac1f6970088773a3c73640798042)) (q (ReplayFast.packedGroup 6 0x25921abc8ef07021a7c1d683eb12f626044b9861112d61e2c4c287d710ee06dc47780f70b42099c13183e112ea456c451889b294a47aca1c817f062a1ca41ab836d12dd1e2e1df896a8c2306dc4779295058226149a3887311220e1c3b5857912fd0fae1c083ad07d608e447780ef0c22046440d91eb240e23bc4f687308c2300a400f8025002e030c4ea43eb876228d41c088ef01de1a7cbb8878b286d0eb61f58611075a29a2308c029003e009400b89d507020fac30888ef01de030ca1b83a9073a291a308c1d711de00941328017130a0eb41d180e712d625d479392f287d7074c1c08611074a0faa308c8ef07021a7c077939d074a1cc21f5c7d711de25fc4b587630cde49f48c3438187020fac308881d074a28aa40ed2af07620e9451046118c220fac4c18381145e20744d1824711de25844f180c32666207c48388a12ae64f0c5238a210ee65a024b0c96123b5207640e88ee945f18441f58983070223bc517881d93ca28ac4d580c303a608e49998a89103a06e4518c83d2f1528be0128983002e039c30883eb04ca091c5178999133e074c1d189a913623c9c9f64a2f848e23bc51789e301864ccc40f89072ae629ec1da8a3094f7074c1d18a8e93c7273c0e989e2945f25841ce89ce92c3091c47780c325064cca308c3eb070226044b9839d145d0fae1c0861107d6260443b8a2e87d718441d88a7b0c220bc44c18a611e6a258434683ea92c309644d08961266a291a79ac3bf0c210fae47787e107d64bf253dc38114b521de1eb8eb68c2300944c1801701ce0e044778f350c222a3453d89e513560b0443b940e94f723bc12c8a7b058226644af933494f723bc9a38a7b10f13cd64c1838111de259c4bd898112d608f40db82c1268e21e4439890911224c7c3d385b28c23260c1c088ef0c2229dc4f289ab058208e4061934726164cca308c8ef01de00944c1801701ce184479a89a71476276c3f092409e6b3cd48edd2af13a13cd647782c126b24d1c06191eb25722682308c8ef076a2a344d8861113d12a364778265134e12d44ed49838766260a53dc9092a6d260e1c08982945f4abc4ba4a19939a28222c3c8ef1476291c1d783c314422744160934710e6161c44893d5147d260e52d92af146925a639283488c23030cbdb43818b1a0e0453d8611152e260c4d7823911de25a454681d3145e1d940db8a1914860ec44f380c3263e58449994a19930626bc11c88ef0d4a16841e6826704c61f6c30b88a311365294426817f0e5227341b68a1892d3260c4d7823911de03bc0dc876312d2290c3ed8ed5264e490405d86692d2a279a4b4c8ef07620e744f38a2f01864c7c8ed88948c230e044c1858d135e08e453d88ef077e279c0619333103647ac9a382c1075228ba1c0c58b04c60e04308977323c625a2308c58d12860e0479a861112d53cd64b383e112ea26140128265002e0bc407383c503a625fc25287631e6a4c9a6d9c3c503a623bc07783cd0bae17944f1899913d2276c4e8859d0ec606e411c95750d4a1f6c13d889b02fe213439489cd210e272a1c0c58d1b66250c01280170c22039c25283c503a623bc077826704c609945389065210642748108f8f05e6278c4cc89e913a20e0411c827a8c230a6c13282f1094a1a3484190210c22437a6d9c94304c65dcc94f8db323c712948f14db391de03bc4e289b91b6602ecb64529faee6009400b80e7094a098c132908320423e3c8f182f3136949d615b89b4a4cf4a544b9525ba52a28aa62ec6030d292c76bad8b1d163e151462e525980de555a920c0c325f548d605b866505d548a6083802ca44303cc24197a28bab019c2ea51f78922091c93a40018002002c0b651ed80860aa4a5495e29093212420548e591ca24a21ccc8dd073207528f3d6010db5380e37b84ff246d18f631082630c0a1d2c8c686f50cc617aa0ddc621037518ee31e85bf0c75188e0198e028427188cbbd40198032084a8e9c01929b9033e00c80ce8e2b006438a51cf803254c28e1c0192f55465e00c93a2a323006492c516580324c5208ec0190239369600c8da48993006426448dd80322372216c0190859345600c8d14839b00640e6516380325dd28b0c01926a9456600c91e6a25b006491a512b80325e1284bc019260d425600c97a68cff006433f470b80321c2a849c0192be1421e00c94e6a0ef0064a7250678032573a0e2c0190389411600c96a0a0730064b5850058032552a800c0192ab93ffe00c938e9f8f0064a0b4f7f8032509a7bbc01927fd3dae00c91ce9e7300649104f1980324f82789c01926e5034600c80d09def00648cb4ef5803244aa778c0192385256600c89589ddb00648fb4ee38032458a76fc01922c93b7600c9158805b006401645eb803217aa3c4d3210f113b3684382a120b53ade1d889749d1f154c3ab4e65876a27a24cbc98b077e265a4c5c5e90bae17942ef898a94270f8cabd803d253d281e526900114b5267647782c114063a3c1d381d3073a26745098e65140d3a667b582f720093a3e50183a91439399611d8ed505ee4c92731c7c50dc1383611297e89baf099c1b2c26306c91ff62e987fc9b6f08f46db45af8a9216ba6c2c7db2edd358634f97fc9a9b17e492d4d4981fe5d3a6a0c03d07ed287e3998a1e99fb010cbf044c58aa6131254acd611bdd081e0ab82069523) (q (ReplayFast.packedGroup 6 0x5a54334868d135e1a7cb6f862f13ed0e8603f898886ab0e8c1d883bd075a0d5c47780ef06aa0e8405d92a7107e207c08a807f13210e861aa96950cd20ec41d089d906ae0e8c131868d148649e452085770d8a18bcbae435586ae0a6c2eb85df06aa5a54a7c89f687731a7cb6f4355836e0e8c16580a701760c1c1dc8355152e462c3ea82c4877302ec0db87db05890e8e165898507463adc1d283bd0fb6185c4b989671146227411d8841122650b433497d32d290e8e1c282cb130a23bc0128265002e25ac160897303a60e9c1ce897f12ce039c4ba87631e4e26b21c2c3570536007c1318265002e2802165c3bf05960d5c14d88ef003e098c132801707520f044cc8385133d0b2e1ab802504c6005c0eb83bf076a0ea407383e1059606dc4f88973139e264c1dc93c11ef2207c14e85e285970d5c14d88ef003e098c1328017077e0ea4165896b12e60e161608a0085971e041df83b507520e8c410802503ae005c0738357053623bc00f826304ca03bc1dc84b507760b2c4c5807f061f023c79442cb877e1e041c2889b23d623bc077826300060c3c4ad82cb0d3e4b5c4f3868b20d5000e47780ef10420f34133826304ee0a7c4c589cb02364d2400193ad13c10eee7b692eb1ef10ee647780ef004a075c00b80e706ae098c4e789932782455c14f8f78874700940eb801701ce0d5c477826311460ee407783852782030c1d18f7914420a741ec4385870a4a644cb43b991462254477896b12ea25cc951931e875b091411c89a0874723bc1608879112a0c4c3d8931e86ab06dc12288ef01de0f3413382630d3e1f7c96088a3113647ac447895b240e0e8c547859d239a1dac10a8355109a05fc4bc8a1c874715dc97f8a9287430ec41df8a46870b39944e84381877a28121abc99b13750d4e06193bc84b31cdc3ab42038fba1b2a08cc7e910c611fc10d86790aaa106a053c0a702322982053c25906a60ea41df83c1149a1cc45118a3512ee029c246824511de080c16087a7268e21cc448931f27aa06dc4d4857913550d4e12c8977014e0d4c1d383bd06ae29f4246858d15250d5e526858d014e25dc24689eb13ca28ac12287db04050d4e4d18a6912ee0964526835306ae074c1d283811146185c12c8a34870308e4420838113a228fc06192b2870336cc0618ed514ad0d5e4bb80a711de1a9424682390006099c13183c5146a288c52d87db0c2e06dc77488a3113652943e4943902fe0db450c435391de25dc07780a700060f341a983a506ae269c5138a7d147608e46c281b711460854420817f07021a3477496951dfe29da1c0cd8511361f6c477826704c61f2434b836d28722734506435794d225dc4778a350c2e226c8f589bb134a5e24504435392ee029c014801f004a005c07389d506ae0f140e989a3004a179421e88ef01de000c133801f04c6177c132823901863df47c28f791f1a11ac7c5841d2692267413b83531372271413d89be86af0f140e989db134e29f451d896314e509664bb8119014e009400b83b307620e740738259151a289a12cc48d14b6250c530420391de0b049e2915a8233029c4bb848f1499029e47783810d3e080c1c2835701de04640539771286e4f0c4fa88a31136228441091eb125a23ec9038d610ca20bdc2f78615054e19dca8789228233091c07787dd0b361a7c46888cd268a21ec411892f240e0c5408d811928761b2c02c80310ca217bc1538677124224a48bd885b101e205c3f88e83010a51a40db8ed6814f0e041c283570746080c12388ef0d3e4ab423983a1075a4a4447783b90842108c1f380ef04b247fc8fb91672a7a2404018805b0bde184c47b8677235a24843b380a725d2157a1dcc423048e03bc3ee869f240e4d6443c91eb1212208449792c3023650ec36580310bde35ba1d6c20306ae091c1c087dd077223ba1d0c35707020e141d192ad0406091c47787dd0d3e0e8443c8937240e50ec36585ef075a0ee69a785b2875b379c8b7948a874723bc53e8a3b07720eec1d189db134e387451343a1848e1f7448485b286af0e144c28357076a25d21c2c38104060e144b688ef12ea0fac4b39573120e24b48c38eb712d50e161018247070223bc1ab83850d3e4a421c2c3850cde19a44779167017603bc8fb80730d3e533431782470fba55cc8eb82632d2a49d21c2c66f11de1a7c3ee83a1075a4b2447780ef0d3e091c1d68879062a481c335866d0cde1f742cd82630c5e0f0c46888230236046403982a700b20e1415b895c878723bc077869f075a21e418a92070cd619b433787dd0b364ab423983e700be0f0c1c29166878723bc1d7c0ef23ed0e1644a88ef079a096401882a710d251a43b28813121e029c1c243ad848e242499843a1934e28ec1db89da86af0e044b6820387420eb4477820301de0e041ab869f075e26844d89771286e19a433780bb2d2a26621d7c3bd07420eb4477820301de0e0435d85d70bca099434a873122a602eca1b8a3487430eb41ab838107be23bc54989ab076e0e8492d89e4875b0d5c1d683bb13450eb6101835713461e0447780ef07021a7c014801f004a099400b83c30b0e5dc4a1b866901765f22101c357070223bc4b38981075a26141dd83af0786161c4b9896b04061dac2bd897e875b0eb41f5c8ef076e0e84933896a875b23bc34f8975077a25ac33792a50482) (ReplayFast.packedGroup 6 0x1d4e9c0919a87871d4c1e187bf9cf639ba3a9c22d0f7e168c2d387cb0eae156426c850909e21d4c6ec8ddd1bd2116c3748d7d105300f49114753845a0104116822787e6089a1e1c22d07e60f0c3a9851d105239a4630857f110201041134881845a0fcc7348c610afe52ec22d8d7d1bd2491c487482987861d4c28e8eef045a3184a5d94eb1df63a2c6ec881b8dd65a921e1c3c310363b3c22d8d9a903753dc10f43c39036087ca7b83c28843108411643c39cea44a411685f3007a02ec1e183fb11561fe49b38e94903708b410f85a92b3e3b3c414845b1b36116476c881b242d20a611683f30afe136c4af481b843e16a4acf88b310b2468c70347a780ca0ac496e43c3845a0fcc2bf84db247a31841e147538a82169c3a98d0b045a0fcc2bf84db247a3184a8f8ddc8ea71efc3d3422d9caa117c72a84530f9e1efc36f8e55045a118422988f2845b39544148453045a3bec77c8ef30bee1d4c40d8eee90533954116821f0f7e1f2c28294410ea91d4e1168e5508a63bec374821f29ee3b3c28e84dd0ea639d4a2085131bb2050449784be8ea7150411687bf0f9618bc3a9481b843e13e4a209716901b142407a480ba8e654122bcd1a30a9f00eca3943858bb6174c325422d870a08b46ca85a30b4a1c9438f82010b2d08b63928c61070a3aec10f822d0f9616a473d8ebf0a9e374425b959f1d5e0d1440d8369110220dc45e86171c59153e1c28e7b1d7e318475d821f0b4e16a491e854f2b3e3abc28e8e9303422d822a7c7bf0f961d6a1c2c83f043f35744058579043e153c1548e35101a14242828dd11d9206741c2480d81ea202e3e587bf0af21d5a1c2c21f0a9e0e14a0f45798af2153c405846108be114c223851101ea3c2c7728dab1a723bca405c21f0a9e0aa471a85791cf63afa2bccc61043e153c15480352a3e202c26c8511263215e2405d51f0a82153c10f971718c20aa401a85a30b4e1f2c2d280b10b2e38d42bc846111d2117c1de8b1d10164b2c9818d8305f23b62405c21f0a9e0aa401a880d1016463c428971f1bca377c78145799d7615e46e8880d231e377a2bcd2cb260652ca2a7c21f0b461f2c2d28d530af2386c0d3854f1b7621dc414851501621c8c2cb81771696136c8b58e00905315e447d454f9aa600cc2bc8e1b043e069c4908e1509be377c414880b11e24b2c2a745799aa6087c4b0819d0af2141407a45799c02257473a874f1c4a15e4b5249619aa636ec43b8ec51cea1d3ca3b8e251c0215e4270973c92bf3184769495d9c0217cc83a8e1518c253ac71288f91bed250e2358496925f1ba426c88df28d9243e2d385a51b8921de70a94bb1b7515fe91e857f1d9237a426d94bb1e0d15fe91e84e709ba3744a5d8eba8a0f4d342a1854916990e8e66b85471679089e2d385a51d0221dc37586e90745087e10f822d0afe08c42d382270a0e3a7c47d952518c25c5c5a68e9d11d2549a283c5a30b4e1564283890e92431efc3e58c610ead15fe6fd8d63046208b410f82271b9624842bf8e9e925300d46c9457f9b9652ec74e80352e2e1d3ca3b8ea90afe3a4a490c7bf0f961504a8f8756921f3aa447d84f10a123a746e585050dd25a9474948fb8f7e1f2c3ab48f98bfa3f2a468c67d0dbd224616b85ea90ef39549118e8090e753ac71e42c385861fca434c2f929a120fe28894448bc718242f14823806a016414f80848a9f153ca74481d80460bb2210c5f50841206e749822d0f960da474288372a363722409c065245d1ffe17a8de68fe306840208df48f4f1f2cb2347a1a3e23b4a3c5d56100591d9e310864a87d734941f58b548e63176497346c580821ffa30bc51d238118466f58e211c0e38046c08e151c36485c28e8e0e8bc7196c3d083030d29161e01d944a8af723a472c45798dd21bac211c4231c29157e2d385a51d1247c477044b58b4e169474891f11e05108ea758df688430a8498b43a3874639321f5c5471a350f867448e8b08d63a1a1e1c4b71b4d0eee078869d0cde48b21d6c5fd22d10e8e8f88e6887430924952438580b2016c89443818f921ef435986af06ff0d543ab43578cfa1a1c2f543558e461c642f5430fadce1924b118ef485970ad404b40a7833a0e32047c14109c612fa001c35711de098c001808f07620e9451089a506fd023e1c2835506ae0e8c165829b014e007c2eb85e504ca005c04780bb05e6454c34a849d142a044c187408f811e0d540018357004a098c1328017131e0e9c0738f6d1ef20a74c03437f91f2280a047c35707460a6c00f8263002e01fc0474355800623bc1d180ef0596029c234826704ca257c4f489cf13c60e9c1ce859d13320eb44e88ed503721f6c30b827b017a0304a4c88a3113a2264489921324fe5fcc69484e50dd241e413093ee80070d5c47783a3004a099400b83550006075c07384b506fe01fc4c5437f86ae005c14d801f04c6023e04796fe80070d541ab88ef04c60994001837f0582416c809829d20f50dfe1c0899880070d5c1d18355000623bc132807300fe0dfc14f920f13150dfe1318e6d200d000e1ab829b003e098c00b8003011e3cca001c3570536007c00b830f06ae23bc1d1824506aa0a6c133801f04ca005c14e83d91146023c79b8f3b05820dfc001435586ae23bc1d180ef05960ec41de83ad06aa26c44d08617114620841d081150176)))) (q (q (ReplayFast.packedGroup 6 0x25d2468c6a711a125fe9e382eb2d1617644ca864a92f7114c9f58061258a510403180650a26604c5ec8fd092f31d1ca20497788a63f5c289944092eb1f9c3ab87c911a244aa4b9c6e32ebe0c824b7cc01180a151c581496dab3e4fac031808908a6025c86d84532b3e25b468b92af27f2335a4b6d441218a147427c90d892bf25844af490f9ffa3ebc828913d121e44e24b5c661087915c62b88e0c92cf2ae42468bfc92cb5b2c56c47718ee20752259c3d109660f82164c3e50591258e051857887e305041f3864f12c61ecc8288f7307e240324b1c64f02820f9c8078f7520a60fc605180390dd217dc1f842c98dd217dc05180390c9e0b224b0d049208e412c80590410a3a050437494ad0c2d257e7e08fbf1f8a3f0c3d98fbc921f05046e34437839a10dc05c40938c0e2574024890f087e127c243810701252576355966e92b34a243d349438b225102497c7f90c7514d629a936a8947128c8c44921820603e4256490f91ae5d9247fcc071572301446b9644885b10b4b0d48258796061441248fb922a196c23348f98c065962479c06d00d208ca478c48b154d23a6374808e91ab13b498c48bd8d56127443184832c31220605a823290ef1ce43aa47978eca1e5a439c5ff007e510ca35894110b255e2415c3192d3d206e30189592e5d2046408881b034e067c7dc481b9e56068478d4811a0c63cba02ec05d24b118f602e863c84270174109472d80ba1cb2406c05d2a8115b602e856c8fef0174b41479180ba1e42067c05d019d1f4e02e8d9e8f9f017475647bf80ba3bf23d0c05d2f2d02b602e80ac8df7017437d46f580ba1bd23c5c05d2ef91c4602e914a8dfb0174bd446c580ba558a33ac05d0df9184602e93d28b5301747b5415980ba05622d3c05d1e25169602e92568b4701748d3457f80ba45222bdc05d2475157e02e919e8a43017477644b780ba463225ac05d2331108e02e91ca8843017433a440780ba46021f0c05d0fa508ce02e8232878708ec6969250865b2d142a18b40846308c41968c130a8e3042196c549183108c65838b090a862c2a116d12b0ead087e235805b1022125a100c05d24b2106207ac00d000a031a04cc7e90aaa36fa02ec5a9043e08b41f983c300ba026405d803d096e567c07a82310cd236ec70394bb101a353410091fd1c16184445494f30f4e45ec9478dec846303d4710832d101a03d42d4821f00ba026425b959f045a0f0c01e844d0402381c70d88771c160fdc28e80a308d622a43fa88b5080e089e2e3842881eb01746e080f52a3e0264116803d044d03d61168601013200f41fc88b310b2468ca8f84d901ea52ec11691d90fed026602e822d0b46169c04c84d9046235f4a5f85591b5508c619685a50b4613640fe859701ea39bc11683f30e3e15fa100c05d045a21dc26d8e1a813336341008e75013208b42109319053638cc10f8045299508062bd8099045a010ca0388a9026e4c64227832d040208c4717829d1d2d08c6a5d844f1dc2087c02287cf04c6019441b87a706963724744814f0f15080604c822d0086501c45487f5078653fc71483c3045a02640219407115222d43fa846b040204dc196821f0f9e08c43d3917f043e20dc1a5806504c60114057802d0272053c1958e4c865b01746e04099845a02642fc951881335c5c2d4821f2b3e113c022805d078608b43e78099106e1e9c1a58e071c1636ec43b83f508d622a409b88b51b9249246fb8ded029e02bc8b140998b52087cacf8deb1c0e113c1e1822d1c160fd48d894fe80bb08b419684e300ba53cc226844f0132385c7248d871b61026604c8e7b045a0cb4271804100ba0fdc454917b089e1134a7984af0b52087cb8b959f07e637b43088e211b0255ac18587a6813308b4020832d09c601741fb88b310b2113c20f8099110236d48d18e2480bb0cb40a0822d09c602642d4821f2e2e567c02083c307c6168c2d385a508463bac6a28edb08d60f841fb86c51152340c6808cff1a0a292c290859100ba427c68444239cf608b419684e300820fdc459882f08463b946ef8e96884708b4020832d09c60fdc459882f0b52087cb8b959f0f7e377c74a83e1845a0cb4271804107ee22a446f88b50fea0f0c28e846b0402023a196c0991d02318473442018b9617241004099917a026411685fd008213b41fd88a907c20cb472643e1916a1fd42d4821f2e2e567c1e185a70b4a099c19291f1096a3b4c22686030abe0f84a7f88731c62196c41b8621066617aa04cc22d0bfa010427683fb115222d42d4821f2e2e567c2d385a5105622f404c832d07c2113ca5743e1878612242d385a50abe49241f0846b0f410cb640d822c813320ac11685fd008213b41fd88af122222cc41788a9026e026437588f9027e23fc1968711046e4e5a04cc22d013246e2100c4290012102a04cc8bd105608b42fe804109da0fec04c81d70402363c362409990e653cc33488ab11aa22cc42c83c3091208b41f9842308ce395c180866f0b52087cb8b959f0786122411683f329e6119c2af8045013239640868942917b08b437496a4905708b42fe804109da0fec4598859269620ac05d86690786122411683f31bda53cc233487390e6390a415c22d0bfa010427683fb115a249445988190b520f0c2d180a110560bdc35d80c7021a2b7a440cf0f089a3baa3e5c6e90591) (q (ReplayFast.packedGroup 6 0x108e1e883e1084628fa679c175005930463e18c1093cb27943e74cbd872a15acbb14ca98fca537a474cfe5221e445487b919b250223a2187c72309520c3a4b4c19306be25a42ac4c95894e5522630c80d0d29306692a87550e720a62608c6670e8130060698ede8efb1df4ae04be38e6a0a6253eca7d0df927a600d89e896cb46849c14b618df648da584c39b07892b562198862954f1f9c8f34aa58f72398a54bc7eb0df92a4e2c2877e943719bc50d4a8f8fd621da546c8f3052128263ca8a089513527410d96190bb21c420b4c5f502d129f63e1838f06d129ee1aa875494ef0f5418e917f00d2290a539c069052d29a62ec923e9373006c4dc49458fd6477c4a286fc94b71fac1f04a57872207c41e24a4d8fc61bf2525c6ad061623bc1ea87e722560f82523c37117c5290e2bd829694832b6c552837115a928fe3bb85ea937300444dc4a3b9e121cfc2f54a2faf4a1562515c3472db50cb61968b4b19d2151c675432d865a15242a28cf0944f090c54f4a238fda5e32510d2f7073628763bd85ea938b271479281a11eb928662b194f0942b1bec506c159246d28263ce83e0940b33b45b2837119511d063a0873d0bd5280e39284008bcf178419f44c98992179a330c66107c1280618588ef07160b844fbc355069127c6332922706aa57324f6d36f063927ae32d85ea93d3008c0ca49e7880e0d224bdc11d12f527961c8823287470e8c66d49e38e021dfa29ac27d2c9d01be03785348a5f105cac5852f237e08ca4f0c7c10fa21b6a4edc7e706aa2766895875493ab030c5ca49d199ee32f464a854b19e5273e4e2911a939b3c64a8e49cbac0250ba4e2c1a7033a400a4dfc275000e19d41b0880d0bd526e600e9162936317e4b5b894e935f154c9c149ad8f861ee43aa479980ce5e8c3cc49ab9c3e125a4d3c1950465268e1ea83190c4226868958520933714bc20b499984a204ca4cbc0590c2a351a4b9c3552c01250ea0e87590c1244aa0a7c14f005919ce25486870cfa425400c46178bf24694339442583721d8c212433580c2580a002d4410e4a118430b800527f2022c1f8897302be5104024834904ce164c4a183c507160cd419b90671f8e00b46d28439017113e6045834904ce40e43858edd02a650ac1198da50f8e199a002c4612882185c4cb959f08be00144cd8973133213e24cfc8dd12d5266622f94410c2e19243e589618b1212b219dc33b05ca00b24aad17928511f2eb8a90de8f673b7c29f422f84fa148210ec21d045e04ca30bc005012e4fe422993eb003e266c0248c410c2e18748e28bd889f3118422387ca881f103c56343f192aa51044b9800508be0fc427c84610b12141422386490912567c56f965b0a72266424489610f6526660d094b092c3434c8128d3921d9255622f84612d2a5104282851107e21224002899b00924fac30b801b0c3a425c3ab87eb17b10fc623083f0921f1eec3e486de904f0074b5e451d8282377c28e952f104d1f2e26c851109f2114c28289550072243c4cc8961209e4034821904d07ce1f2a4ccc99921b1243e0af913b0342243a4ccc6e90b0d0fc6223944109f2266422983f09307154c4af496d816a40e24afc15303290fc6086845f05e200144cd897302be510426c959f2cb614442c485050a7225b414d89551306257c827904307e241324c1c03f04d6215c41688171306267a4aacfad034225524cfd1351bbe44da4ccc0490c0e266c4bc800308be25cc0af94412b22024400e83a510920d2419f85db0bc23c148cb87bd0a0a26024bdd479069125e6c098063012125567b98faf12aa3eaa3d9cf8d1f1e3e4c7c887b31f15230e1c88308881f103c62148b7ae1e433230bd4410c0e192c3f388d113010016a208505000a0a6c229959f27d6018c4bc94412156111c27c861690931444a20461792f6429a207c48d189500162238004859317fcabc40059332266c4b9944109b2567c22f84f908c2114c28282c9000a44048168f9d1a724412002c005205e41b48858617221100161f2846b000a193c2fb88b71ede3dec7d0825b00be18643748848800b40d488b911b20e217fc374851d00be1864002840e916f11ac75588cb1186216445b97bb29fe4022164d06f220e3e7c88191130592443a3e5c0a30c9e17dc3e54999888e26624cdc06505624faa4ccd4411332266a4ced3f5215d266e2888453222926664b994410a22117c2309037223e3e8c886803f0bf60be49698d689177034c76e46178a3a22ec30b4205807608144c149978c92264e2c48ade9323099c1a4498f8692099c81c8edd02a608ca4c1c03b1d8d25ce4b9829b2b3e5104229898308be144c23084471fbe3edc7b18d391fa922fe069802c917717fc3748005917e22ec42c88e30009262e17c896293131f343e087568af30be42bc49858e6e58d24c1c4d9204243147eb850d0a2e140486d90e121b217fc28e86e90e1e24ec4a088df10b2001625f800504e12606264822c83c7193c0f1497ba14642a43d990a492eb334c2478cdc92e7025c230897b27d6007ca2084530b26018c0308065003a04cc10e82510e4a25cca3b87510692604c4ba88d1212a19d419b897784fa0f124bac6070c965d7c362838f0f7d25ce303845327d6006c030806512e625ec4bb95d912fe510400f89750c9618744c6915301625daa4bac7250c0e) (ReplayFast.packedGroup 6 0x3b7476f81590a7d39d605a82ee9cdf080406f96c89cd312a47344e6d8d1a0802712c4a91c491fde0ac87f68f071f643c185b29cd35a4c1004e25a60208024f0c64929363894a4d87e513c250848e189cb0afe1c52732d7a30c3e430c20a4e63864a505272cd22b2b3e4be270dc3331de909de09581230465080670d8277040212a472c4e1b8c92386a72cc7e70dc225cca4d89b4947728ec1f04e1f8fce470a70dc20104ee2f0a6e5cc4b267e30e26c7c6ad2dd1358eba28f2898c70d241d4833e94f723cc14a46a9a176385c812427789521f9c14d82770d5229ec36f86a718c6597c6eb957f2129318e14d82770d5229ec3f386df0eba5d54b9882770e720dac849965a94f7190c9fc87390fce0f4c36a86cf14f604c4b2f80dd1bae358a53dc7e70e720f4c40686cf0daa18fc32193e72eaa42546b586752a3a56e495882952c4a5aea354c4a90d5124c62a093ab1c791aa649887e70dc21aa413b873907a61b74406965f1bae29ea498c7e70dc21aa413b873907a61b74406829b2eaa29ea13bc27704024f9461c4277895209dc3458dca84ef12a470d820116260f5c13b94252cea150470f4277853624c4929827692631f9c1318eb925621ab49448c6324d2457c6b58d8e84ef0f5c10087e704ee24c4226918a9c37080470d8b1386ea0dbc5894e1b8b1a39641008e1a9cb3164c1008e55988a59dc6254e4d82e605dc0164e49830e4c224cfc99f0df9390e61c8375163109de61c8c27185e312c13b8c429c7b2c64b158c4a9c670d1c1a189691a5538c637c8ef493eb27d41b54e2f81e659fa716c03b10152ef6023915502f92bee5e08afb06e22ef2714cc392dda312a712d12d0e6a12e24b9c6a70d5225ca710c275052615ee003857a9c3f313c58c8c391706255c6224e1d9872386ea8b8c4a9c2b313c61c8b831daa31226fdc22101723b8a6bfc03d1afe3502339c4d3250d0db61e98ee3005a08cc0ab836c861f57ac3aa421f8e72203453d4201840237ec187821f04c649c44dd421f843e080433e87e70d0e19ca707cbfb06e6325a706c7d924f537ee10087e7043e1a1c33e830f2eaa19ce4ec87190ce500663f39393003218243aa4d7396162fdc1b88bde97bb2fd41b88bdc9613101c0be41c9872a0f140e4920a934f16944d34a9395260f124fad0932db11e860208f608da70124bb041cf817245840e783c484ef09dc4fa4201843e1b54b17821f0d9e1b4c301830f05e2080458480dd0cfa1e84baa8d6ba25612ca3d0d3e90789108e8109065053a429a100c21f0da64fa410f867d16121b5410e965b2ae218fc36786d30c0619a418782f127ce4554baa912b06ae108c1f08d630dea1bfca8e875f049659442c685930402169c00287a11fb2156466a97ed2aa65c149934d5da0f6429c82e90a50ca6428a6a5cf8920360bcc83e4b098d16087e254821f0db9020601a8080935707ec4ac4997a5c2401a4cac755289e1d6a42fc5f5006a217a153c2a7132d25661a08b0890bf0ab46b9421f89520bc46fd863f0c864a2410f885f132a1f4435386ab2bae5564b4d8ff72cda40a4008801d2b46085cb1f825104961b9450f897722d658ec90a97111f6e5a94815485f9bf6113c10f84a925120bc46fd86bb021a2654aeb901d203e404c24b8a0a814f00cc053421f89524a246fd830f021a087c4ac80f31356112c4ca975310bd26ae4ac84a90c8618fc3f3893124561054b368011135645ac50f88d1212926ae4ac89312b3e12a4944830f01e6087c086885e932b12a44ca4959843e25644d58dfb0d7604348669089092e113c86b49ab89524a2432182f1061e37ec057897e92b3087c25490de843f12a49448dfb061e043410f87e7231248ac00d8053002259b431f84152b3e03cc17a86430fce0bc436f8d5d1e6e1a9cb1f905b143e0a7c8b5968f20f9087e6fd844f05ea25643f382f11bf612a435d810d0dbe4a24aeb88b71e6e282c8408035043e0aa4c0449598fce0bc46fd84a90d7604344ac86df2512575c45b905b141626ac227908090bf42fc42f8f48892f11ac24b8d6b249126aea7f846b135527d607b86a513e9194e32980a908d6352ca7f485f90be41aa705d22b082a00442a9916a9c0f013c289916a8547198c17441bf9b7606fc15482a31d323cc2700c66307c137ee254830f05e204c48a9864325124f9c4bf4df797e25bb46024df58fce470ca1086db0eaa37b63538354933701744cd82329bd726b4bd2878a9bd3362473b82f91bdd379e1e8838b096e0d226f2d711217d377671b8e7705ea37ba6e0c2f128de3702187c4a92dce1924a4d830f2c011eb632987ac9bb3409471a90ba9ba3406471a90a09b971f94b054dc5af420a626e0ce3727ae36226dfc5f30bde42fa6ddd07b215e0bdc7c34db580823eda6d9c5fb2e8d36c65aa8b3d15e23b545a74d53824a354a6d5c4352625369e32c88629b3f19d484a4d9b8e820da26cad127224a3fba6c9c0b52b5d363e17697950c425e626c6c2292519361e1a097ae9b0715dc978410187aa0c8418e842102025e7a6c0c4670aee53c26becd47056535be3018c609ac718fc25985210789357671d85d112fd354e08f84071db935362fe86012b8a416250ec39b0eee28726a3c6210e2105c60ce81709a8b0cbc1e24d2d8e6e02c268bc319056533de08e816f02b128fe3bb877b1b49))) (q (ReplayFast.packedGroup 6 0x3bcc5ec86fd27561fa4405854392de0cb41ba8b511696150c5a64ef3812e048c5ec849f00ce1e6469884169ddb406c8598dc78556569a50cd66f0e4622e207ac0f51432186c77088b91a8b18143254a19a0aa03d607a87f1a7f2025a07acd45012e596c10e821f26223bb41788309012e043410f880b17b22864c098d2b299618f41a0802f22325cd46e3948707f23db47db88b30fe2206407a4dc79f12406c7e98579034200346e34eed843e4c447708d45012e596c9f38bd91d3b604cb7087a7051e4aeca7e864a9a8b025c10f965b1a8935266958bd89a8b4c443ac8bd9068634aa597d0af214e1af48564b2d865a08c4597837506de150c5964b13962630b41b98b169a7735141a44c9199225b0c5b74c918a8a34ea5f9c3e126ae579a3d0c03d0f412f6e01d803f1ecd159e26c8fd90b6e15642cb852b0ace09da5ddc7cb1e0d26667e3899896571214583c7c914531f143829004943340a4a4390be91f717842ec88fa93b348d48a949699432119a405d3f31d39128e9fb8efa88ab2c145ed837117e50c7e58384a319220dcc5a5421f88aa0d1c22a86090e4a100410f83b11dc20c0c1a1831f0c961d14310880a863f087c181845506861824392840107620c7cbf289d8863f025c086821f060611541a186090e4a100438c83b122aa0bc418f873908fa34ac91b965b12d23bcc3ad8e9d14521fa477d896f055638da4b4c4a712d128a6748875b0d521fa41968bff11ff0dd45a5480b86ce276222ac21f07621154023809500ce23fc30580931016100247fd4cb012a018cc0982f117b23b8a405c50d0eb1115604b810d043e3b84181880b0c161b4c049804908aa1004b0094cb0b125d7447f8f8f210628a4810480b843e0e9418183490762025c8aa82f11dc2202c301864b0bb61cd431096bf1dda0daa405c097021a2cac77087592c02202c26c8fd909a651e4b92932f0aaa064c2938567105209dc6a48bbb11fe5bbc1ba94b09017590c3a98f8920fa02844054f19a7fa2ea2789c7e90aae5a723a9ce171eda40ac8098fb7007a1d4ca5e4a2bade628aa757d0a11fa2138c8544e37a036408c2718fb690533e1c856901910524292716d29b216136267c390b12142491c84c4829814638b22c3c5871eda40ac414901a8b0f521c7c4858721811b6636c8fb697672ed45d9854715e52ec601d8f62965736247278def1c6e2cac514421f88b2087a4eccbd91761087e10f8ee10c06025cb37864b043a1cd43c8976a8abf12e4bb5421fa7ce5d5404b821f0e3e01e43f184b9135a1cd42af8f131d5e182c34089d8843f025c9fc965b043a04349f397551dc25dac10f975d30263c4c757860b0da6100429a8f190b1223fa78cd0a711d62bea789c65b278e0d54b0093569d5f025cb2d975527ce087410f981327f23aba10fc065247e0a5410f96e10f7a547495d4f0f8ba61a52757d75d17623c3c57d8d4b1d5e18b47b6900726f655ea1d6c6eb07593c3e7ca90272c4e3bea5ddc8eb1e0d2ec6c038ee2956b2ec455a848d17753c2e80284849e133ce4190485d90ba417a783d021290e42da781c03d1ed93bfeacc92bb063e55fc79c4efda7763ffa405cf891fa6406c01c880a8ca73a64a4390b3216a417c85b865320f93bee85e9487204d3be6bf68e9c9de742847c390ad20f617cca88431fa87e0194a1e80fd063d3bc6a6591c49ddf38d480c4eed88b2596a775ce3520493ba614785ea9dcb127c4fc4ee3a142521c80c4ee18402025a339c4d90ce53b7ea3480cb01464202259c7e70965272e32489ca8677099419d40a789ca029a13dc23b04f53b6e47691d295130c5c5444535840214d23ffc5fb0ffd3b66a1991969da717448b24ecf8e8641da3fec5e10ff93b364768f7e9d9323b47784e6f9656393a43fc23d2401024e04980048d0b129443f43578d0a0d5a262c48f255906360c684c48d0b39bc001467b8d0a19ec10080030bd515ee13a857a9d8f08e497141d9847e0762762c3752f0d3afe11c949888e3123c2384427846e109a13dc59d04f50e36272838c9d770804ad44a8785f22a1a75cd64b1eed3ade7e890a12032575485842f39f6e3f341798f629d5f352c71a901105e63b323d6d0191f0e428485190a720f6429405087ac9d5b4684147962c9d53406c85f82f91f113a7e7db8fdf05f23d8a74ed025290e42ea74cd01d203e401c810865320253a5e1a494790a313a4e82f829d2035160628c858109ad39b62f088fa9b3742ec7ed90c90d5110f6233857d0879081e103834887e30da4b258ee28403080406f83f086cb0d946cd44a98fe622a41fd43f1895239b4b2d8e9307e2243c1b44e9389523a4a74ac3091d160bba749c7e71cda099c1f886dd0dbe190c70d4e91a142385c80c4e8b87160c226cfc7e704ce1b3c6cf4dcd80763732744d64b212d3a0eb1c85ea9cd30dc46534e25993e2d441b88cda82af055c11943f187e2037c1004bdd980a45d45f843f187e239a2583cbdd160d24ae763892b23510dfe31f87e723220dfa595c007053a37ba251c37506de2caa1f8ce6d1c4a3a0c10083f10fce128a741c2011cda0c24712883724a63a0a743c3e127ce579a707ce0f168d291e5238b0e9a5f1f6c6974e859a4a2ea466d978f1d0939d68338e749d0b2ea49968cc29d070e94a5a96b89d035a7c00d96869cf73b7c29d4e77811a) (q (ReplayFast.packedGroup 6 0x15a44b54b2f8bc23c3a57cc2a104d929a66498cf519e2152c65d456f9772151457c45178d3e1a745c444d7887a09ca013c02707a60f3c0f7cbd91c9d009e26b8027012e07bc09296250b4a079c5de850d0a2e019c049875889af07bc0138097024a58942d281e7177a1364031804500ce049c10094cb22aa477c3a38725302629a41c28bd92142406482e90a3214e42c463480431152488c3fa86e929fe42a4852856f09ad29a65ec8a69214107be0138097024e07bcb1280670126118c0318201008a532c9fc98132eba081e5ec8b2f180d07be0138097024a58942d2812704022d7caa481ef070a1d3c013804529965894031820683df009c04b81252c4a16945af812703de55242ab8541036a018c02294cb017601cc9fc98132eba2f645818b7b253a2ffa5afc027012e04948ef8027012e0494b1285a500c6080402294cb16be2ed41c2874f040f604c1034bb5804e589402294cb00c6604c5ec908e96bf009c04b81270402589409285a5036a018c033811f008a532c044981317b2429c85580dd074602ec22784811e324d7416287df1a452cce2b6849116bd28860fd84ba932f265c835436d8e720db20e5c1cb14412c4e0fc81ed04652ac63e48c10955350d480c4aa39ada054a0abc02d02a7054c0ab4a69aeba4c6480c4a478fd2390250cc7cd0f821d523c6c609101a1e3434a49d9992234ca3fbcc170a922c3a2b8c5710fed26e63f1875492c717cca2c803d290523c64b48308912342ac850866189d23f4232ec65d0cc121865db8ab109222ed2264c65d0d66132242ed52b169520a617889d88fe3401446b47538ac6134238dc57709a11b4e7568dc28c8b19142fa8f168c331bf452145a78e3614822b6caa911e22a8a2b5c48108fe4f6410d82292d6512c63f584b08acf1af481444a387a61ce4406443d80862f6a1b7c7b1264d0a3e89580b08503022471e421f86ea0dbc59940f59cae2f6c13540278fe2009a064cb03180a2dec604886117cd02565238e0e804f009c02494cb012a018cc0986d3012603d4a2796011372025c08693e70a82087cbae80c90912129c14082f1077a0c241df8f05074a0afc332875310510a06024809500c61b4c0498097021a286431991531bd2258a064d75d17b215b202fce23067d009e064915527ce025c07a8541043e3b842b582f1077a0c241df83a5057e009c3a787510a861d2488c8f0506160f5407e8281106e2fcc9d095d92cde3fdc2e996bf067e2ef426c843d09121d4c7498bbb1c2e017c803834d202d0a069f3821f0ad63b8401385431e0a0f5418580f50e9e44643a483bf06120ef417880c9012e0d2c778802f008e0d2414785670946064c1af94a300be42cc80d8e9310b9017e70b83fb200e4074454805f0c32216c14044a3b02609dcb1e8cbd08410a3e07a80270e923bc404b93e7043e15ac77085431e0a0f541d283bf06125d54b2d98130b4e58f4210920b0ad2119a013c21f0ad60c2415f83a5077e0ef40649155012e03d42a084a309120a3c25387532eba0194013922f032a154c295831f1c6e0aac7ee47539ae65bb47078b790e63225c5f24027a2aa4f9c04b943f00ca457491f963d04ee48bc2ed873503aa5afc3a687250ae2009a147c097094604ac244821f18a615ac1d2830927ce5d5407a854107a61ce47788011008e169c110828f1fce5a7c2ec8e87052a1fa4bae8df68b4f604cabf85a70e623f9a2d3c2d71dd1128e10f8c530ad60e941849755012e596c25185a722ba119cba993572969169ec09957f2f4638bc9c18411112115ae064915527ce5d5404b80f5043e3b842b5874f0a8629a409587530c66454c6f482ed1b26169cae64753812e29a409180f50ad61d2477085430e9e032408693e7043e3bc40238349065e0bb48a995d91626064c1af855909b21d4c7498bc296270f4c13b8e9d03e225da534c0f50ad61d243a780c917b2025cb2d93e71dc23a74778981304fa0044023958d049634ea2b5c0c90ad62f624b1c123025609dc4f28d9314d256c22b5c09712c6048cbaa80f5043e01e439c8ef1008e57642b581930ab21c9452bc5931a7515ae03c83d304ee295cc0996e100f20f4c6298eff1b524b9c589872d0ad64832589c1f11a752bee945922722ed258e0648097043e596c5ec84a32dc259fc717939f2f45032610f90a11f0e00f485785f9012e04348aa899d1d22406426c827312c6215c85288170192075c5de8fd11d5e13b436490b086431ce475c428f940608a414797e506420d0cb00428f86be0a3c1a44a0384660c5cc09463396262bea251d311094640f450186331acf2eec7c4803b20352eee0218f028c673bb41fc88b3115621643fc8ea50c66184c80e4b2d8bb217447364a19933a10fc4144a0389462eec35e902926c242fa07ac0f50da6024c3ac96891405202e596831e8adb42bc7c390a7215a428c6b3901881eb1fc477080f514324152147c2d7051e0d522a1c5d90ba2192a07ac21f101603d487690bb0bf23e4c01e8e6b012e04348aa902527e609cc70b896310ae136486988170192075c5de97351fb61d2c3a284e30ada438a07acee1043e03d404b880b0c5e4c447798bd927563bec39284a70a853bee5ec8739091250643ab896f07461f54b828375093e2d445a98b490d3a5382779c0f52c1a025a405c0f5043e1d6490d87252622) (ReplayFast.packedGroup 6 0x1cdc4b7873311725f7c37e863f1312039c0f6880b0fce10ec52181e9073a0074b0241ed80fa1d643f387570e6e25bc39988b92fbe1bf410086430c7e262407381ed0876290cae582930036007403494ed1db6168c2c08457251107b603e87590fce1d5c39b896f0e6622e4bef86fd0402000c1bf86430c7e2624073843b14860a4c00e806914ee3b6c1709289067e114c31440e780fa039c39281ed03f3507439b940b046107b603e82010006039c72787e70e8a0dfc4068713301106965818c050a922ffa073c1f900fa1d643f387570e6e25bc39988b92fbe1bf4100800306fe18fc4c480e7065a0d24b8c87e70dfa18fc5218011003a06940f6432d92de18fc3f381e92e3107d6703846683d3290c008832d03d207d447940e7840219ec1e0836718c6005401180e713390d9e1008dab133907e603e87e70eae1cdc4b785910fce1d5c39988b92fbe1bf410080030eb20dfc31f898903f20d241b383b3073a3a5c19f801500460074073979108a6117c0df8a8b05cd0d9e1a481ed2f225c620f6c01d03da0e9c19f41f98fce1bf431f817502f205ec0f69719034b1f9c37e86430c7e06941498ef71db626720f6c3c52e320804521829329da0b84c0340e180360754479407d80fa0dca064c74106cd01f603e80c9087618846a280c900fa1fdc21d97df117203840d2c7eb07661bf44ec40e19172032403e87f70876188413181a5152a296c1a483dd03f207b44798c91052e558419880e100590f7645c97df152e0f1469d83dd2b9a451254bc621149a1644608880a94b722e421d862104c6012c0fd832d02ea16442a18a5b015e38ec01693bb17b1296eb9481a7055215bc81449d9af224fe4a76482f834e068478e47f78fee099403e80c9152a10ec310882f138b1c4c1aa482f819201f421d87f7034a2a54bef88b9229e251475491191776139c1fd88b3115e20bc488870d0f02150c314834107163a7c176837d02d6006c0eb83dc887710ec6b149458c0e1d9a408c74b0e4a204425b86c50cbe0d52408c6072f3e004c8b547f7834a454a3c4d66122f918a68a78ea909ce2eec91186eb202e0aa479d41a581922a5428081a48c3332b45c896d31915140630287450e961c7c63042698a860a3c62e407d86e6140403e80c9152a1e2431483ef015e5c6479e8fd12032450401982690c7a379c1a490b128c645441c690a928f229344a2835f162634ea1eec61907ba5e423c4c31f13391c4e32f8663096d14061b98347068214048508e2d216240641d6c3ad213114062308501133915be5a9866f16a914060648a95068e069645c861c80fb0324a05921d068e15bc31781a50a92151c12180c9152a5f7c45c807d2aa2342c68887d919e21cdc52d8cd480fb03240d285470ade0c7c280807d0e261cdc0bd8549068236243148265015e13f473d47139a3619bc68c4629863e6022280d7df0ade06940648a95009e181c31785470486192c8b5861f0d8a14043ea87eb0b32335c68d8cf11a3115be0af81a50a92151c12180c901621cdc0ff83b5075216445d98ce9199206dc76243dd8fd634ea18fc31f0c0602c439a864a8787101cb1d41a5834a0dcea0580c8865b10d40be801d06420a5a0d2c1a516a10c7e2a18c5c834b0f0c06483dd0a86554c62e8d230cde06941ba8373065a2f6c18f41a587ba0f0caa98d230cde150c62e862f019215bc39b8bdb1a4619bc3ab87eb1e9e0694691862919b515bea968d0e863f1cdcbef88b90eae0c7c3f58cf9192619bc8d0834113890cb61b983750e2627141a397df11720cb43f586fd0add1c4e4ec866f1a6e151469e43c396a202c439c87370e6a0f744ec864b0c060f041d483b52d2e2ea4405832d0fbe5bf41e188a302be059c4208feb10223e0c666456f994e151465543c38ade2ecc1e18ccc8adf15142b783c3199d0f7606487252fbe22e42c883dd06ea0dcc38987252fbe22e41ee837506e60c7c0d3854318ba19bc7a443dd9a46150c62e83dd0f123faa1eec7250a8631743fb878900fb3d3c03e83dc8fef181c32586211e621e263378d248e2733e454b8cb08e1b1c4c2e1870c87bb447c26c90fd24461ba427e9116863f33ec54b8cb281932fd46028bed01921d6438387250e3e08c43fb87370cde1d6c3f5831f16021e241ee431f8e4a152423e831e81932c0c5fa8c0517da150c2a4896f17fe1cdc39280b10eae302462e87eb0cde27145ec81792c1e468419280c897db305458687250a8e5f7c45c898918361cdc05883e118461fac5f08bf92c1e4e148d083dd17da334460e83251136070c8e84bf59a621d6438387250e3e08c460a87370eb61fac60287f7182e2c042a48bf49a6318bc6028b03048615244b78c0717fe1cdc3ee872501621d5c60487eb19e22fc2679c17b19e534be99891f71202083447b927e99eb185491243578e6a0d5a678d147113a244c337937d254132f67a282a92049324647992dc982f451c44e891327e130468ae95cb011114de29b938297cb19bc314d2a10f6234ba29bd19522ba14dc29c86292b952f6e54a86050e961d14b37864b07c218843c68f30832334c414880f305260644bd04bbd8c0e59621abc73306ad18762a186030d2a192c30e8790977303f4b0c4bb7961e2c345858b05160219bc1248bb58d3a5b7a5c4c66f2aa50ff628483fc96bf401423f456988ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd433f410182020f3c32481ee820319243718bd9117e190c10080030c7e1bcc36886490daa069421088dd0e921484259874f0dc61aec08082f1077a165c22084f10fed040608082a31b7606423fbd0a1216242a427087f6917f116c379c6f30d1a1b8c37988bf0d9e19243f3820100060f743a4874f101a42546cf86fb17b242848588d8909c242a245fc3070c921b3c321863f0fce080400183dd0e921d3c2598521101a0f146cf81fb06911bce10087e70c9246243718a1117b216045ee46e38c921f9c22a83b123ba0ecc1da839d07ba086c3a486e30de61b4436a83e10546116c45f46f38fce477410d86e30c920ec41ce83b50766115437984650dc64cac367864908aa080435d8a110a0223acba185808de7080436f91892cf61bcc45fc6bb1422454c28046f38176284437985811415217611495971bf520be0718eb890233c8c2768f5e901738d47b643f791520fda3fbd0a11e7a42bc6cb90a48f6b51c470095448f5b259466d477f845237ea379cbc7156e2f145b993bf1791185e1da839d0c2d1b6616093b08d472f04b768bc68c532f346098abb26b2302a30bcbd317de2afc60797b71841115615986170a821a3422a46178a820acc0d2c1a5284250720d2c1a5094a06943f6820100061a8a2e2caa9214116b62fd85c504e50dfe37d84ce834b0804001807d1c3e069413a8629000e1b4430b85710e8a039c1a18d2b1b1a59820d2c07d034a1b64b7185ad00fa0ec4100800306fe1a9c3f397df0dfa2f622d6c7e70402000c1bf86a70dbe12241d88e6b0e0e1c7c25b875f0f6a02546b987d924ee16b236cc1a500fa0ec45ec90c3142225ba314c6430402000c70f87e72512243c36f917d2cc238c43ab46178fce080400197df0eae1bf48c8862905250dee24e922a834b42ac3f3837b12de1cdc3ab872503490dee3f3820100060dfc35386df08a642848578a950fce0804001837f0d4e1b7c03e85e10c9a190c70f86bb05e20dec30b87450e4a12dc28388dd2bf90dee100800306fe19343f386bb00fa0bc41bd86178eae1cdc28384d90c2d0dee54a820100060dfc35386430e4a12dc46e849d06f519ee07180508c530b5c07345a395c2343c2468cfe8a0f141c42e44098c0e511a1e0c41b03a201ac7da437b882a5da44c2431faea207420c8d3530c663cf2070c01d01c101f603e819128162f0a134cb190a8a311a03ec26900f9087e5088bc280fb01f41ef831f094e087a18fc07d0fd2150c1ef81912a9219e4001935304321b6479e426980fa08041ef821f83224d4c79e8e431785081e7a6819f1fc90646103845f040e01f43f48191148e1d643ad8609043e0f7ca0589bb2256196c5ec9806843f087c22e8206843f01f410381910eb21fa43ad87370e6a1bcc3049055148e16f4aa4970d08ca000c10d84092256218c32d841517b21eb20c8c207063e1b5403e82070c065524001819104d1081e03e821f148e0f7c5ec87e920aa1b6ca05899d301219ec10380af0c5105261bd814904e1087e03e87e9043e181c23091531bd20f04a0c88b90e6a3b9c325421f80fa0f7c10f94190e72168c5ec899c8b47116c2d1421f843e181432586210b4601f41ef8a110efe26745ec87b586865f923bfc0bb00fa0f7c2c684a709361c946d5837d161a2c0454d8ecb1609087e2d184a500f90256707821f0129168e03e83df0fd25524b86800304321a8c2a186d9215e162c2b7837d068e0d042d146d997b21ce4c0994190c420d52351c6df0c7e37b445c437da43a20bc1be467ba43a2c0a314c4a72625189e331877e8c3b19bc6894367af460d9a2d1ce2d21624264850974d1e7901be03784868b03259c602457184ca27120c8c67d06fd01f603e8bc303224e9422ac19100fa1d643928e5487bb11541ee450193662f1c4db8b7317922efc351887e88ab064403e8759283a1c9439b8b1c88775d2c79443dd80fa08049a98f448323064403e83dd17850df6855837d1fb50f7665e90aa86e715c4119419180fa2f0c508807d1caa1c9471e87370eae1f9c2a187eb131218840c88c1112623994b07819325164e7c17680b51406127c2c98256865b19742334323a0423d0c15490a6851f04c406c88be80fb01f419690ab051e1d64b4487250e3e0c8ca83837308ca3be2191c3231c8a4fca191cf4521d60abc6ec428f80fa0cb4735828f0a0222e4735861c851f18bc03e90ab065a0c8c3038cbd2e724fcc13280af009a115c2a1844b12fe192caa2912b051e120c310839d1d122edc5f08d73012a286c22a43c184ca20421b9c4632fd90d9e86184152abe189c1b541ed8d6e07b2196c07d0402000c1919025065a1f9c1bf86a706ce118c32d97ea86cf1ed49f9432da04a42ac65e8f450d7643ac72e88510ff218ec875432380fa42ec8558cbd1dd508c639b841a83f3044c55c41ed82120c8a0f4cb0b15362bac58797c51609039e310921080fb07a4392807d03f201f4100800303d21c8c38c8ef50e4a039c3f3863f0e8a0dfc0f68231065a0d9ca388ddc86cf1d1439187190e4a12dc38988dd2e5257f423e81a722ba10ec581432d80fa1f9c0f487250e8a0804001837f0e46039c38c82310c7e3bd44b78a95096e1c4c46e97292f260d1c0d382a90db22d2a118c80d152a06920f6c7450fce07b48a98de90e2507b66e0880c83d301f43ac87e70eae) (ReplayFast.packedGroup 6 0x54046804bf381fe4e8465342d98612080474582d905a64c8c35c8bf2994f02bc9b645058a0a119a340c79b0f261a0264eccdd1756347c76a8d26991716dcb9a4b4d8b6e4a1a506c52b1419189e33a862707c1062664e8b4d03122ca2640c61504fd318e328913e98a3350c7c44c3b8d620d52619c0a32f5926ee4dd8d0e98471944a114c1f9fb230762698348983737848d04c179afa0af260ac3d10789304e6a691f29823098c038802c981f588cada900498175a44b374bf98d3a30ea5faccdd2dda348a5f7cd252dda337a5f6c34314392fa662b96ed18792f7e5d496ed17292f766bd8bdd226217dc8974bdd8bde17c48994bdbb0122f0a5e9c03729a91e363e187b90f19179e1c585e72c252f266d990290bde409a513c0d12b55254e4a98a2695bb254c5e4823f15b92f3e85f8bcda63240a25e4c953144e2d125e3c7d90b69076603f81d8978b42dc5e290da8c5b18b480d85f5217928ee14193a08d031a0451d480b90163e22513c247144d0c769468a7306392bbe79f81131f112a6654c8aee978b13a47eb4bc1a1ba408415590a6977f15ec14c4bb7a8f20a2cb164115848a4af408a4bb3833e208a042c80f0016021257cc5f51aaa18e21ddc7d707750e66132839887fb17d457c414d829a0ff25d7c8ed1e11072e01481ca86af1fa41ab4b919b8237a2544c22315112e062ef8e1e96fb23b4769414f84ce053a4f5c26513d52986001820114c12706001820113811cae3ec872a839f006c0e7452f80ce14ba5bbc02919ed27c613289f096e734d46ca49a384c6268a5acc3cd1d8d033e1e980ce9673187c70546dd943237aa00cc0190db9147626f851c937f099c4df43bb891e0eea1ccc0b507312c4e34c869b10952b36488870c8e831d045894acb96b2152c59c4ac98d3a320255acacd15922b2c2478c5093cb13dc4f2496581863e1a3becab50efa124455a89650ef92d760509469243e0b325a1d021168338d485b4b35819a08a49ed4b278cb231721cbc39707c12c760d081a71e411cf62ed873d2cc128b65168f3922fd2c4e3bf90868ee71eec3b94ab7a04a2adc81541c7838e02e2534ca6919d52c3e43184810d66106a586c33501212c2e18c92dc92ff45748bb897e93db120c07989ec960b2ab45d5848f17452c065808039007e3dca580cfc100763da2546c28515192bae1428ffe95ab3ffc14c4ac5ad66121a548c0152bc1243e4878a91207e17c481d43738a5614a41b94ac382061212261c4c30a312afe0e68572957b10d4b568e7a957700b40818ad4956f1374bfb44cf8f76133c9b54ab3882e5282557cfb71c2e3f4a4ecc0e10529105e94589d8820b5de40828109082d27664ec97a30b9e574a554d2491e6d2a76a688f288ad752d42b5410b80d6042a54dcf5f09c23d6254bc7b125212a56516831a951b0c647ff4a8b8dd63e1253bc9d901e5296e01b80411e35288e28396f50111286e132828706322682501d487218107de0fb881c82af09d40038265062e0a1416a815693db120423f81072e81279629384d293b7534485949d9a5165e8c764968d063527567b694351f11271613a800693774cfc66a49b7a04243741568f42936728b48bf499b9a4e34942458d0892ff03cc14896e900d2121a4b7cab9180e1244602456d8ada2d742478b6e8207040c914496780d212124b2c48b155d07de0fb81eb0465243e54885ff0bea44c245fcae71a4e123c68448818df648e242ecb4b17fe01fc570482f964e2cd45a1854b168100865ef8b0b183e2fdc0c280208057110c015481d802236b2267c7c30f9228ea1bfc4cf2cca0dfa3becab51566123c5d747738f861f243e68a3a83db4f648ae81ec8ee30a4c2bd877304ea001c1498291151a15ec00d801d0ee11c86100800312e659c21cbc663072e20743df457391ba15ca36cc01b2a390d4e12383528c5342bc850901910d23e1a30bc3c506821df2059c0b3110117767288e351bdd140600a95a0894758644f243578e6e5792080c10106ae1156100800312e6288a1e7c41728ba57921abc10106ae0f7c30186cf0fda0804001858d0d161a3433e8d6b07890d5e08084a502021fb432484550c7e190c1ab83cf17b111565088dd0879f080400188d1121e3a0a1abc3df020106468618558820304040c897e50fce1ce43aa86f9302608a43ad82190442430c1e9820100060d5c251860900323bd42f585dd093a266a1abc7e70e721d5437c875b0402000c68a87210ab106460808201000637d4346819102020aec5ec90ad21423cf482e901519e906463f381010402000c4b98df5057611541e7839d13da06441ab875484631cd411843dd89b248dc70c41e9883e45da0c8c3dd073a0ed41d98201000625cc35d87070e461c9439692710ebe195c28089db0bba10440f486170322030c5c08b7716fe59345be44118822156230bc39d076a07a430b86292c124ea45e78b7f17d6059c36c4629979a2fa416086288fef275456c41ef83de2a72379ccdf16aa0dc4651467f8cfe2c7a313c3970c4d1b8e58f96ed162d19fe61f8371186507be5618ac4834b58cc58c4191957e2af49d48aba82030404c0983d321861f9c0c887390eae15647fd97e50c860804001832f0666425477a857f0cba1bf433181a50b260f120d2c18f10ba035441741918c7e19243f3820100061d3c0d2807d0d9e)) (q (ReplayFast.packedGroup 6 0x2340e9822522c202d44b68391039a279c0ea41d3843a099407480ab2b3e009c158816f0256048c045808d05ca0cb41de84c706da00b44bd81d30a2e0d2470c81531ca2385c6fc4517880e33cc2ac8988898f0994100959f0256048c09380270562043404d802305ba0b542638da52cca145cbf28349134e287c21a45178256048c01386470c821c04b168333084216644d3432d81560b9410e80e92b3e009c158816f0246049c9fc829b021a559c04d8023098e13e41a4832d0e0638642e2432d84ca191c6d28baf0cbe198c210832d1262179a27cc1ff078a164421a42e584ca04ac0918027056202341e883a707165734bf28407134e3b740be82e5143e3692263cd911bf215e4751421d88b202aa0e5ccad0ab105be0938459133902ae01386470c8208040b7821d0156072c1789807133a14d4a83826511f626820e5c1cb004d0e567cd94d11edd03de1008d228157009c15880e9015605bcb2d981327f218bc10083950cd2131cacc84f90a6213e426688eb0a2e30fc6498c73168a33941d283bf077a1a9407b85a1197633ecb4b8b9d036e1f5c76b89390d85145e27c84cd11d6186458f8b25077a4bccb4b85168c330dc41208bb5194913e626688eb09f1145e28b96de89f3133410081a5077a5a5cae884f92b2a334a27cc4f906e22c8c9798af089f3319c9798b8e899b0804a5896ef06e247ec10094b106e2327a263c395004e05bc10e86470c82080413289eb0e6608bc1818b2e872b009c15880e9015605bc1ca86470c82022c04684c708ce099405b8665122a25a4016856922560ce438244c7acb6604c9fc9153061206921cac21d0c821d143a5839506aa19744068466872b08749fc862f0402009447689bd2d5e12dc27c856882df131c3a2874f01ba049408f802701d20234392816f0786288455e85071cd505be26387250e321c7c06e8125023e02ec01393f902de0e540ac84d501be222445d4395804e02ec0b78647098e1c943a5874501ba1904074808b011a0e5401483550cba2afca774395804e190405584c70e9e26142668027017605bc08f86470562131c38c8baf0e3e049405593f90116023410097e5032a269c056802d0bca5abc25b80df072a2a4a266c02704ce22ea263c0dd0156567c01380e9099a034c26344cd899a049408f8027053639841e1854b89b2133e8109319216d1336013808b011a080406984c7140e33cc6a9811d1312074c2ac44c7824a047c05d816f131d074e39b87b28157009c323808b011a03fc26380bb024a02ac3a7874503a6008c0148b771cf60b3c01480ff0e323c2a0e9c4c7004e22ec05584c727f203a438f872501ba037c1e281d329dd02ae26780270c82131c26680ab01fe022c0469651089e572458744cf898e22e422789f88157049405d82671ada3b7405595e9117113362638125017603fc551802701fe022c2638125004602ec5bb808d0c8e00a426688d72bd627e4013808b01fe0494011802901762ddc26787c70e0a1862267c027004600a46a98348899b1f243858a28898f009c32380e90116023410e84cf004600a42a58787200a22e42668339098d133601490050f921564266833914511e1e013821d01fe04cc12584cf0052191c32080e911ae0b3caf5818d0a421e1c26694a708421dd42cb478793f218662188da48a9700a43a787450e96152c4fc86f50cba36922a5c0290701133e01386470c82022c04684cf005a09942f285e90a960c248a996728a97009c046808b099e00b407f8133046a4fe431784f98cd20ee651a8a61077223ba267d571004e191c21992d1099e119a1bfd4350bfe4234a338f9a865b447487d90332baa3fa20e5c29b2ffd03a625380270562023403987a909f25ad4a42821d000a567c07c95490fd21d24074832d1b0503a610087e9043a55242aa8f132d6a56641ef94850c82191c3a4857706fe16342c5874f0a82596cc0980e92ae2094c3178669101a113475d84210ebe26440af96f302fa072c6ae89d1104a1f7c30c8b290f0e20bc5798af515ee152c576482f8d3a08ecb6f478796ae2b2c5ad461986e2090430c8241078e167c0c396f7106220cc4028913191a1e1c5c9482599aa20bc6478cd9196e16740e1854b104a08dc5cd49d18402281459889d1040232d2598c20116762da45b6854b166132d61b88241264e32d23c3c7db0f0d264667a89911f8d33d6014815d0cea369227cc0d309f130562aa954889f3009c27c8edd04ce5524789874f14420d2227cc0df08ca1ea4aa4874f0b1a009c08f82530b160f7c046844f09f2305420347a984a6009c158826519ea33dc08f87a907aa4d5c0a981590f921ef43e2865f2d3a1d3c3828da48f5333dc013826519ea008c06f968b28e21ea4210954899ef009c1328cf519ee094c9028023279933deb5a80051b0133d60468fc71dba02bca424cf1a18250d481540219ae60082674c09700f9334601d914c8d0300d488844cf860633446748303150a334413286810f2233c432d8265278e586400d84cf090d33c6082917699d31adc1d4967a99a3196c45e950692cf52844b38298999f313456384911895333671a90bc999333fc2478ae097f72eac5568ba312662e525bccf6d1e2a0ab47ca412dab5604b407e87ce8e632de43988bfa997b5cfc85f4cb1a60a5c6c9a34cad81fa4d5c2638bae9957) (q (ReplayFast.packedGroup 6 0x274105850501be1224b2d808b046a0a2c29f97a305690a2e06f84890e761cfc75891cf2daa15f4a788308846b14eca2e8538841704cc013808d0116037c244965b0a0a02749fc84cd046a082c10085532e5a0ef4a588f192406059c7e8423582664fe4266820101be1224b2d8505296201cc07e89710f323c643a380892e5a15044cd81672bd9082e4e882b482670d9c10080df0912596c2828743004e0da4133808d011652c403993ab1b861504257815b0e063f1c4cc8133019e5bbc11a8f1905160fcc279972d02ce13bc47388431072077c10596f6851723c48e7828b218514162448acb27f2133457680df0a0a596cc09450595da037c56593f9099a1ce44d28489013a009cb2d8ac905165b841b4957f239e0c241a194b50eb214142ac4aed95964fe42668739134a027403c8aed0912009c046904501a6596cb7083c495e70a6c0134aed84022bb41d996ee95db080406e824b159652c424483d706ea1334b3c808b011a4d941904acb84024fe4b77809d00e60804a58824119562b2c96d8835113e2b324cdc2012dde577c1df899a959b603c8a38d2295971504a9f8506959357e42664abf96a22a842488b529547336c2488cdc95271acc23f861f0c561792543d3a10c564f62530c3492b9a51e2526c2f92869292698692312595291615781a724651a060d382a90d0128a6210807c944317d435e9183150d287e2209176940f155404449eba6324082205c7631c19089e45a87f500b611ac113840a93cf08a41b48a7293a352846e249c58fce1d5a4dec4610201269e73784610bb9268601381009323012c0be8a91013a2642177d4b905dd070e0e1938c9323049408f83c3131f27142f24989ad7a25d603285e492db560484c47d18fa21ef43e486cf1add0b6607e82d892631d443a48d6e920b0f2c1e38c2c8917257c1a443a18d3a122c1d048fb86661cf2475c6632b76148446e862706c902ce4f480b291771ba492f47ab830e08dc26381670f5521368d18857102e213c45a803b0c9e028c21592d70196156ca914833a70620c69ec8966905f1924346820119d11b66bc886d901cd20962b4862114211f1e56688ae8f67064c5594171855205c23d4c2a9299d1e8627b92388f0f17fc01a82a904e11c06001804715222b0a361c2b1004d1a9640b91b28ccb43bcbf145d5813a025a049c5d50125186606e82e48bd31d9496f45e7a2b25c9a2f2c2b5004d17161b38dc28b4f00eca408cd08af300ec01a8f148ad30a6c013940a8a6b17fca3e827080df08a4037453182ee014228bd5cd2a3913e615e807c898f06e494943db84ea001c13185a687a325d456c43b983fa0f0a1c8c73927110dfe526876d0ede369403c436d86ea0f6a19fc02700f90cb6691951719b90b96013813085b3009c09a421d8ad2119c8f083e084070e0424241d3887a1e820b7d451250231a2055d3cb2ae90276013808b013a0014a2080ab093e03fc2258b0f13f2154c074c725117102ae055802727f203a40468647013a0014b289697093e03fca208641011618bcab8965b03a605bc2f285e9077219a479383092ce5074e00292d128821d3c2a9850d059e5d641a482671e1502ae013808d0c8e0274002849f01fe0ac4a20808b04ca02acab8965b02de154c28682cf1e165594bac416f82de0b3c2428f0b0e2e22e20b7c18d2b7e401455d40ab893e037c5f9409d813a074c10e816f0156049c9fc820322a60692101c0ab004e049c24f809d03a60dfc1c8832d02de04ac091848927f20ac4317820105b2559c27c8023016a0b942f082e907aa4d5c4d3869712ee24142ca8a790b661c644838349125a51e41018fd919d90b96ab3802304ca4fe46d2833f05ca2e440d242e58e260d2216cc0ab004e099483383d10c82127c2b882e4813b074c1bf8391065a08740b780ab0256048c0938489004e0c24b4a849f088202741e882d30726598c16d8edd1b4a056416c409d86120afc9fc8cb707920bc42cd8201077a0efc53c85b31202223c04e8ba1172e2e7c5c683830eca1a741a7884c813b080453c85b3120620f4486859b1e0206dca9a8c97168e339c5228a491dae492c01c81610139074e013821d05625f944d280ab0246022c046812b06da049c0e9839127f202ac10e8127098e454c61c44c781d20e4401393f90562430c1d180ab02465f941e9821d024e191c61c8333065e4fcc5d782a32cf610821bfc0e906fe0e4628b80e90402348c28b832d0156122401380e9056218bc29884c7072114c62448524872312241c8849f15911496b6e8d6083a70c2416e81d28a2f02ac24492ae85b31ccc2f080ab004e087409383090c820ac474a8e7505de1c141e8874b05b1131e9ab869707231f7c292432d81d25c1419680e906ff4fe466d432da7f209241218b3c844b0c0ca8341d3866636920e6c2010a6105be055849f004e1904055816f024e0a6c08681cd03a608946fc8570844b190414d94d11ca215c20e9d01903a6534484641d3844a180485041cd8156009c0b78127053604340e681d30136406419682251b9a3e020e9c10d004e0a6c09381d30256048c80c832d044a38fc7c09091080e46741bf8edd03ae136425d4225a8ce3e1a0e9d019044a0cb4a3381d2865b17fc30090fe844b42447e795d52119074e7cd8fa32baa3d920e6c265015604ac09180270116) (ReplayFast.packedGroup 6 0x40a481386bd01f203f407d82f1054e0afc07f8201083a0bec15b886d17a25c1c606425f853e096c07c80fd023e03ec1788139054e2ee4326923505ce0afc0908a7101fe0804086825f1aae3d247a38f431e821af41f3838b083a3cec15b8f3317a2303430a8637268e11b448b891d123621ec42588db124a1bbc37684990ce21f643db429f8bf617d4878425f85e204e45dc85d9023e048410d829f092e097c02c82c320d5097e12f829e892f0bc408f8121021a125c20e914320c9125e35e80f901fa03ec17882a70402107415b8c06883b2ee42ec821b05870af43a3429f81f203f408f80fb05e204e41538bb90bb20b9c07f838b053e016c02c90cb20d210748d08a88854f0a6c8b89270853f04347ad425f821a597209cc11f01fa048408680bb14165ca43fd829f2e260a9c07988b700b604e401a82ad0bea217c04186c10d7a20246af87f508a2435c6fe844b1bc904e608f97290ff603f415380f3116e016c1f2812104c6282c14f97130402043481490130d7a17bc12f8497203e112c06c8de51f8e00dc4a78c7d02720b0c45442a7823e5ca40908a0b053e5c4c3fd8201021a49c44cb825d0c2a01643e6902920265a3c35e85ef1aca19446f289c313820a9c48b804d10963f1c0198fb70682054480b86f120451f3608685f522850a7e00387fb023e5ca40908a0b01fe03f410d8223021a32444cb80590f9a396445b844b1d3200d414f808310121fd4a7f908105ea435a3e6c007023e5ca43fd80fd0436088c64880fb01fe04346f28a11245641843e647fb823e0af406c811f2e5203ec07f810d0ff6379422586070566001c07e80f90436088c1318d47156241123fdc29b0f9a016c91588b68f9b5a3c8f7860120511f06a2385d328ad17766e7954c87a702f43f940858bfe021215dc3e701461fea0d8c1b115562a62152c05f0691001e72782a51ce20aec73e85dd0f9a1f043ab94771b7a001c6f78e6f0bfe0b244278855026e244445d8e6728f636bc72542bb854a39c42ee800707a61d3c7358e6f0576024c6ac81a715fa0d341a18e4a85770a9473885dd000e09d442482b2854b0a9472583430c5e0a9472582bb1b7a51ec7338e7d0be222ec4a08859150637ba15dc34514310a962ee82a5289a18bc50c42a5800e0d3415d8dbd054a001a15dc62f131d0a96152862f04ea0f4c15d8da11ab1177673785dc8f1318843c4473d84c63bd4356873d1b1d249e29394d891e3027404848ed855e3222473c1030901229e7cb811321bd12a63b98e7a87c70f8c02d84a887ef1fcc1fb45c18b82249c38642a3af362ab2037d2350f9e0a8cb3d806f07c10c5634f8314900f13647ec8c8b2dad1e6e14d88070f3520e64f68ade900f3edc1548fd08f37009c78e4793a9ea173ca474085807e0b24a2d808510ad0206154945a8017516c00580808f23269c6a9476b905e250a3a3c2d924c910de4d2843683871dac0e1436d84820db239fc607167116a64d385a88e77012499d406f8f9201ba0e9c3f303a51cae18c8e808dc32b742d589528127027404941a9840206a2369c59b0e55073e00981ce8d731244697468f813a25e22e2c4bb15790f3e91583ce8783187c1e0455f969a2dca2a5c8ed145914fe4038a9a863f187c18f45398da6430a282cea907de3792277c42f1dc9128e20f9212886f1ce4822441984ea001c38888f306410f563f4875b148e2f8a1b4d5730bd2225c4818669057e20f4be9830886cf1924370433d800619244b942df8c5e0af211ac2430a9248020e5c577180506c611b823904762a7a0d4c1a90bc606bc22c962e835f02743ac41a9835206c407e95fa8353116423281b1046a1a4c1ea81af0cb60994935813105ca0a6c0d482df273e033c3c9879b12ee0f848958eb10c16152a0d4c1b1046a178c34782e504ca04c476e86932a3a022c04683d50cb644ac1b38a1b03520cf4a1881ca86cf0f5435b8790846b0c0c0d895070c161164232844d02620b94241829b019e2d0a105c509086906c60d8830308b24f24098865b2cb60bac00d932b2ed631742f296e1053106c634983a9265506be0d7865b27920c0c0d896192b0506c62c9858d0ab2092c0d8852b0cb60c0c54284a2836315647588459013a4f24b28965b051614fa0d7c45912e106a607e8bae82b740144fc41338caa1ae2067c0cf0266141410094b109120274039873702b6009c9fc949b05360234b7784cd041606a40d8853d0a8242b48508acd214617cc44f9459106a24740d788b1274d06c6013808b013a08042af84188353133410096ef2962090485690a1215e2b3435e889f194218ec41a8185123a06c40d488b1114d056e013850506ce064c3a38c1b218601942e2873706d2056c6eb80cf0266122404695691dba3f1c069843712d2583c99540cf8a7213bc20085cf2b16175ca22804902661414244809d0e6e26544dc853f0fd608d41b490c302b60194a658fc71dba033c7868d3a846b141439b809d09de51143ac85390802173cac5853f2c02012424480270bca022c14c8971046a4aea29cc4ef0802175c02485050912082a277c09d0a0a122402480272936082c3a3828baf461792105cc012cb504ce1058133004e023404580df0912596c282809d0bca5e8c3a394450802542c2e78309053225c439b853f0a7a08d69018a608417009c04e949b004e)))) (q (q (ReplayFast.packedGroup 6 0x129c09780bb0b16344c33782ff055a4a8216cc541192907161008d10824b128412982d8816727444778c771412049405980fd040234445a5980f113e221c3338c9b030a1a2462281c50d6a30ea0e2c2011a224aec9ab81a9050e42bc1ed861c816702cc0e296f904a60bf20e2c7190e4621f442440b381fa0f5c04e8667038a1c641ab87230e3e094c42480b3175e22f417083c505f62d2a0e2c20103890bf61009629038b1c1c1eb81c7141a28149e1871f1146227448489131fe64fc4aa94125941231dc4e888ef0c220f0c092833b038a199c50c41c5867604c410090a7215a033c94581a9133a42bc35e8c58824b23bc4e88c77141204940e2861107861edc14182fd0402284cb9690a685fb02ec1eb969704020434945939f057e06a41ec8a0d140a071c9e183a911462274484886f1fe62e2417e43d98906112c23480bb07b2429c79e90af2142228c4d88841174a343c62292cf0de219bca9d8d20824b23bc4e88c771412049407e81c5011a269c06989ba878718440e280fd290a47940698253078626ee4f48edc8c23129c1eb84890c2226ec14d85411caa22e495d81a9133a406422b8971a6324282308c4890cce4abc50641c798620dc458d41c5874e092c07e81c52b5a48142538489255e343a0e2c97101fa566c141824b01fa02740e28127038e3b7430889e982a60d220e3c24b01fa08cc24489e9142a06a422181c6942b28541ab8a198eb228342a09244942b26748ba809918ad1ede07e93570f6e0c6a504c9d118ee1cbc3338a0914272d2c1b88c9a941b39a45b14a099412545c6874a0981fa1504504809d056602742a080df067656ac5114a09ad121d6438c8ecc93b319bc94849d1a7f23352333c0fd050657e49ab831b013a345a13cc5fb04f115ee2bd8bbf0bd63ce433349c3856601f2053ce5d006a43e2037cf4321c23f5c81090d90bfe029a003c00700dd23ae00388ea9383001caff49a7800e2c22059c007016524c600389308773001c1dc421d800e08721e1c007078504b6003812c933f001c5064627800e189a4cdc007182d26660038a7a872f001c1cb4373800e0dca4cbc00713b12206003888083ef001c0fb498f800e2d82070c00701c115c600385708e27001c3894153800e054a3c6c0070f1908be003822e8cbb001c32e4979800e367a4a9c0071ced09de00382769297001c5044949800e351a4a3c007148523ce00388f28a5f001c297405d800e017231ec0070c79084e00382128e5b001c396480d800e20323e9c0070fa5108600384208f9f001c3e747bf800e1efa056c00701591bee00386fa8deb001c37a478b800e1e2a388c0070e211b1600386c48ceb001c33a4611800e18420acc00702b1169600385a48aff001c2bf4521800e148225bc007096d12d600384b4880f001c20343e1800e0f82119c0070465250e0038a1492372b8462288db81862e9243ec87d057922f613282eb050e0d5243ec007117a099443e48bd86021d3c03e48b7800e0c6431e487d8e261c646d2487b847a55cc8f492a68a17142c994486d989a030c5d5486584823f8a42fcb1d1ead212679c92ba8ff7001c51447cd8f22009a3dbc2010d6e550c68b809d05691c763ad864713011c565758ed88ddf154c60d458f8aa61cdc9dc443b8fc61c741fac7371d1d06061fa8f4903021bba1fac43b04022b841fa8f430d1a19f4622846508be113478a8f3f1e82030c6a08ba51152163445a8d0f0b46123445e8aa888770fd47a18d1108ca04c457084911a1e3c5422f858d174a030c21d418187ea163c6898f431e921edc688871503011ede7a487b70303060468747b787ea08047a185ab0b461f9c8c44715892219bc57080df18891bbe1fa813115c23c543348f431e520be46228309057e060468786ef0b4612446898d110d56252466a93c31136223c1de83a5174a4cb465f418187ea3d0c5a5866914a2162c2bb858d1a2634345d287630e2a3c540988ae1022202f40c084471e8234e479441819e2a06e411b8d5b1aae3cfc8e48467083e251c47e88450302060c50947158b1a2e942bb8d0d0b16344c05d8ed507be33521fac71507ea11640eb8f490f6e114c22d84410b2e3cfc78a8f410ab63504051864f2e651ede22c8f4907ea1c546898489094e129424d8ae11a2233fc11c92090cde207c62288a12aea0ec466a47158b161c54687474788b63c5238ac489255e0ed466a458f9e861c545d2858f01ba1bba38acf430b161bc600380bb1a1e1bbc10082172cbe5cb42c1954f1a1a09440dc935d19a91bbe6878ae10b461244688868b0fca46221fac459174a16347a48ba50912343c229845b0882165479f91c91e2a3d0468983f5014622a46bf88b5048e3aac95593308bbf106c2ef802c8d8352d4562467189e25c92328c0070c061d2c3a28641101a1c54630463797da0f122f7d383031a304224cc643133d125e51093411ad111b62fc886510f91076a94884e8677027409842fb86e2326c17d88a312124ddc2c68c9e85f70dc412083d727864cdc64f858f0de50b0ea1696d31296057c4478e6306910ade8009600854f154c2cc425f85a60b6c7e4413984022632090d0dd0c26431208fc20102420bc409c8bb9023e150c15982f1027208a45448d2b01fa0bc409c8bb901f22a2417380fb01b20cea090c139023e048405d825f2042) (ReplayFast.packedGroup 6 0x8041598c0b094e1224b4b809d056625dc04e95ab2dc203f418d861b0d2e18bc1008a11140201f40af85410d4600844ce958917c104a613e87c50f7a0274131884927d2088c09980fd06320a1420c81292b1e2564131813301fa212414286b7083204a410084590ca904a609480d901a6101c01644198266212414280fd0c6e0d2420c812901b2034c385441982661adc4248285063203f411187bd27d2027431b820104fa114cac795ab00a2106422080b88833098c01697592bea400432a4133893e116c100861b094e04ccaa1822309121a5c31791530612209c5c14223813a080422984a70c36092cace959b01ba088c490853108312126100861b013a150c424959d2b0d2126100861b2d3218dc229809d1092116c9fc831904fa1f14ac795ab22a60c241e296e107360d043198eb6909308042a1861b2b0d1956aa183088c6f212410087c50f7a184404e86050c36116c38f86b10cbe19543de93e92cd2563c43783090c6d21bead5958f04960d0c695899a9093027410087c50f7a1844b34861b06a9211e61f8525185121162928c3e86d720941b548279896538c6264825ab76163412448058b321bdcafe47e1a2fe4b72289c6490ba90a361468320803300645538201000600645c087e71bda1b6a23dd55924561b6a1bdc60d22d60054008820100063bd431f84b70e8a0dec915945308f6237426a851286f745ac008837a8a7b0184243453b890a08a429e4513ac6a14ec11488d88467075411944a98a06226a216c51308110476023842d0952019c08e479fa1ea0bd4845478b806a5c823b9d0b92632408a397d0a1203242c446a8fd08de33a2c3df46c98a1236aa362cc4f0f2e30d235acea90d134c647b6466780060114ac895b712161694413802c8caf111c86843c1803e0044303861f177a45ac3f388b92fbe09644c0878b093a0f021b0c361056518d62188b5e8c3b3cfca1a8f288c231814362864a8bcf534481445a18402000c77a459f861623bc79c459da73e415a2cdc2b5057a01945df40bf817e4d422b2c0bf16b1158e05f94388a9b02fc4234215817e0852281c0bf100913d605f884489df13bc6da901a89df010c01f8fd287e3053c1f844cb80c64eba25ec8f3052d12862f386fc830321740c042818a820a02207c1ff041504e609c840e860b490410697ee80330c1426b845d0402000c00c8719060b11741828463ac0259c2182c7e70402000c324863f105e1b3c23187490966203418289791342279c8bf8788892b181437a85ea87b7187c4c281d0817f02fc53843d989ea249a1e1cb6515650bee28196ac841f02747684209a00218141ec85ea817f116c17d859d0b3634746bb84950afa166c68780bf08b211042cd820902ce2d42104c209041e362c6ea8de30bf2384a17fc027104908261a3820885fb116418442fb817e16842ce83da817f082405f834714e902fe10780bf14b217e410484a114a6362c2ce84fb05f628e427482fd0786295217dc0bf14b20bfc53682fb149e08242508a5309f6083c37b83f30a4e532423342fb9b16083c01e82fa85ff082410782ff09d21d3c51c42ff841218142508a5309f6362c10780bf14b217e437b85a10b3a0bf452a86c9299200a40aa84cb08621dcc2f5874f0c3e14f205fc209041e362c2cf859b097a29b42268a550e9e02fc51c8a65118e13a417f44bd841e17cc6c5844d1c262952250cd8b041e138c25e88e111c6231445792170942296226bc74f105d128605f844d14a909be3c6964f0e59083e13785a10b3a083c1edc49b0aee340a107cd770b36082425083db1b162ea43d18d250b42341413784411d66116424e849f017e3b0c69188cb041e19b46ff885909ad1286229826f9b1609bc53744958b3a166c5d48577174d09be223845f14aa09bc52c43db9ca6513410443d98cae12da104ca710412116c6c543c38ac63432104c20914e109be1e18a5c841339fc137820907b217dc17e84411cb50f662298e52878716841ec4209841209bc73f83c308a60f6c2208eb287b716846ff83d99d5646bc46543c38bee139c2208e728413082413784411cfe17dc2d08e5b078637c2104c5a10b3616dc6828e7f04de114c220849f093a35dc2db859b04122ea4625820f8cde030c57442098b6e0ec41788e5309da0824a438e088413168410782090b36028c75588cb10324cf40ef883d113a55d466d43c385f235e2137c26f1cf10bee17d91fc8677142437d88811ba614a42b283e084df117c137845914dd09be1378e7f0bfa384c24a42ff834223d42a642fd817e2304abb42fba362524a172c55518dd0b6633184208493164c2c28c1b0ab107165aa837519bd04d631a9502825f12bcb6841259b4a486a06dce212eb902ce63b8125077e0494059812f13a21cbc6878b4b0fc203f401380db06da228c4848d13174a55cc24480df05c904be0598bfe824b02cc0928bfe823f047c09a4125840234444e88125038a23fc09741c5849209045b1412f84022744b7e88a1125a04946228c771a1e04bcb968cff267e1a743cf85410a0e551c31787372376344a097cd0f2dfa227448986b7025e344c35b8ee525160ea4913412fa7ba13bc6864125988a27440598c7711fe03f409281c5025e09045a5412f969604bc2538c14825f5bf444e886f113e20d41298d0b19fe1a7416c92db00e6)) (q (ReplayFast.packedGroup 6 0x86411083e283171c940aa806d04520864110818b06be054c1d6418b856e51040aa82f1028e3f440368219044218841b18711052a0d2c0c9818b0536380c79e9099203242a401982c704d50d8e310836307bb18143a7831d0c950eb6bc8870b12910ade10c806d056e5e44110894906c7055430282291d9a1784310826306a90ade1b1806d028e1884131874f06aa1ac415b829486c71d2c1b183e10c42098c24a86630cba062c0aa806d075a00b406a877e875b05540a383ad056219ea1d6c2630c420d8c1f084950cc601b411487e082ab0eb4310806d02aa192414b835f028e38421d6c06d02aa1924138c31d25b905560a3806d075a05540a5848a82ab09c40aa83ad028e08a445c82210432064c4a4917f0c4229844f8898508a6120a138c3dd02aa0a6c0a3827087bb055419f43ad82aa051c7e882630d8601f414d86510a660df480c8f3d215e428c01f90f92e3d0ade14d8271a03222444b841558e9e055440d81471fa21884131969912620a6c2108781056e406485886e50bfe51f416441558c42051c036874f02aa0a5c4a283850326062c1af83dd203242c41d690a082ab0a6c3a781471fa201b480c90b1007e36cc138884f10aa04dc48888bb215214ac0aa819506960d7c4b643e38e22052e1af8348828f1884036873d25ba051c18e95bb0452086494685a90d5a052c3d982970326204c1f184b50d1a152c944862104c61b5c24e84988a97119c2849488896b188403692dd04524a3414b836304c64c4425a86d513990f8e04d80b7214a3cf480c90a12622428c01a860107f238d436a88a9044e0c8a0a3c73d028e012c036814b0f660f8c301931087c71cf43b3414780da052c39e87b30c420a5c1af81931026098c016854b2b76192c04d85ed0ba618143d08f3d2032426485190a1216242a401a825b028e13841f1454b84c6052c036802d0e7a204c96e807d05aa152c30194da8a974b74409807d04c6152a3d9c81325ba098c3039477009e01f42a5c02d05aa152a3b5c7b327051cf614d842d1ba11cc606896f88a6701b431094530a664654319470b8e9e1814036822905063b340ca86330dee1662380c04314b51a96020803f2b651a8e9578b250a4a2dba31bc55728310f4e02d94c482c700e40b183d28c67528445b8ab28a9f153c6b441f185f207c2312c87118e517c60c58a268a975e4496e8efd2c42152a2b5d3d90ad506360c6847e863f22e42798b06831b218c18f818d020516d651f84208b4f4e0c159404d8896013422b8005066a23c229cc85b026e36749db411da8ee000c30380052b2210c445c811d059e1c02298d02b1c2e430226bc4530201125e0db8215112a0e1a070c0e1052d0eae0138180863b0eac31f8649063a1ce44e28571251a47541a189e6863b0eac321863f0c921ab4100831d0ae25f7c52582d719d10eae3f3831924c50dae33e876a863319f410080030ed50b8e2fd82f90b4d0956156849684a3518c096422384460a6c0138a1084470a6c013822322fa502a111c29b004e01f48ef821b044645fca0597910842006cbcf4223873a0a6c8ae8afb004e477c12a8251076a1fac12682630f921f1431283191b1e1ac44a3835529da1d5462e9153156a088c191428d8e8a197424a424f807a00dc0218f1084474fa41ef84ac83e3044c2fd8cd1237a215c00486a4831f0ad46a782bc82f3116439041738c92009c11181010c42080400183bd19d21d240bc86430c92009c11181010402000c0b98ef502ef0ccc39e41738c9205dc0138223020218840b981f1133105ce10080030c92009c11181010c42190c3f386fd11ba0ef4674874902e616540c78675137e189c198854b27a2116c028418f8c9208041de8ce9004e088c0808621104a34aa0bbc3bd0c92009c11181010c4208040018ce90e9205dc0bcc2931b1e039cbcc87fb09664ed20bbc649040233a41278219004e088c0808d2b02ee164c2ac41778666190c3f386210c9208040018ef5212a1bf446e866314ee1bba0b9c649004e088c080862102f205cc0bb8ef7031e5e44ae581f6831f05dc324802704460404310817302f21f9c321820100061ce41de8ce9031e1ab414689b307c20b8c475853906d5063e3248027044604040bb862102e63bdc0bc8295031e07da1b5c58d0ab1088e3038649004e088c417807d01ca1f9c229859311a24a248b580130755088e1de84530e921f9c12682230c7e192401382011422117c23091890b1a0dac2c087cb0c65088e229863f0fce1924111829308be1d72111c7e70e72088ca3b944d0ead088e39c87e70c0e1924100800309ae1f9c11144d7a5121b7c70d878888334da42a6411990c6041c08c43fda2b210821a7c6470e9e2caa18dc66f264d0b660d492ba84bb193c1f385f10c2a0974425884f07f909e632783e7229a09e4aed884e851743741578f4284bf018403181f6844720bc26b8749069220344bc4171943e12b2099c2d91b4904a624f828a812b429c7a18fd7216e05c486c402188b6127c094861b013a08041598c0b2b3a5a649fc8637013a56ac09482010566604c60580fd06360afc253827d0912008412f969705661ef434b87c9040228443ab8541026629e42da8901111e1cc499f80950446225c2b18383069e2dd2111caff06e22f52099d69716fe35cc6108bf71c4e2faa010c09d0252) (q (ReplayFast.packedGroup 6 0x429a05fc2b102950036810800b21c20adc302800d015e3f5c85b8041012a2f1405f918f02da04fc1a1909c817f2154af1829b0296108a006c095015e3d0c5e290b720425fc4853400b801602bc7eb809521b613ac26780af1fae429c810809521b613ac00590b72fe22bcc7a1400b8016003414d8093178100360578fd7204200fc04a90db214e06842ff838d21b21c1c1a4832509d6397c164814928b6213c42b8855001a04f409d917b105a2444445816b0e1a1c3c1bc80ab047655d42e586e70696227c4518a61110e0854841835d061a0b42005c0af1fae025486d90a7034240842ff803f09d6397c7a1832300161e1c040814910ae215409e813b048a118441689111f1e05ac386810f095255d2057c12108be02fc5e0811d204243742fa90df02de43841a0909d2886250442c8d691cba36e47c78f43141e282c01380af0f224e420b7d44d0241047608e8121817e0ada08ec11d21b202fc5e0902108be111c09085d31ba6156c2308163a1a2437c7c78d690146078a090c4d9288d047604a90db09ba096a05fc09521b6048486c80bf09b2136c0b140bf824243648108095214e05bc87086e90bfe09743878f43127e047445880be82df4084853812121b2025486d8345213a09e485b816f218a5fc41078f4284f31454302944684bb17fca24878684b75134870411d809e0274a208005023a000c45c818c824313f40908163881242da090c34721c2408404a90db09ce4c6414d80270645025604a825d28ee42dc0b18e8d204101ae27894570bb656eca2a806b03ed02560908f43012a13c47eb8163214e01bc2698527218a016c0ce902104b647b485b425b8242058c15e9021012a13c47eb90a700de134c29390c51e86117c3a78db307a507fe3a782bc82c704847a1809504f2136412e827f218a016c1f2874f21c207fca3b977f1fae117c7c78b01088e408486f87cb2696434412d898b109e215c051816328fd07fe85b8279012a09743a790e109da3f5c0ff902100963e3c090875106760c8cb53886921bd07fe13c90b7012a09743a790e109da3f5c0ff920284ff187c2939455082a007491b85d30dfe2574210425d84f2136404a90dd05163f5c14b852709a64274810827f21c213b437590b71002117c230844720ca437c3e5825d21a109fe0908f4321ba408404a8e5d10ae0f6400a850b04fd0a5e86e90210bea04844db8f43218a397442887f919110a2e86e827909b202540908f43204226dc01a82c7216e1f04ad390c484f30a5c7eb828b04f2013c86e9021214e0d4428590e086a317d404a81211e861e1c42a885112221fe4a2188ed213a2794862428b852e3f5ca3b828a852f04847a18297033a429a14bcb4b09e2025205fcc69216d025686c809521c240842ff80bf1fae0a5c42a891111750a5e810809521c204847a18787214d04d622490de817f436404a8297017e419486e90e1204217fc0908f43214e0b1c15e8787216e21443fc88ed218a111c91040bf824226dc86e90e1204217fc7a1803504b61ba41f48e5f0c2a01648538787026a213c29a8b130fae216c4258c810ec219ac1a880be852f436404a90e128ee42dc270828b82420c8c2674095812a3f5c3a782c7289a42da04ac1211e86408401a8323214e43640af819d012a1d3c86e82bd1506213c42b8137101e531c1a190c5213a3724223834d2442419213cc28b02430a5c6208297289e438481085ff06c63f5c01f825b214e43745e08a8310aa244445d90d929ea13cc3c9860b0242437c23084471f1e1f2c868884d04f215dc439972521390a5e1b18fd7216e0a5c163436386c602741d6850d056d0eb61b1809d058e42dca8690df204204340ff89911f1e262c32b4363808e02440328363075a10242f243ad804e408414d8b4086c7136428690b7004e0a6c4f5425f8a12097a163cbc11c6a408215bcbc116850a9e30f95ba8517429c14584ce852f1d3c5799021216e2354870427fa1ba22c485b956d1e8501be84e813f02be0a6c7a1819d057a408403790b70c02516c5e284ed0e9e4382037c00120ca0af48108f4302be09fc3a790e100de17fc40083d3218909fe15e800120ca40847a1819d0066098c84e813f0536436c13f834b052e55e4a2d885709d6203c87093030c66431214bd0210bf6117c86f427f8c9240840ce8033027e0a6c5eb90e104fe09acb8f829585e2194486f427f8536215444583788003427409f829b069a00047a18033033a016429c97c0800342741a68275027e0a6c15a9021007e2f5c87080012882513c27f90db21b237248fc8dde80030d3409f815f216e578c427885710b604dc41696c71b920cac86290d90b92368c13f90db178a068400042079eae217c1034193805612120c5cae11a1e335497f8d1082af5d7441c89b682ab1a7c6124153ad460fb45ce414b80ca09c43b34147966615b2036c14b02aa01b431081470c924b7414b831d03261a142ac41478296062c0aa814700da08a410c82210c42098c1a4835f02a6257c1de83a5077e5e4441b89490e62146ca3c864705ca165c2b9842f0882111c56f88e88297062c0a3806d0c42055c0a5829682af062c0a38621052a055c323818b02aa051c036822905063b341a489830ff9055e0aa82190c8e062c0a3806d0452188414a82831d9a0d24381895f054e1dac1ff8156852b) (ReplayFast.packedGroup 6 0x166a1ecc3d90c821c6410443d980060274b3443d3859e169a1e7c44b08ae11fa1d6c485088a121a1d5c165238e24aa1ccc1b9049d0e36b9d8f4686f7129400043738ba2178432c8b5e86df1d54399960686db36e472b94291fe90d8e27190e686bb575479f41258eea1de40924353a9b230721a8c7eb2f490d3e57d82e68677024400484ac85570aac01a864480bb075402e432b8e6e1c943f58e8e86531d8c13f42d98aae0b62191d5752bba484a186c4910b5e08448fb42db842216ba16cc7392ca90b5e3c7859684ef09dc295948885a73d8c7cc84ed1f110b463ae92dc859b07ec18442c796d60dc465742a18f3e40aa09ec4890279074e37793aa8277074c09d404380861e2a14bc04911e10a563ef836c84d308a413441cf804a073a145c2470d7109fe2a287aa84f30dcc4a142718fd20f3a134c219133d097e1b792a484bb0d4cab9820d1462240a0d1c69f0345096e38c87231d99093eaba935b144908f6484887f2ae6226442082372a7206e4909819908de085211dc23d0cde27643d892de823f047c0984239af3e004c8b6420f8cc242aa0c6c4fb292d05ee0778e392f0218bc48091eb0a460ae20a3c4ad15be0002027c341008e051c02580af0612004c027865f1a2e3c12027c047028e0acc02580af061205ec18b82d705a60a0c1d882bd0536191c4d18017225618f431082bf009e012c00a80130022057c6798e4d031a10841cc88dd0b2e0b942dc87d2831b5064b4b86290de6080c9d8970b172905ee0238147057a0acc310829b009602bc18482f1009e005c00980110532579c8d0863d0e721084a0c8cf30191051e1a0817b009602bc0278047041e502c508862100224b741ee97912342514c988830905ae2c2c00a8013031a0eac0a39237131e1f9c1c24147828e4a141548ab6828f1564a4481471b05083e02580af074a0efc1d88011002e004c7268309057e013c0af862916062dec6048be7031a2aac9d841e396ca5f920b7c2710201032628396fa815f05bc02380c902d6004400b8013056618841df83b11c9a0bc40278683239e3b8c18183a503c60a64ae886f325161f5c1018669008e012c0af942d08b22544057813110822c140d8924e840732dc59b8371190d078e023860302d6012c008801700263934334815f270e55fc7678219045256ac0d88459089a02bc5878b0515be3f2445f85772e1a1084449875f25de4c9c3eb8cdc8193005c0b7860305e2013c1d8868d0d063b8c3b38bd9068203220b7c04b009e011c178816f28160af40c6880b157211640578aef02262a720c6c047009656ac1d883411a9105bea0597fe82db1fa443b416b8c920af20b4c531155e05a48148e17217d05a60b48e17127a42d420e8f8882d33db480f901b21de485a0a5d6a90006239a02bc0570af2015c79480311ed905261278d751e5a00c47b8405780ae05240a5413f84be4eba02bc0570292000c1c0813f00124eba02bc057087e359a0b1c431090d052624f8056828f4f641848f0505b615aa083c4670f4a165a02bc13f028e015c27b810700064ebc04b806700c201942f28341069d041e0a380570aa6027408393830bc9041e09f8057028e143c04e814880af00bc09f814700ae027428a875880af015c083809080af4cec001848500ae1f243de87c50d561abc359816b0e3a18420a3c13f028e058c0b4416b91724cec242416982d2041c9d7416980063b441014163828e04fc04e83470eb1051e0a580ff013a051c09f816300ce57ac1a396010eaa26b443187e90ab2104429383410e0a46842f2829915660b64629891482c702741a38148829704fc017825f0121051e09f802f08125134a2385d7028e052404b8a912b6a2b0a0a4d60111ad051e09f9447004e1cec22395b51dc905064ba95c6827f050409f8fb6828300fc5d8413f80723db209ec8d7019d04ee21e8f7100723eea09bc61326f104d6692951719bd048639c8e88823b11646dd409589723ac472340878fb611e4bf9408184d23112037c0f32dd2121202bc4810992121202ac0cf15bd0036497892280171df40b381468013019c29e40018002002c1a190e080034084040800121ba002c870800d0c1a02bc7eb809521b6397c84e813f00de419413181211e8626dc08e819f1cba05a426f80a7109e215c86c90c522f604dc40784610dee18ac079915d0c46021c7c785eb06160d2c004805700aa08e4061864d059a0ca41958769092d048600590e1001a183484e840101021364013811da042000486e80af1fae025486d8f43136e21d2037c06f015e3f5c00090dd007e0a8449a8857101e025486d811d17663d0a040c08100de047600590e1288a0032040c001057901be00590e10a220032000c00b21c2003430680af1fae025486d90a70342047414d806f1e8601240029441013a0ac4a4a84d92042000c83290d90002050437c945b200a17ec09a818c80df020486c80af1fae0474853807300de002c870800d09fe5c942ad86f90c1a59a415986210bd6408414d87450e96203432e8e4502c50206039811d214e02bc81096691fae192414d809521b6068400590e109be050404089550bf60a5208ec0af1fae00340498f430066025403e82f121b6429c00590e120420c8ca148857105a203c6ef930321b2431437b84ff06f62ef2006c0af1fae025486d800d0342))))) (q (q (q (ReplayFast.packedGroup 6 0xafc82a92ba804303ec253802100a2321434f8cfb16e2026cb4b80f7007a122415e80b50c5e02e46594051807a0acc142805081730dc40f0402181ee037c07b803d05660144142801d003602d415e8021074a02e406883090c7a0a92068c03d056601c41428275057a008407d87d70136129cb4b866908865fe406840b981ee00f4028801d002202d415e96690c820a6c04d82f108a60d1c0be84d901720c248e786e50b0d03462538489029e04a205cc453094e0c0c712862880a303dc05a803d057a008415996690c82191c04d84a7053203f4766825b0e66014400a8339069205d451588dd0b2d0146229803d0e2a03440278050816b00f41599669057a191c22984a704021ce414485f11a56421c19880d12b1e02d416e8439017103de9fc80f681f317a4ab98903107a57dc17b889681ef129c09680f7093e129c04d812d01f25a5c66d814f894e1224952869d1a0904b607c809b094e5a5c244812d029e127c12f83a11a11053e2448b95187208ec66f40fb8402570a07cc4a7040203e407d866f1a4604b62448201255e337207dd40d09124abc66f40f9989e30e404d8b83094e1224aba88a3121255cc625409b81ba00f4ac180fb01f20ef40f5809b08b204b41188e4d01fe03f41008c4d0766129c24485931caa092c1be81cf0c5e48ac0a78249048619fa125c4a709121b8a118d669136904b61de824b007a03741d3812d22a5026e118809b01ba047204dc0dd077a0ecc11884a70b26395404d4231877a092c01e8231074e0942118c03d2b3907ae1de829b035f00f40d7807c8137129c04d41cf807a0af49fc8541094e12242b48df68173248405c40b5864202d402841af835e15049fc84590496129c01e848901ba56acac180fd074e1f3c8a98e28835f4fe40ac8541094e5a5c244820117be2fbc5fa81af1c5208ecaa3869d093e34120acc27d02b2164425387e30e3e28ba0d7c93712722424452941b2582336a0acc7950841053e42396ed17f25622095c4a716a104a63128ce4824f4e8478241238b125192063c1a706f10286050937f2ad502d6027814e81132ef41e08231138900f601e8541011206ba01ec03d024e0bf422c84a7013a009c9fc803d011602340938123018a031c05a83210882073a063c03d024e454a062c591012902d69fc81a5094e00f49fc81270137122408e8dca807b114c0d480270536049c086844103d600f485a80a31d5204a201ec09d01121d640f58089035202d40958123004e023424f829b013600f487a8a4d2055026e3cc852e807b02740138089013613c40f5803d03522f7405a83fb11561fe445789110536317c1ff90e4813707ac01e8089035202745ee80b507f622ac3fc88af122222cc40c812b0246009c046849f094e099414d8489040204340598d110ab23ac4185869f27f214bc4a9809b018e03140eb969702b21c344ec866f04be33aa0acd0cf28b243ca05ac12b0246009c046808b0112099426c8279016a3f644d3840f1c9902d61328027024604ac0ac8277016a3b7213cc4d903d600f404e812b0246009c046808b011206a45ee8265021a5cd44d38e4d03ae026c6cc41eb824e09e47c484d90112009c0468127024604ac1698f99134e07ac27384e11f2609dc7c842798352009c14d81270d6a2752094d0bf2036153c7c4408988b20224013812b011a048c1a185950e4e269cb8e40898e4a114c13c809d0252009c253829b024e12240398dd90c52141c38c93f908fa1cdc0448e252bfa05fc2c292af19aa2e542d78b3c84f3049c2298347013a009c25387250e0e0a6c091812b091215042ac847d0e324fe43a683dd0f8a09e426b820117de2fd4267866f0a0a3a7c1b18bce89af009c14d812709120ef41d2862917be2fbc71287970405133e0d2862889930d241ce9478882310445aa44b58fba1a7c3658eb52b110556ac496ed02a90466aa4800307020462254c19f1fa1128601a8fed104512663528fba892f0aa471a44958ece2842245c757090f1ce48be44819fb205a2036c17300d911e68db827288df4fcc35443278daa1b4410080030fca192425083fd063a17548be84d6822f0f7c68783270762045c20ac54119d1045e193885d1a222b84bc08907103e0ecc1d88c450922236c08b432795c2344424883b307622e9420a846f18ee4e6c1da839d256e0c9a237c3b109221f745a583cd01de4adc62a926d036e0e7461b44159a220f7c1d98ae1174a0ec420a8c7708de4adc72a446f9c56311220ac73707be0ecc3f583b1000655a420a8146864f30dc1938c5a882b1adc945841507c20e5c331979f06aa10d41a44445821e076a193c765036e55cc11d92df10f6225c480890313ba277c618866b0cda55ac447883d12261b4c43394130d360c9c2e6443d8c8e5a22211c25d2f850eae07f82530772269c02391f483bf1d8c3ed824103720c8c76a93250756077a20ed5b50b3d062661c8c430312313c5638c4901e209ea20ac2872741104659e80ab166d0ffea2c90c687db309c6258b19158e313c077824324e62f1a1f4c76f0eda36944d643e58e961252148cbfd1572123c603406fa2fa1f9c47d85a10df901a6148806900dd0f8e0248b0c805740140158f0a86d70ec43d284590b7a11349fc87eb0006477410d836b00062cbc1f18863028d0f8e800905487bb1d3439687230b3e) (ReplayFast.packedGroup 6 0x2c44518ae5104203c475f9209032e09ea03ac05501622b9412087db22b6228c4108bab11322424ab98d23022a046c03a817d0182210452f84690aee347c90993252fea058415d411581e203bc6838c7d093615dc24184a31a3d015612087db0f020f5c8ad88a3108224245d5848900aa3274b0a8d11025e348c43f95350a82151c0d992a7041a34640af81a1033e3314392858f0982146408a8d3f15ca0034115412f80aa0f5c3c08575193901565d58055025e347c0dc824f0b123442097c57700ab02ec12087db22b6227448988a312122eac69193df10fe34442a38d1902ba04f468f858f025e122402a96d915bd057612087db22b6228c4848bab10fe151c68c93df1a2202ec24483c701862b94006812f2db2341c2c7823d1a3d04be24482410fb6456c451889912122eac0be80bb02ba030c572800d2db247d469193df10fe34442a085471a32163ca01812f1a3d05f63c083d7193a15dc69193df0afa34420aec46904821f6c8ad88a311322eac0ae8d23092615dc4698d1f116a484c755932482bb122412087db22b6227448988a312122eac9ef887f1a2215042a38d190e6e04f468f842f277213046b8413d921221fc4208241078e06e4a9c81df0332044410a413782ea5ddc0c9406980424f640348c0f11ad043601087f081af043402c80d7197a534a06bc10d2b7901462308050819f0c4444d4051801a014204ec7e9061d02360b68bd881171044578400d81ae117c06b809d004e0a6c04680b105e2022c81390290d7a00348d58447203d022e09b808b013a2f2406b80270536033c04680b105e20434136885310a224943fc813d1f2e081422390d6827b1af4a2f4137811602745e480d7004e0a6c067808d05e204347ca820501bf111c86a40d7813a022c48780270536033c04680b105e2043406b90bd20363e240be946715f2214c83e85c7124a06a4a4890be81af009c14d80cf011a02c4178809d021a2eeca6883f9204e3db445595110ff2404c31d81a90acd033e06f808c8117023406f808d013a1794013808b0042035cb2d9571019e04dc1a383a5068620049c1862b0786057423e872b15a904de04e8021107e009c14d83470105033e01080b1026e552406741378042009cb5a809d293602c482a813d13f210c4094c1370569023601080010252033c013809d2936303c09480cf013a04f404685e5004227e4218809d004e526c09bc62b06a9023609480cf004227e4219813d2bd603fc6a892cd004e023404e89b90bca17bc2cb4129813a008412987e91e265c342c68577004e023409b83ab0416269c25d87cd086e03f42cd809d004208043e189ad0f1a25ac0944137804e022c14d809d06ae1fa412980212e1a17949c1808308c2513c9028c18810713bc0418e35204e04dc80e42c786965282160c76f0ef60f12152caad09222eaa14acc05255e2fc213cc2e90afe0f1212fc201012e192412f42778402097e00181751be9096ea10875a84a31c6c7ec424bac2e13842768ff8849305d43ae423b89da17f45e994c08473181c11c8420846305d436f41eb8b6e00020f0cb3d15422d4c5a4856f126505e69d0814682eb0c64346817502f1073e100800312e50736100833c82eb1924367874f0842009c22f87c30c921b3c33e81af09120804001810112f212cc36c97af02e906be22c800082fb33f41358db900763e9a0bac68d0cfa1a2c0ba83c50eee0804001909508c505d63e287b90f861a3433e86870402000c5528367134225e4259806d06ca1b620abc489057a055c4b7415586e25042041c721217a42cc30980010c5a406c2b48639122e24743fa880f02aa3cfc15e805b1d4e00d4603848f0105055685090bd2166184c0aa8fd30bca01949d790a1004e526c85e862d2166184c2b48639123e21640aa8fd3203605d47c48d6919a242fc0d48d4a82eb034c3e641598aae54fa0aac15f09de4d0c80d414f8c0e59bc210412d8046004c76c412b88a60002094c99508cd03ee56c8ab906ea2a8207bc1b70429034617c884c81731eec294898e816b02d47a98f1f09d63d4205acfe1102102c601080008137037c028c021026100f654b87828043008401e81ae80430efc010403d80420efc01e80f701a20084028815901621ca431783a91a5a09f405c82bf0136129c05a96970912080407d8129093e16442c18cdd263612d434e80b31972338459f8b97249a338a094c27d017216442c18a6881f70afc04d84a72d2e008424496ed039a330c95f889b0b06223c97682c681a300840ac8d2d094e034207bc02102b234b425390ab01a31644283403d80421e04229803d01ee034438f90b11e7a428496a84e70f8d034607b802104fa02e4010827d25760344317805081a315040108d2d0136129c05a969701a20e8a07bc02104fa4aec04d84a7016a5a5c244820102b202e402883a9215618bc07b8c4d02aa19fa07bc4a70912421471282032dda0b0463840d1894e122410092af0d4607341b8852518d502e64d2837e816b0ed401040518042056472340218042122495780f707620e9465b80f70762337c04d84a701ee0ec4b4b802109120da45ca402181ee0ec42538cdb0042129c602849f025603ec14a889b23d60dd42538d0501f6026c2539697007a122434e81e10c5e014463d8ea104ea49c2028c0f70136129c1d281cf1d0a)) (q (ReplayFast.packedGroup 6 0x3dc9fc8bd881674fe408f82010136003403e854101ba02c409a80b30ff61d7c06b94b1131a5bbc120831b0659035e04d800d023e080405987fb026a1e0403e8751130e0654010810d11ae173c0e482a713820f141c98a7d03da0a4c5088bda816704d43c0800d004202cc06b96c5026102ce34b81350f02047c10085430136003403e874f0c5e150406e80b1004252c44c696ef1f92090499b92450fb60c2c07e889f2b26221c78c81ad12ae057c0598d3b0692154c19283590cde4a8209ac09b001a01f408f8749026a09f44a541358136003403e854101ba04d206bc11f0136003403e8201130e043430385ed01fe06543a780210f8a1adcbb38131042e428479e905d1422329c4d580d6832b026c006807d023e08043d28930831b551432f87b4831302c410096788243428480d82a91e7d047e010800d026215a458180dd0ad230142b48201180e047c5bd80bb0136003403e85410fba04849fd8bff0afa300a090c7dd20e6585208fc0210c31043610083852cb2043206ec021001a04c401082530136003405d84650b1603742bb83df023e385207bc00d004227d204bc74f138502061e480f680c705d412d40498b6e018c0248045008e0044006809707be000c090864107b2191c3a2849b0b1a48ac04083e5096e15c4290877b06120f12040c00d012e1d141ec8641000616241aa800d1522197c18491530aee063440280811b35048682a849b0fd21bd42dd800d0b1a018c00887e91522564400184410aee11640c682710b325a241658a470eb6486c1ea857b032a44ac18b82e10465018e00680910b761694031809700ca019c50383df1522564400185e5024219041ec858b0aee126c2c6845b03aa28fc46184b706aa197c8a981891705070e569848f193106a62ec841b02c506660068003225657ac0b14197859e4e0c15a4193801a4eba0c1c64f115222b445a8925085646142ad952082fb044402a416b890e1e220a9c6bd00a9050e3908c06822b0efc08a413d8372332a08ac45b0e4208040018649004e045435691590ff50456100859529da1924013846125ba040207cc001094a05ac0a18111000202c4674854101f22fc456c8cdb02a62cf42ca807f19be1f64a89811481f31fbc126816b0d7602c409e80f9158e2e0c62589d713a6108c1ce8c3481f304f40b58111016233a42a0800101f22ea455682a30fb2544c24e8ba281f304f4058817d15c603e41ce8ad682fb04440b5813d02e602c404b8001018609745a8807f0e8d05ce0588ab916f6301412e8bc2827b04440be813d076a2d5209ec16b000205cc09e8c4e82e702c40008111012e0ed45d68ae708b6030cbe5416b876205ac0888739028605d40588bf115b2336c0a98b3d0dc205cc2ca807f0956507466f8c710a821f64077930e82d7060c0c983b702862cf40a1818303260edc0588ad9025e336c0888bf100fe165466f87d902d65f5408d416b81622b640888bf100fe0844077931d02d631c20c9c1830286044400080b103262fc456c8cdb167a01fc2ca8cdf0fb2127466984152a25064e1d9818382a60ec400080b103262b1c0c18b828327116c0ba899c8307000422d81110162060c4b293528307044405880971e7905f61da8c0882a702c40a1815315b204445f88001167a01fc0be9209022905f60a18b9519b6000440f89072ae604f466f416b8a820c720a1d2af000202c40a192af0222097c1bd8c0516a205761ba926082871294571413d864e01e2097c23f1679045624e8cd28223097c0b540c182ea272a02ac055027a2eaa02ac11103ae015406040758a8a49ba02ac1151a4e2eac03a8b530fb60154058830515c901d6088858d189a04441d88cdd022a349c5a9800f1a2201d42bb812e827b163408841158b160446691800f1a222d4c2a481111a4604541da8d26822b2d4c0078d11022a2eac0b38243046a240c41e924f073a331208ac3b3001e34445a985490223491466e40c187be337204dc00d0135003e2be8d1f0b22349c5a9800f19ba164c08a400fa7f216246918ae5048e164469387d90afa347c2c98bab0372003c66e8c9d2fde0c8c05e9325010e4abc32785f7091a46a48b78428801f15f468f8593175606e409e85891a462b942c88d2700022b7c0078c4d10da5e2c6db883b0a8223dc90996d1083e12bc2418c7d0aca05fc28f94031a31003e2c485911a4e2b9409e85931756000456f857d1a3e06e469182470fb2136417880c118fa003c1e680ef0222484cb688425083236dc0f285f70dd2050c28f91a911ca12fa088c24711fa23dc42184f51202077443f819916a503061cf84832516331420f82bf0385003e2c88d2715ca04f42c98bab0002044406080bd05e21624691848d048e31f4007887f16a61624691854706563462007c3cd0afa347c2c98bab0372162469185911a4e1f6452f8a631202240c8f588f70a06244c90996d10286003c0c18b52801f0aec007942d119634a421486a1062504f62c48d2315ca091c2be8d1f0b22349c52f8a6309124cc42c98903121a2eac41e88a503725e2c2119575189a33141cf8cdc822b045403a8d06825f2eac68f81b916a604bc47e8843144904be5d58d1f2da212bc3b18d070b1234442638d19046e06e4512883d0aaa32548ca940315ca32840bf80f10796153208acbab046e06e43ed80552aea) (q (ReplayFast.packedGroup 6 0x6bc0b98175089a055a0efc05501ae124468741738eb2000c3d2845f02ea02fcbb5813f291a523c7ec855306a2062a0a6c1750d2a593c6d340c982e6302205fc175028e000c3d2845905ba1a543049601049500a60148c7b1a3a330c4fd8c4a815f30e463880d31c56336a02bcaa301a5000e22c817500061a440138001042205d424a940a800705d40a386830d22000c15a828f057a1164226848315265cdc23f8ecf2941000e22c800280574464057400382ea1a0c0c486e507b2190434881470536000c178845f22320c1c02b802b056604fc1a4962d1fb202be0578cf0805705d40a3830325160c1c22f86410d221a0c3d3802b017e0a24190843305c102fe0ba81472516259c07d8ab3003a11340a540afa8961c3c92e901a80071164001402b815e19ea001c00103be05d40018603017e053422f8641035a0dac14d82f100aa5ffc01584911c4a1a3c86197e5008e1ff406441df82ea0004174845f000605341ec829b05e25becbff81a703bb4a1430e414d8c0605d43b3802708b204a60008a110421000e00181af004e05d4a05821080070af43ac860902ea116400080fd0d0605340a0829b20aa1d64178953f000614ec06440fb8d6e5a1a015c02b06d603ea015c02b025209f432083d929420acc002810d059e019c1b581ad0326130c1d281dd250e077a094c1290606105a094c12902ea051a015c1f30c0605d447c8767070a051cc098229005507ce39c86030c82555413e81e303e6106a13ec3d902ea051c45c84590497113423f41f3a32a1a0cb1641298d6e042409441e78022142a049cb4d0496157a026c175170215c4184400581260ac400293a10c92181ca208237052e013408680610c82058c2f087330e2e18dc0f38449087e20a4242827d1d2a095c00041e7800a114c165416381ba047c0b14177879a03bc27a4023809e3ffc01183f0815b2d54604807f016d012e32485d528ee04043a4875102ee012c28482d08097012c310864903e6079c03684bd015a23cc1f842d18c92207416841778c861d443a486490baa51dc08084670cba04d436f81771b1d07de310834123425e44ae58a7303ed0bde18b8ecc80871c040218498803f13bc80d801f20f9070e2f390be801b00340e14137801a0f42094c00d026d000e0018128854b00341524141801a0502174c00d157d062e006818a801700340054179801a05e207dc00d01f5055e006815683c300340f042e180061d0216ec00306e5042e006810a85a700341f64117801a045a015c00d000600aa165c00d07c50a4600682908577000c1f441258006049215cc00d0d910a9e006891a827f003409f42a3801a0cea0a3c00d028d0a4e0018634851f000c607428d801a2582116c003045909f6001831e84f7000c2da4171801a05c2138c003051909b60068daa84cf00349c8426580060ff2131c00d0ccd063e006818e8267000c0994181801a060212ec00d09950826001820884b7000c38e4257801a333a0d8c00d0361094e00687ac848700345fd423d801a26220fcc00d03f108de006873a846b00346644233801a1b82117c00d152108ae0018ac28443000c55d4217801a2c1210ac00d117d040e0018102842300344b7420b800633ca102c00d0a01080600687f683eb00342d141ef801a16020f6c00d03dd0796006886083bf003452041dd800625ea0eac00d1325072600184b2836b000c1aa41b380060e020d6c003239d065600693528313000c6d2415b800623720a6c003225504d6001909482630034b5e411f80064012086c00d2b2103fe001900081fb003456f40f7801a12b2074c00d04ad02460068090805b000c01640dd800617aa06cc00d1581035e0068ae081a7003456c40b7801a2b9a059c00d157102c60068aa0813700345694069801a2b1a028c00d159d00a60068ae2804b003456d4021801a2b42001c00d0005007e17a84790ffd005e9928c02801b034c05993f900a2026c06e80b1001a008426693752d2e01a4132826304ce5bc451a80970692057c25d80170aa60fd421d80e92fbe1f541e2888913f20e6c8ad841f036a088496c88a3280602ec4208899095e06cc2ae89a8802f01a4133800d01665bc404d8263012e0d249fc80dd016200a400f802504ca005c0698051099a4dd401085df11ae1f1445c8977029a0e6a034c0b327f202c406980dd00a21334006802100d21f2439b87330e6a27e441980d680d3003405993f90162034c06e8051099a4dd401080fd00d24a2c3db93d90d6e120c08282bd02620fbc05b82850842036467985c480d302cc9fc80b101a6037402884cd01fa0d04006937501fe026c01080690c8e190411780f7078a043410b8a1c821b48d465381f481fb00349ba80d301664fe404d80fd003a043403486470c820a6411780972be9043604d802125162a1c4f8848281fb02cc08680fd050a1eda07ec00d26ea034c05993f9013601a43238641045e0f1407e85e1066e27da07ec021200a259c07e410d801a008414740fd81660034010815b01af10c406b40698166003415c94a100d103de0108201164e1f444fc40d38166003401081310e72555406c80d30641035e6d282b880a3014485080b305363bba059c0b30402037405880d7296206241ba93f92ddd035e01080d713da0034227813081af02cc04d800d00fa047c1008749130e) (ReplayFast.packedGroup 6 0x1be3f3897c8037044413b804b003a097c031808925ba006c0b5917d00fa1d3c321863f009a00640ba839d00de0d04173815b03a61564137915309b2114c0ca8aaf0a620d747944089822201f43a4874f0c8618fc1da87e70d5a4f8c3fd824d0436056c8bf86272e56165a031c3b10039013612f87e7009a3af436e8089020205d403181e708f5013602680898fce0a5cbd1404d80320404044804d012d02263f3811101120a5c39f401d8fce007414981cf003b041400e806d8222012c368800103de1ab43e285130c8601bc508401d803a04a42298114803b144c3f3801d0202114c118401d8c7e0994321842102b604d400e804b01c2165c03697d881c318fc321842102b604443a482650392039c4f1816b0fce0924244804b0b2603a407c80e081cf18fc321842102b60074088866301ce074c0a18593058200640ba83088287012c2ac41358a26190c31f87e702221bec09a814302be1084080815b0cc613c433880e704d234aa0afc1430253144c08085130fce044403e831d0252122a0a1c7e70df604d422988d082530064026401d8c8618fc08287e724560744bd1801d0e6e0f840ad81290df6149c26a814309fe1d5a0a1c513020104a6bd1851306060402082c7e7052d012e3f682970252155408885890b1a12942c587ed003205d422a874f00960f7c1a484d311a20924082813528ca0cdc0098e95078904a625285772f3a04440138589028600042c6858b02de115409481d102be05dc57880b116922cf45aa8b4f1b620c8c089846b1ea905de2bb979d0b1a162c0bb80d319be335c5ca8cd900fe0ca20bbc3752155050e2c6858b02221504bce85890aee050c0b7cbf116062dec5ff8c090732300a0a1c4a50fda050c118415f969633541ba8d0b169633545d280d719fe061c94c83c703b1050e2a08455025218fc2bb8111004e162435381810286519420480150f36134427584df036a43a20a1c4a5003204440ba8d83003605ba094c4a50fda19e410c85770b1200640ba8a0714fe48acbb480110036048c6c1411d81da046a00cc25f003104563f382308033116c3f382310032190c08887c50d5a01bc4de41059fb2060206dc15f2156083c0cf809481370bc400682fd0a82000c0b68b6701b605d402a86f3000619a40f0809b01a6334c09783bb0b1a080204dc371013624cc64c40db82ea0154001811d0b1a04dc10a8235042e255c0f0400d85e209c4001875905c2003424d8118801b062c17880030eb2180c2c681b10fa20b443f486fd02ea18bc22c8001026e085402a81e1001a0dc45f24095812a4282057cc4d1886123c03440959e7a114c0008027012a001485686bd02f902860028140812b117c8574079857a502c0a1402985e2521a007d1ff1206244c41e8901111e243424887d9079250b4a0a81b7254e1d9444b80bd0f0a1bac13081770a0603b40504007800e15041da83bf0052150400782651951003e1da83bf0fc61f140078bc300521ab4355813900020c9c03c80da801f0efc34b87c90b2a2e0c1da9697039a12e462682570c5e5624b848c3e800f003c1df83a90006001c4f08095015e454c060d53302f259ea057c3bf0b2a1c7c15c84610b065c743388fd8812b003c26c80070e3e0aec2108094800f000c3f180af0b2a0ed407483bf075215043f1800700f203043b8975d042237da060c14702f2457457d4007877e051c26c855907521c7c0038179273e2bec4a281f7100d001e3f183bf076a160c0a3859501d20ea400380c10c42265a060c027000604a422d9152815f030408a400f8006003c0578105022b04541df83a9076a165413b874904f2454a082c00f0fc603063568265055902be00786bb01820efc38f87810006009c0ca8f4b0b823d22007c595076a0efc1d485410b06003c0ef402984ae38a2007c1470aa604142a08311001e00a4b7680ae8623051c082854100aa00a4922805683bf34446878311004a077cb76402597324adc012431184ae2fa2060c54101820efc4f08257076a16445f440c18e3e03041da85950b222e946888d0f256e343c9228024861f162c07b419b8336464a182d35f180d0606013818086071cfc1ed42fd82ea24c2097c245025d02e63e480b885c305d4593424b8ba2092a112c17504490b760ba950685a305d4b9742cf82ea593a156c17524c50a5e0ba918a852705d436d428f82ea2cba144c1750f1909f60ba85e284e305d4bb5426f82ea4f4208ec11d2061092e2f0829283f71d2c13840a7855a029a082c10515f507ce08b8c3c835f07ec15c418b87be000a0b9c491300a5e020abcf6d204e406c4b1901c81ff05d43c680ff096d05360ba860904dd041e03e83d909f102fe012849119d5000e00181750f4a5dac05f8931164e2cbc1048c5d0cb6051c0ab81af0912095c301814d04521f44bab940305d205cc23281070b0a556c921822f06f9041e00181750f4a5dac05f8931164e2cbc1048c5d0cb6051c0ab81af0912095c301814d04521f44bab940305d205cc22f836b020e062c30b973482e7117c0ba86030c960a6c23284fd0e5e5fb40d082f282af1e940018175017e31740a38b2f0c06116414940bf817e05cc0338193000605d43d281570c12593c3c6872d2a0e1164232800104ae5fb4179980703420ba20b9c0030f4a05d40ab86092c9e1e3439684f882af)))) (q (q (ReplayFast.packedGroup 6 0xda0bac1db175905c605b8055218655a413a978318fd05be66f8b55016e01540b781c50de630240b88073034e06ac0bd8c7e82e301543ee80b7092216ac0b883eb2a2605cc68480ef147631fa0b8c0b700aa430cab48275034631fa0b7c0b700aa12448ba8cde82d721040db84450101057e05b92b700a9054e31782750569053e01380ad1e79053607c80d9092230a2019c2bd002e007400081010d7a00cc8134017a8160af400b808d88be000c1ef808d1ba1005e15e940b0d26000c1ef866917e202cc6048577048a005a046c0030f4a053404641478002037c01b8003003a1d3c23083491e4e0e2c2ce414386fa010208bc117175102be02980548033006405740c18032030209cc019061d04de00c8304826b00640f940578032015a094c019026d045e00c82a480ab006402a41158032053a005c0190015044e00c81788223006408b410b80323442082c0190521040600c8c0681fb006415140f98032313207bc019051903ce00c817081cf006432a40e180322ef206fc01904ad035e00c821c81ab00643b340d180320842058c019070902a600c8542814f00640f2409780320752044c01914f1021600c954280fb0064baf407980325992037c01901f9008600c802080db0064641406b80322e2a031c01913fd017600c89fc80b3276c80e404d86fa2c0a025c14100960164026805d08c23e5202ec453000234e406f40598032502c15e8c070256117c029c6bd0039012e00c84530002012c813404d88be0072025c45f02a60072016c05d0059011e00c80f68083006417440378032051a011c00128ee00fc3a78041009a011c011901b1e5200dc80982cd009600748fe88a9116a1424227901f01aa11b405492490616089c0c18469203a16e408583b8809b06bc020404b85e206ba023c267008300fc00e800128ee1d3c60980291eda3ca4815901b0226253c45488b308ce1fd440c8509129a035c80984e120460544035875312d2407428d84692f6500fe001803f003251dc01d80550006155c1ef86690e9e0bc402783bf0b1a3b8c21a881d03620e9419082030de62f643eb82b30c820a649ec82c3048500fe2c582fc8077006430180032cb20f4c2938a7e80470bc4501813f004500ce00080790d7a3332014c0290066007401d803f14063d2ca3b90f304aa04aa01fd44d00321d3ca0582bd180e007401f800103e20e3201fc01d0e9e502c01f88691e7d00fe00e874f281600cc434801d1ad221443fc8853124a213c45a850f0bf600fc85a864f05c630cc33b81d70ab61e04ac2403f8e9e42f4850885b191242cc23a905f068a0164640834d213500ee0198579003a17ec78a8f990e9e2de48a68857116253ec4a78f888067007417c803316f200ec8a794fb101500ee00c8033003a0be45bc8579031e301c337853506822a2a019c74f28ee008c8a740298052111c01140298052000401194770a12007403c86bd1f2a00cc86a402988a6008e0118f3f0a1200740148f89006642d4220801d00463cfc0148f891e7e000409081f0805300d400e85f708b607f42278001057242d4178864f04e616b442788b504ce0d0483e9249091e11ac83f90b30786417a011c02303fa00a415c4023803a3ecc011403381a234e40f54023803a3c5471a948705524fd200ec0231e92007409f80231e9243b401990bf007608dc866403b80463d248768033217e0014878902908c23e5c01d8dc7215d00ce0118f49003a00cc87a803f09b6439c37b8151008e556c17d403f803242bc01990f52052008c7a4803f0c0a2f3414e81bb20d500fe81490f1280a55f2019c4e72052008c7a48af32631008e01990f1205200d401194ab20d5008e01990af205200d487880231b8e4332011c02321da01cc01982bd007e3e5ca04801d22ba361c0fc93830aaa37da011c07300660af48579029053e00d4878801d0a82292452284f920d64334038915d01e6415439c8022807f00cc03994090082112c86b8457000240a487890af057a00fc17891b50556213c83587f513da1144bd190cc807f00fc0d7801c807f00cc0399409007e070c17884f8807f0074019944d0eb100ce8578033217e125c8144033885a007600e90ed1fbe006c7a490af033a40a41548033007e43c415e8a83014e2154866888b22ba0d2c1bc403f80363d241548fdf033a1d3c87a941f010a1394029805b21ce51548664033a0523d2483584a112520bc414f80971b65007600d8fdf1e9242bc00e90bf0f5240a200ec01d219a006c7ef8f49215e067401990f1055e0af4581403380323f7c00d8f49033a2ef414d902900661364392808521e900ce058801b1e925dfc22988a6803b3f7c00d8f49215e0674019805b2052531415491ed0b8616fc2f68db30c4642fc28e880921ce1fd427f840d0a365454701401b9fbe009c00d90ed003a43c401f8237219a184c857804b205100fe7ef801b21da42fc013829b299e40a200ec29b000a40a4a6790be8037006c002801c8037009c14d8fdf21e240a401f94b70282006a025c03f268501068148e35217d007600d88b310b23f7c814801d0e9e43d457982c8803b40a47ef90f1150642ba00dd0bf1fbe01048cd90f50e9e43c46df83f880330074026825f04ee018c00d806f00321aac0364019822201f408084530002012c00c8175047212140f781bf0271) (q (ReplayFast.packedGroup 6 0x2245f8803f0b62034c8eb8901119a11cc01c807d19a631c407993d880732fc405d807d007a5a5c06980890b6224044668473007e475c01c809f135e334c9d08c70813f2fc405d807d007a5a5c06980890b622404466847300f600fc8eb88f719a62e5463896d1095e14dc9d0407b82be02ea01cc0d3007e02ec044807d007a5a5c2d88907103e2fc401c8ba119de01ec5a34039807201fe05a8cd8807300f45ca80bb011201f401e96970b62240447b921307ce034c03f810b169628f401c840a80ff02ec044807d007a5a5c2d880d3007e241c40f8bf1167a01ee03f830d05b604da01fc07d00ad00f603e805703ae02d405d808917e2002c0698055146628dc0978c3902be3364bc087631202241c8eb888f11ee207c638803f0002011c23486b70212027c01e866b017a01ec2b0927f022605dc97a841f123225fc15f8cb711960d2c1c488831b9102f606980bd00a901ee10681c1037a05cc03d8814807b2fc403e805700aa034c05d9781120e24b405f804708d2002c61c80e5025e000c94b803d0d321a6c0608a371466164c220845319aa448c3848803123103062298fa8817f18c433686c6813f034c02a9781120e24b404f85f30bf21b1a04fc0d300aa1d8c09781d7013e02f604c8df2813f542404f80a30ac102d65f880b5017a16145ca40bd81a602ec05e857d19a902f602a830d167902ee66d807d80fa2fc405ac0d3013301fc59e407d80fa16345ca407d80aa162466a858b00ea1f5c03e8027167a15dc05e8cd919ae1d8c0dc80990e0e109a04cc55507e602d404c853f0162374a03ec02700aa02fc05d821b0182000422f838d01c201f42428128818316ec05d40bf804e3cfa05dc02701765c342298f3e817b162c03a85770b1a33641948b948177162c03a85770b12163466c8cd5172a1d8c2aa8b3d04fe335a007c1b70fae124400740b98b22295a05bc11717bd02b615d866302b6278a04ec42f00dd026e3628c4a803f1facb00801e80830104957408d849e31da03bc6ed10d5003e00781612495014e34f8879126e256c0a986ca801f47fc481883d048e003c0b2924e807319ac33691ff1206244c41e890111ee2334a9c953b0ec65b44909803902c202f490c88bb0dd224ec45a88df10961fcc74d84bf080a11ca01fc077023900960f49212803f2a3c3df400d8002014c85e400b807e007c005845d011a019c098400b8016007c012800d05e2000c1ef803f027e043404e849b0a2e026a04ec01f00160094006803f05e20bf4001809d011b007c0058025001a0bc422f813f004e0a6c17e8082807f002c00f8025001a0bc417e8569057a0232012c00b05e2007c30482cf007e0bc400f800b051e03fc012823d020d00fe17882890e59009601f802527e609f4bf6403f801600fa053ceab21690096012854100160bc400f828f04e20cfc0068209056a1824083806505ba064c17940258a82002c1788025003e000c22f800d0c120b746a5858d09d21624153403f801a007a012c01f0a820bc422f833f1f120a6c2748688803f007400580750cde0152005c5910b16002c09c859500160ed4244871f003e042c68792af0049007e00584530b2a007c21a881d05e2116c3d2879d0f2a0ea48a98ea9229e0d3c06084e70426106c4a5852d27e5007e0058453000e5cd2005c03f08c20bc42ca859104da08142c580010f4a007400f81f500163edc17a87a30f3a0ea47e68fd92e6a02e40c6401f807e02ec2c185910b1600043d2801d0b2a007c053810b0d7e0ed41d480bf198204f4162401f807e118417885950b2209b43d280ad003a1e0417887a3075257142ce801f09da0a82056c01d05e23edc17a83a90b3a3f3201fc58b0f4a454c00082f1075216740374017827e00fc00b4081a82a493c19296c080eb2d540af8d2507be020403a80b700aa337c0e286f318120e9c1978bad2fca4b0413a8283113631fc8f59782810301d405b823f02be349402a8cc7015a2eb40b78cdf038a1bcc9608c090e72227c451889b2cae20d48f58d1302e2059c68d81870a8a05acb7b407582be34941ef815f1a4a02042c68074810302dc02a8cdf1502226c8f588a3029e08fc1de83a5175a331c0618c7f01de0c540408275030a061c65190c31a35030e1d28cc7016e0154540889b111e227c44388a3047e05e423880811a124e8435b8a3b04ea1b3465187af06b501d65d680b700aa337c54088a31082226c03a8541047e29ac5338c4f067e030c7658d0902f605e40bf820d01d603b40ba819f01b605940b083f7012905fe02a87df078e02dc9208503091206e4241842f1a4105ee5d680b7189e030c03a8541067e015466f8a81113647ac63f80ef062a3e1c13a8263056502b60af858d1a4901d605b823f00aa01d40568cc702f6337c3ef8a811c92227c68d883510ca583c651417b815a0e7466340ad80ea02dc11f815f1a4a0154855809502de337c3ef8a811bb639244518d1b11321544689857709c6587c6904075815a01d466f815f1a4a02dc02a83b1189e0e7466389fb0aee348203ac0b700aa2a0444f8835047e057c69290ab0aaa155c68d8d1302f601d2056c05502de337c3ef8c7f015a057c6928179215617742ab8d1302f7059c2c68bac82f305fc0c281871946346c3a180cc82df057c1ef8d2482bf05bc1d983b1175a057c6274177a516) (ReplayFast.packedGroup 6 0x1432080090fd2004c02487450e9e06d4389865d0232567c32940138012004c24d80f70026122400482e5069208bc005800509a6024c70b90a10b6e1fa445c97df142e1bf4b5f803880272bcc003800905ca065c1a487e90c8e00140008589002608b4339824b046a042a009caf3000e002417285890b1608bc32080050e92004c17e81ad060e1b9409d800b04a200aa009c00100121fa45798007021a08bc320800b05620014009801900422df46c1804506022a52010c3a50692001406b80450d1e0084b5f401395e6001c1a4800905ca16340cb83df0b16043411782b12742092c0c48333066e017c1e28fe70612113c0a5400995e6001c086822f00160ac4002800300120044000806f01be4e841d883bd074a03a4009802906120114098810300ce5c8c2d240138016037c03780031172004c218809d1fce00b41154011800e0d24001810d045e191c3208005008e0044048810300ce058c2f087330e063fc401788b90ffa4a1c1d6850708dd00be02380030ea2116c02840118562011c1a48003002200bc022804d0ea201442f086af026609ec18487bf096202e40c8405188d2191c320800b000a0624b16867508ee1202026d3a10692191c320800b000a01340c4962d0dca4a1c015404dafbe22e41a480031f62573402f9813218600fe11481a88013000c5798007045e190400580050e8a1d3c3a58725036a1c4c32e80130002011c0d98fb1001203f40928131005e03d4184885705ae395440b81d71dbe3e4a009c003091201bc06f8467066a06cc0718220800f004c1ef80d1007e001c06483b1002500fe0058bc3076e004e01f858d007e2c0c0038075004a2dec2c4824117fe004c0e5403f980a040405984910529001e2c583bf000e0cfa010c0790f7d005624897811212014a007c00f07be00fa007cc7b002a003c02b804d074a0082026c015001e0efc02b400f873a003a01fc01518e100860058020802b005402692ff00a1005600a858d18f5005600a8c7a807b1d9402e4015807a002c5918015184e0e9463681b70b12023200ac04d007a002c5c183a5002900f603a858b18f500c61b88155110a2a0200acc6d007e002c00a800100a2123c2bb8c7900620ef45c340318eca3b048b98322802b01442448c6d0eca1f6c00582451b0a228c44d88a11042233c447892d007a1a744998ecb098a005490484730ac627bc4f9866b014600c402d861300c62d7440a8383028a0e1a031c66d0eca02ac03b8ec0807b126c63a402180ea00f45e5802102fa003cb518c6d0eca014424892ff170a55cc4808903111e20f4489805d81021c1c90c4021877a16ac007814d255e015a007c00f00160ec4588400f801e0ed400583b11855003e00583b3001e0ec45c1400f98da0f7c010800f076230a2007c3b11392271c00780d88043008402e806300da002c07c83b700d6108c01e8bcb092205f2038d781120620f49b1830d021e066a02bc00b1849013601e817d179500f614d803f076200f201fc00b184d00f6028802517962c8c013815c802b1a744644013aaea228c44c88410ec6021cbfa84e52715001600a8013085a00141598a11009900ee1a48325077a0e940454033834e12a200ac01508c21d3c009842d000a0d241598a1101c2045422f838f0612114c2b5810500010056009800500160acc10f4013885a00549c1803308a615540a38607002a00cc4d7916b0026114c01d842d0e9e0d2423080d50c42015c74580ad10561082019c015270600cc172842d000a050c0954033802a4e0cbd1860701aa18cc0f191950df213fc08f9725024a12da00ac4530c0e0354005842d002a1d3c1a48033007e00f402bc46108be0c2201fc0010c0e035400a842d0e9e0d2401984610ea2002c22f83090496037c0c4858b07be048c2c68675002234ec07d40338e9e18841c5856b015a021421040158c420054019857103f611fc000860701aa0f64005801908c20c22019c60701aa00541ec842d000a002c01f81b3006500fe1be8b188067039c392977e802b002c00a803327b200f600c800080670014216860701aa005401988b90c42002c4b38019040e2c62019c34900160d841af94190502527a00ac8b9085a0d24002860701aa00541c883610002506422f806f079e55941258e94802b22e421683490c420004418806f08be025c09187e92efe00543784029a6725a7c2104023878601c431581e305ee0a6200bc13f006600f42db8023002e502c0144033807a16dc0008017015d00a6813802908c200ca01ec003004604fc01b8469007a0af4000940b01a100f609f801d08b611042298029203e3ca480d86651ed9008ea3b874f027e00f40118003006e116c220801d08d200a488c8149203e406c7b68e051d5500f62db813f004500e60e38134804b009401c93710175009601c807d074602ec0698247007a022403e8bf1004a094c2d98907103e091c04c920919a500960698bf10132034c03e80570176091c01e80890b66241c40f811b01de240447b84690b2615f401c854102be336402a8c710516009435b8001095e104c29b8453025a1c941058518807300e401ec3bf001630e201cc07f00aa034c01f80bb011201f401e96970b62241c40f890111ee2fc48eb807b0072100c04f8025972a31c40128cd2813f03c4be68b3c807301f401e96970176))) (q (ReplayFast.packedGroup 6 0x2400d82b50006011413a800b01f20d5c00c401b8012150400580df1b96002400180450051000e15a829b00360d5c9c182bd0142000a00dc0c5057a002400580df0a8201cc0284019987201a458c8c2f0062311a007c041001d003601780390056008400c823b00590026004800d003602c4054860501ba0bfc003401b8012007a006c00d002e1d640108009000a00e400b803309ce00ac1d88025000e2f640c0837505b2006a006c0090762009400382f100560dd4006400980460d1c01180170066007400280390042139c00483b119aa008c00b8033009e00ac5a581a706e200b464d80910e725552004c023003a001401c84d90e4a008488c80a500421ba427e8008804700740028039005600bc011803309d206845a5802b005e008c01981a1077e0ec4392803a804700bc1df801d000a00e401583b1053615043a783bd00420d241d296a523361ba44598009111a51e41a583770ce215dc01e401d8046007421e953f08020af2011c29b057a008c001c23d0005008e00e87590e320ad421e834300450076025803f002e00bc14d80390c5a13bc9bc93a72b4a172430988a9003a006446f93831002146c0478008807b5a5c02a8075016e4afc92288a3113622746618841111e244c01e401f8ad2001a007c01f001d014e0bb800e8007000c0ab405186160b4a026c30b07a9012651d800e808f03340074045abf2003a021c00327310106ab7800e807f000c81340398006406a01ac0031f8900ce0019024805f000c7db402d80063ca2015c00320310086001902a803b000c803401980064072009c6b7001d002681180038012000ca0580050031000e0038009057a00140098003068e0082001c009057a001400580030536010c00e40218016000c14d800903b90076135885711620072009c013002e384200ec0091bfa3cfa001c02b003a0084001858b0c06089400280350536002c01f826a8057004c00e802107b2005c1a4401d803a0104185800b006600ac017802d04ce0112016c03505365c7c42b880f005600b40198039109e22d400482b300160a6c71a80692f462bbc23480010882011a01cc00b006a0a6c01c4041806600ac00482b3053600d4b8f88551116215c407800b00720b1c0204047814e3e22022c29b1c6a00d4b8f884f22f617ec6ec97ff20fa308c340402d805a0c0401982f1005600d414d971f007f215c407803e8083376406397fe807f002415980350536004c1e180399bb25ffc9818058805b00cc1de83b1005e0d1c178802b00120acc0278309005a0a1418b82d5151a082c0a8840701d20a6c71a803903e216ec0004039872a31447d281a7169500b618483a5296a003c15f803305e200ac01a829b2e3e215c407884f116a38d47c481f121765ffc981802d216900ce00b802f806a0a6c004801306920acc005826b10ae203c017803f006600aca6380391c6a4484020912e806700cc4e7403f80260d2400482b3005e00fc022802b0bf600d414d800b04d6215c458880f298e4e9c010804121650116019819d215501060099383234218ca01fc29b001653440158fd28073002416f402f8012004c0ff8348805b32c4755401380260014025402b800a0082014c00b0349008600482bc803f107439c81331669004e1a083430025006e59e804116a10066005948700120482009c0190026002c8508fd3033a003200cc00b290d004e0048f3e801b2c641d883bf0075002600980a1001a002c004801703260974033828100162bccb7d400d801a004e00481930b1a162440e400d8012064c033806100ca097400b800d008e4e8400183bd076206cc07483ad074a1b04184400d95e600240c9800700060ef440e806700c2019400b800100de004c242824b001a1f243de861b04b5004e08682370596092c2258126801b015471a800c8013004c0048140802708bc00c801300120d5c005815906a6006c02483df169a05b45798073286a2c6c61e8c3106e2025200cc01300360024117804906920e9400c401b95e600240098357000e065c0414019ac021fa40b687be802700240a08009018a004c579800b00120db442b88170036179400382872bf208f401b81770032042435b810d2f3e0e7417685d10fd606641f0401982ee01cc01b84690276002c001801909b21c944f881688027006c00980090016000c00e80df056e002c3c08af300120db44298925000640f433b864d021a0bac2208c628027002411e80130036002c06f80730e4a3954169401395e6002c004801b01be0004039822f021a179400380470276003c001872f00260e9c17383490c1e002c4d696011f622edc7ec801f0ee61ba429840138692002c00980f91a7619fc1d781ec8037002411e800306120e9408680090bca20ac032814115e6001c629801b0eb20d0c38c82f71e0a0bbc596847d1a5600fc023401b8012000c0a08c5306120e9408685e500ca2bcc003801b0e3238cc17b82ee80370024001814118a60c2408685e502762bcc003801b05060bdc53086e5003f002c7ec802a80372bcc005800906da2154445806504ea04ec1d88003077a5a5c1d28309057e003c7828c1905de19343ea834b00361cbc2d683770d3e033c8ad40199caa03e406f8e1d17d2241433f81ed01125bb40b98df3162e083407580710195004e1ce801e80132bcc003800b0562) (q (ReplayFast.packedGroup 4 0x154001800b0fae0ecc015839d000200143838725068e0444018803502ce006c3cb801e800b002c00187eb04b200a401940018006002c2a083b300560ed41ce80010e0e0022000c00323be086400b8541001e00dc26480070002002c0118017057a0acc0028fd9007226bc0064001801600bc117802500220002007c00309621ce454786c30016004c02a800b008e0054007402782ce010a012c0030fd62a3c1b7402387ae000a009c0230059000e0018007004e009400580231e7a0dd400940278006009a004c009013500e60048134806f0024111403180123952017c00901bd00ae0048b828053002471e402380120652010c00918c9007e0048b14803b0024590401b80122c7a00cc00900d1004e0048b18801f002462540038056002400780030016004c00c81a500121c943a28005001655540198039188a2c6427481a7005e064c016401980121fa400588b92fbe1bf40d24013800618bc0058013001200dc00580490349004e00480df046603e434f931b1089003e007855700061d3c1728017000a00240058c1f1889003e00480030ea21d243a780170a8218bc00580370032003c0298013072e0d2200cc00901be08cc07c869f2b12312a001c02b0012000c005953f003201140d2401980120ad400582bd006601940268e548007) (ReplayFast.packedGroup 1 0x41ef80028003002c00c80550006002c1da800700421f7400e83b30056000400287070e4a04440188026800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36221 : (runProg 6 (evenMask 217) (s36221,get4 s36221 0) p36221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h94 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7162,(R u1 Z3 1)⟩,⟨(R u110 (R u94 Z717 94) 110),Z4368,(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨(R Z1762 u100 100),(R (R Z5271 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2551 49),(R Z6196 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z162,Z3560,(R (R Z7403 u24 24) u88 88),Z162⟩,⟨Z943,Z4672,Z943,Z943⟩,⟨Z2025,Z5484,Z2025,Z2025⟩,⟨(R u102 Z2787 102),(R (R Z6400 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R Z7652 u92 92),(R u79 Z340 79)⟩,⟨(R u94 Z1110 94),(R Z4926 u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2171,(R (R Z5762 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u113 Z2956 113),Z6667,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4034,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1465,Z5072,Z1465,Z1465⟩,⟨(R u110 Z2381 110),(R Z6036 u82 82),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3177,(R Z6934 u92 92),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3397,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z747 79),Z4470,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,Z5309,Z1885,Z1885⟩,⟨(R u113 Z2624 113),(R Z6228 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3617,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u1 Z200 1)⟩,⟨Z974,(R (R (R Z4741 u36 36) u76 76) u100 100),Z974,Z974⟩,⟨Z2065,(R (R Z5614 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u63 Z2821 63),(R Z6476 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z383,Z3810,Z7739,Z383⟩,⟨(R Z1180 u88 88),(R Z4951 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2204,(R (R Z5782 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u124 Z3005 124),Z6741,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z581,Z4146,Z581,Z581⟩,⟨(R u94 Z1529 94),Z5147,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6074,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3221 94),(R Z6976 u92 92),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R Z7257 u82 82),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),Z4538,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z5370,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u124 Z2682 124),Z6319,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z258,Z3661,(R (R Z7530 u24 24) u88 88),Z258⟩,⟨Z1025,Z4784,Z1025,Z1025⟩,⟨Z2110,(R (R Z5667 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2876,Z6559,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z415 1),Z3849,Z7842,(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5006 u76 76),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2242,Z5931,Z2242,Z2242⟩,⟨(R u127 Z3062 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4242,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5197,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2510 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R Z7046 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R (R Z7311 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4578 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5409,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u113 Z2743 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3701,(R (R Z7551 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1064,(R (R Z4861 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2144,Z5726,Z2144,Z2144⟩,⟨(R Z2910 u88 88),Z6608,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z460,Z3931,Z460,Z460⟩,⟨Z1382,(R Z5036 u76 76),Z1382,Z1382⟩,⟨(R Z2319 u46 46),(R Z5982 u92 92),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3126 63),(R Z6884 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4290,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1659,Z5244,Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6159,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3351,(R (R Z7176 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z730 15),(R (R Z4430 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1787 u36 36),(R (R Z5276 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2572 113),(R Z6203 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3582,(R (R Z7409 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z951,Z4694,Z951,Z951⟩,⟨Z2030,Z5591,Z2030,Z2030⟩,⟨Z2792,Z6420,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R Z7661 u92 92),(R u79 Z346 79)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4931 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u110 Z2175 110),(R (R Z5767 u36 36) u100 100),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z2971,Z6683,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z531 15),(R Z4050 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1473,Z5094,Z1473,Z1473⟩,⟨(R u110 (R u102 Z2385 102) 110),(R (R Z6046 u24 24) u88 88),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R (R Z3202 u30 30) u46 46),(R (R Z6949 u24 24) u88 88),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z751 79),Z4492,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),Z5323,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3632,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u1 Z213 1)⟩,⟨Z984,(R Z4748 u76 76),Z984,Z984⟩,⟨(R u102 Z2072 102),Z5635,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2837 127),(R Z6492 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z394,Z3816,Z7754,Z394⟩,⟨(R Z1256 u26 26),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2218,Z5818,Z2218,Z2218⟩,⟨Z3018,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z586,Z4170,Z586,Z586⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5153 u36 36) u100 100),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6083,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z6999,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R Z7267 u82 82),(R u65 Z65 65)⟩,⟨(R u15 Z768 15),Z4551,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1956 102),(R (R Z5377 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u124 Z2691 124),Z6344,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R Z271 u38 38),Z3668,(R (R Z7534 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1037,Z4791,Z1037,Z1037⟩,⟨Z2121,Z5687,Z2121,Z2121⟩,⟨(R Z2883 u24 24),Z6568,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2255,Z5955,Z2255,Z2255⟩,⟨(R u124 Z3105 124),(R (R Z6804 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4255,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5207,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6123 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z7062,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R (R Z7317 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z877,(R (R Z4586 u36 36) u100 100),Z877,Z877⟩,⟨Z1977,Z5436,Z1977,Z1977⟩,⟨Z2753,(R (R Z6380 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z300,Z3718,(R (R Z7556 u24 24) u88 88),Z300⟩,⟨Z1071,Z4898,Z1071,Z1071⟩,⟨Z2151,Z5732,Z2151,Z2151⟩,⟨(R u49 Z2920 49),Z6623,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3982,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1390 u92 92),(R Z5044 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u110 Z2329 110),Z5998,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3137 63),Z6894,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4310,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5251,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6168,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7113 u92 92),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z7186 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),Z4444,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,Z5292,Z1808,Z1808⟩,⟨Z2594,(R Z6210 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3591,(R Z7433 u92 92),(R (R Z189 u76 76) u100 100)⟩,⟨Z964,Z4708,Z964,Z964⟩,⟨Z2050,Z5601,Z2050,Z2050⟩,⟨(R u102 Z2798 102),Z6444,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z357,Z3769,(R Z7668 u92 92),Z357⟩,⟨(R Z1151 u24 24),(R Z4937 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u110 Z2179 110),(R (R Z5771 u36 36) u100 100),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R Z2990 u26 26),(R Z6714 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4078 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1481 94),Z5121,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6054 u92 92),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u110 Z3211 110),(R (R Z6953 u24 24) u88 88),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,(R (R Z7231 u82 82) u92 92),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),Z4510,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1900 102),Z5345,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2660,Z6272,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u65 Z227 65)⟩,⟨Z1006,Z4761,Z1006,Z1006⟩,⟨Z2084,Z5647,Z2084,Z2084⟩,⟨(R u127 Z2847 127),Z6538,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3827,Z7767,(R Z402 u88 88)⟩,⟨(R u90 Z1264 90),(R Z4988 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,Z5839,Z2229,Z2229⟩,⟨(R u63 Z3037 63),(R Z6762 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z590,Z4186,Z590,Z590⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5169,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R Z2477 u46 46),Z6096,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3238 63),Z7022,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3489,(R Z7277 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z792 79),(R (R Z4561 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1960 102),Z5393,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2707 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z276,Z3688,(R (R Z7539 u24 24) u88 88),Z276⟩,⟨Z1049,Z4810,Z1049,Z1049⟩,⟨Z2131,Z5699,Z2131,Z2131⟩,⟨Z2891,Z6579,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1350,Z1350⟩,⟨Z2269,(R Z5963 u82 82),Z2269,Z2269⟩,⟨(R u124 Z3114 124),Z6843,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4270,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5219,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6132,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R Z7341 u92 92),(R u65 Z130 65)⟩,⟨(R Z888 u26 26),Z4628,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2001,(R (R Z5454 u36 36) u100 100),Z2001,Z2001⟩,⟨(R Z2774 u38 38),(R (R Z6390 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3726,(R (R Z7564 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1076,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1076,Z1076⟩,⟨(R u110 Z2163 110),Z5739,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u49 Z2932 49),Z6635,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u26 26),Z4000,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1400,(R Z5053 u76 76),Z1400,Z1400⟩,⟨Z2340,Z6007,Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R Z6907 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R (R Z4330 u36 36) u100 100),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5258 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),Z7131,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z743 79),Z4458,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),Z5299,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6215 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3613,(R (R (R Z7489 u24 24) u88 88) u92 92),(R (R Z193 u76 76) u100 100)⟩,⟨Z969,(R Z4733 u76 76),Z969,Z969⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5609 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2808 63),(R Z6467 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3794,(R Z7677 u92 92),(R Z377 u24 24)⟩,⟨Z1168,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨Z2186,(R (R Z5776 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u124 (R u90 Z2995 90) 124),Z6729,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨Z569,Z4126,Z569,Z569⟩,⟨Z1493,Z5141,Z1493,Z1493⟩,⟨Z2401,Z6067,Z2401,Z2401⟩,⟨(R u110 Z3217 110),(R (R Z6958 u24 24) u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R Z7248 u82 82),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R (R Z4516 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1907 102),(R (R Z5363 u36 36) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z6295 u24 24) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨Z244,Z3645,(R (R Z7525 u24 24) u88 88),Z244⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z4774 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2099,Z5655,Z2099,Z2099⟩,⟨Z2855,Z6547,Z2855,Z2855⟩⟩,⟨⟨Z406,Z3832,Z7822,Z406⟩,⟨(R u90 Z1271 90),(R Z4994 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2237,Z5853,Z2237,Z2237⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6791,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4210,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1541 94),Z5179,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u110 Z2493 110),(R Z6103 u82 82),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u127 Z3248 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R Z7292 u82 82),(R u1 Z91 1)⟩,⟨Z811,(R (R Z4572 u36 36) u100 100),Z811,Z811⟩,⟨(R u110 (R u102 Z1964 102) 110),Z5400,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u113 Z2732 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3692,(R (R Z7546 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1057,(R (R Z4849 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2136,(R (R Z5712 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2906,Z6596,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R Z5030 u76 76),Z1364,Z1364⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5974 u24 24) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 (R Z3121 u92 92) 124),Z6869,(R u124 (R Z3121 u92 92) 124),(R u124 (R Z3121 u92 92) 124)⟩⟩,⟨⟨Z676,(R (R Z4276 u36 36) u100 100),Z676,Z676⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5237 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2530 113),Z6144,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z152,Z3542,(R (R Z7398 u24 24) u88 88),Z152⟩,⟨Z925,Z4636,Z925,Z925⟩,⟨Z2015,(R (R Z5468 u36 36) u100 100),Z2015,Z2015⟩,⟨(R Z2779 u38 38),(R (R Z6395 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3735,(R Z7646 u92 92),(R u79 Z328 79)⟩,⟨Z1095,(R Z4917 u76 76),Z1095,Z1095⟩,⟨(R u110 Z2167 110),Z5747,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u113 Z2947 113),Z6648,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4012 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5062,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u110 Z2377 110),Z6026,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3164 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4352,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5265,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,Z7152,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,Z7165,(R u1 Z4 1)⟩,⟨(R u15 Z726 15),Z4422,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R (R Z5272 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2568 113),(R Z6198 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3561,(R (R Z7404 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z948,Z4676,Z948,Z948⟩,⟨Z2027,Z5503,Z2027,Z2027⟩,⟨(R u102 Z2789 102),(R Z6402 u92 92),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,(R Z7653 u92 92),(R u79 Z341 79)⟩,⟨(R u94 Z1111 94),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2172,(R (R Z5763 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u113 Z2958 113),Z6668,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4038,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1469 u30 30),(R (R Z5078 u36 36) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6040,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R Z3198 u46 46),Z6939,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R (R Z4474 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,Z5311,Z1886,Z1886⟩,⟨(R u113 Z2632 113),(R Z6230 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3618,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u1 Z201 1)⟩,⟨Z978,(R Z4743 u76 76),Z978,Z978⟩,⟨Z2066,(R (R Z5616 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u63 Z2824 63),(R Z6486 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z386,Z3811,Z7746,Z386⟩,⟨Z1181,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1181,Z1181⟩,⟨Z2212,(R (R Z5783 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u124 (R u90 Z3006 90) 124),Z6743,(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨Z582,(R (R Z4150 u36 36) u100 100),Z582,Z582⟩,⟨(R u94 Z1530 94),(R (R Z5149 u36 36) u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6078,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 (R u94 Z3222 94) 110),(R Z6981 u92 92),(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R Z7258 u82 82),(R u1 Z45 1)⟩,⟨(R u15 Z765 15),Z4542,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1953 102),(R (R Z5374 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u124 Z2684 124),Z6328,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z261,Z3663,(R (R Z7531 u24 24) u88 88),Z261⟩,⟨Z1026,Z4786,Z1026,Z1026⟩,⟨Z2112,(R (R Z5668 u36 36) u100 100),Z2112,Z2112⟩,⟨Z2880,Z6563,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z421 1),Z3854,Z7848,(R u1 Z421 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5007 u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2243,Z5943,Z2243,Z2243⟩,⟨(R u127 Z3063 127),(R (R Z6799 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4243,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1546 94),(R (R Z5198 u36 36) u100 100),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2511 49),Z6118,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R Z7047 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R (R Z7312 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4579 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1969 102),Z5412,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2744 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3703,(R (R Z7552 u24 24) u88 88),(R u102 Z292 102)⟩,⟨Z1065,(R (R Z4864 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2145,Z5727,Z2145,Z2145⟩,⟨(R Z2911 u88 88),Z6611,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z466,(R (R Z3934 u36 36) u100 100),Z466,Z466⟩,⟨Z1387,(R Z5038 u76 76),Z1387,Z1387⟩,⟨(R u110 Z2326 110),(R Z5984 u92 92),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3127 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4294,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5246,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6163,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7108 u92 92),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R Z7180 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R (R Z4432 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),Z5285,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),(R Z6204 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z173,Z3585,(R (R Z7410 u24 24) u88 88),Z173⟩,⟨Z952,Z4696,Z952,Z952⟩,⟨Z2038,Z5592,Z2038,Z2038⟩,⟨(R u102 Z2793 102),Z6424,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z349,Z3763,(R Z7662 u92 92),Z349⟩,⟨Z1129,(R Z4933 u76 76),Z1129,Z1129⟩,⟨Z2176,(R (R Z5768 u36 36) u100 100),Z2176,Z2176⟩,⟨(R (R Z2987 u26 26) u60 60),Z6684,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4058 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1478 94),Z5099,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z6047 u24 24) u88 88),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R (R Z3203 u30 30) u46 46),(R (R Z6950 u24 24) u88 88),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),Z4498,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u38 38),Z5326,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2636 113),Z6255,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u65 Z221 65)⟩,⟨Z985,Z4757,Z985,Z985⟩,⟨Z2076,Z5639,Z2076,Z2076⟩,⟨(R u127 Z2840 127),Z6534,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z397,Z3817,Z7758,Z397⟩,⟨(R Z1259 u26 26),(R Z4984 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2219,Z5819,Z2219,Z2219⟩,⟨(R u63 Z3031 63),(R (R Z6752 u82 82) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z587,Z4174,Z587,Z587⟩,⟨(R u94 Z1534 94),(R (R Z5154 u36 36) u100 100),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2454,Z6084,Z2454,Z2454⟩,⟨(R u63 Z3234 63),Z7016,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R Z7271 u82 82),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),(R (R Z4557 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1957 102),(R (R Z5378 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2696 u100 100),(R (R Z6350 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3670,(R (R Z7536 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1038,Z4795,Z1038,Z1038⟩,⟨Z2122,Z5688,Z2122,Z2122⟩,⟨(R Z2884 u24 24),Z6571,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1341,Z1341⟩,⟨(R (R Z2263 u36 36) u60 60),Z5958,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3108 124),(R (R Z6805 u24 24) u88 88),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4262,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5212 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6124 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),Z7067,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R (R Z7318 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z885 u26 26),(R (R Z4587 u36 36) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1978,Z5439,Z1978,Z1978⟩,⟨Z2755,(R (R Z6382 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z302 15),Z3719,(R (R Z7558 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1072,(R Z4904 u76 76),Z1072,Z1072⟩,⟨Z2152,Z5734,Z2152,Z2152⟩,⟨(R u49 Z2921 49),Z6628,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3986,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1392 u92 92),(R Z5047 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u110 Z2331 110),Z5999,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3140 63),(R Z6901 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u110 Z704 110),Z4320,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6172 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7116 u92 92),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z739 15),Z4450,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,Z5294,Z1809,Z1809⟩,⟨(R u49 Z2597 49),(R Z6211 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3594,Z7444,(R Z190 u100 100)⟩,⟨Z965,Z4718,Z965,Z965⟩,⟨(R (R Z2051 u36 36) u38 38),Z5604,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2799 102),(R Z6456 u92 92),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z366,Z3773,(R Z7671 u92 92),Z366⟩,⟨(R Z1153 u24 24),(R Z4939 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 Z2180 110),(R (R Z5773 u36 36) u100 100),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z2991 u26 26) u60 60),Z6716,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1482 94),Z5126,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6062,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u94 Z3212 94),(R (R Z6954 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,(R (R Z7233 u82 82) u92 92),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R (R Z4513 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1901 102),Z5348,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6284,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R (R Z7522 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4764,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2086,Z5649,Z2086,Z2086⟩,⟨(R u127 Z2849 127),Z6539,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3829,Z7768,(R Z403 u88 88)⟩,⟨(R u90 Z1265 90),(R Z4990 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2230,Z5840,Z2230,Z2230⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6765 u24 24) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z591,Z4189,Z591,Z591⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5172,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R Z2478 u46 46),Z6098,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3239 63),Z7026,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7286 u82 82),Z88⟩,⟨(R u79 Z793 79),(R (R Z4564 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z5394,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u49 Z2719 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3689,(R (R Z7541 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1051,(R (R Z4828 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2133,(R (R Z5709 u36 36) u100 100),Z2133,Z2133⟩,⟨Z2896,Z6580,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1355,Z1355⟩,⟨(R u124 Z2271 124),(R Z5964 u82 82),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3118 124),Z6847,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4273 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5221,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6135,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z141,Z3538,Z7356,Z141⟩,⟨(R Z889 u26 26),Z4630,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2002,Z5460,Z2002,Z2002⟩,⟨(R Z2776 u38 38),(R (R Z6391 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3727,(R (R Z7565 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1082,(R Z4914 u76 76),Z1082,Z1082⟩,⟨Z2164,Z5740,Z2164,Z2164⟩,⟨(R u113 Z2940 113),Z6636,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4002,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1402,Z5057,Z1402,Z1402⟩,⟨Z2347,Z6010,Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R Z6910 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,(R (R Z4331 u36 36) u100 100),Z708,Z708⟩,⟨Z1712,Z5260,Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7132,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z4460,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),Z5300,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6216 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z194,Z3614,(R (R Z7491 u24 24) u88 88),Z194⟩,⟨Z970,(R Z4734 u76 76),Z970,Z970⟩,⟨(R u102 Z2058 102),(R (R Z5610 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2811 63),(R Z6470 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3795,(R Z7680 u92 92),(R Z378 u24 24)⟩,⟨(R Z1176 u88 88),(R Z4945 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R (R Z5778 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u124 Z3002 124),(R Z6731 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z573,Z4132,Z573,Z573⟩,⟨Z1499,Z5142,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6068,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3218 94),(R Z6972 u92 92),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R Z7254 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),Z4522,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,Z5365,Z1911,Z1911⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R Z6296 u24 24) u88 88),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨Z247,Z3647,(R (R Z7526 u24 24) u88 88),Z247⟩,⟨(R (R Z1021 u88 88) u92 92),Z4777,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2104,Z5659,Z2104,Z2104⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z408 1),Z3842,Z7826,(R u1 Z408 1)⟩,⟨Z1273,(R Z4999 u76 76),Z1273,Z1273⟩,⟨Z2238,Z5857,Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4214 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1542 94),Z5187,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u110 Z2495 110),(R Z6104 u82 82),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u127 Z3249 127),(R Z7043 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R (R Z7293 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4574 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5402,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u113 Z2733 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z287,Z3694,(R (R Z7547 u24 24) u88 88),Z287⟩,⟨Z1058,Z4852,Z1058,Z1058⟩,⟨Z2138,(R (R Z5713 u36 36) u100 100),Z2138,Z2138⟩,⟨(R Z2907 u88 88),Z6600,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R Z5031 u76 76),Z1366,Z1366⟩,⟨Z2295,(R (R Z5975 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u124 (R Z3122 u92 92) 124),Z6873,(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨(R Z692 u30 30),Z4282,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1629 u30 30),Z5239,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2531 113),Z6147,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R (R Z7090 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z153,Z3543,(R (R (R Z7399 u24 24) u88 88) u92 92),Z153⟩,⟨Z926,Z4638,Z926,Z926⟩,⟨Z2016,(R (R Z5469 u36 36) u100 100),Z2016,Z2016⟩,⟨Z2781,(R (R Z6396 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z331 79),Z3739,(R Z7647 u92 92),(R u79 Z331 79)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4921 u76 76),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u110 Z2168 110),Z5749,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u113 Z2952 113),Z6652,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4018,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1420 u26 26) u60 60),(R (R Z5063 u36 36) u100 100),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u110 Z2378 110),Z6031,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3165 127),(R Z6920 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4356,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1736 u36 36),Z5267,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2548 49),(R (R Z6188 u82 82) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,Z7153,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R Z7173 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z727 15),Z4424,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1785,(R (R Z5273 u36 36) u100 100),Z1785,Z1785⟩,⟨(R u113 Z2569 113),(R Z6199 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3572,(R (R Z7406 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z949,Z4678,Z949,Z949⟩,⟨Z2028,Z5505,Z2028,Z2028⟩,⟨Z2790,Z6412,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R Z7658 u92 92),(R u79 Z343 79)⟩,⟨Z1112,(R Z4929 u76 76),Z1112,Z1112⟩,⟨(R u110 Z2173 110),(R (R Z5764 u36 36) u100 100),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z2961,Z6670,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z518 15),Z4046,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1470 u30 30),Z5091,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6042,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R (R Z3200 u30 30) u46 46),(R (R Z6946 u24 24) u88 88),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3403,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R (R Z4476 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),Z5316,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6232 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3619,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u1 Z207 1)⟩,⟨Z979,(R Z4744 u76 76),Z979,Z979⟩,⟨(R u102 Z2070 102),Z5628,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z2826 63),(R Z6488 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z390,Z3813,Z7748,Z390⟩,⟨Z1235,(R Z4962 u76 76),Z1235,Z1235⟩,⟨Z2214,(R (R Z5785 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u124 (R u90 Z3007 90) 124),Z6746,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨Z583,(R (R Z4152 u36 36) u100 100),Z583,Z583⟩,⟨(R u94 (R u90 Z1531 90) 94),(R (R Z5150 u36 36) u100 100),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6079,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 (R u94 Z3223 94) 110),Z6996,(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R Z7264 u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z766 15),Z4549,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1954 102),(R (R Z5375 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2686,Z6339,Z2686,Z2686⟩⟩,⟨⟨(R Z269 u38 38),Z3665,(R (R Z7532 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1031,Z4788,Z1031,Z1031⟩,⟨Z2113,(R (R Z5669 u36 36) u100 100),Z2113,Z2113⟩,⟨(R Z2881 u24 24),Z6564,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z423 1),Z3861,Z7852,(R u1 Z423 1)⟩,⟨(R u90 Z1324 90),(R Z5008 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2246,Z5950,Z2246,Z2246⟩,⟨(R u124 Z3099 124),(R (R Z6801 u24 24) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4250,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1550 94),Z5200,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2512 49),Z6120,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3254 127),(R Z7048 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R (R Z7313 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4580 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5414,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u113 Z2745 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3704,(R (R Z7554 u24 24) u88 88),(R u102 Z293 102)⟩,⟨Z1069,(R (R Z4865 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2146,Z5728,Z2146,Z2146⟩,⟨Z2912,Z6612,Z2912,Z2912⟩⟩,⟨⟨Z470,(R Z3974 u76 76),Z470,Z470⟩,⟨(R Z1388 u92 92),(R Z5039 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u110 Z2327 110),Z5990,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3128 63),(R Z6889 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4298,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5247,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z6164,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R Z7111 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R Z7181 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),Z4438,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),Z5289,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2575 113),(R Z6207 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z179,Z3587,(R Z7424 u92 92),Z179⟩,⟨Z960,Z4698,Z960,Z960⟩,⟨Z2039,Z5593,Z2039,Z2039⟩,⟨(R u102 Z2795 102),Z6439,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z353,Z3764,(R Z7666 u92 92),Z353⟩,⟨Z1141,(R Z4934 u76 76),Z1141,Z1141⟩,⟨Z2177,(R (R Z5769 u36 36) u100 100),Z2177,Z2177⟩,⟨(R (R Z2988 u26 26) u60 60),Z6703,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4060 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1479 94),Z5116,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R (R Z6048 u24 24) u88 88),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3208,(R (R Z6951 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,(R (R Z7229 u82 82) u92 92),(R u65 Z34 65)⟩,⟨(R u79 Z753 79),Z4500,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,Z5341,Z1897,Z1897⟩,⟨Z2645,Z6256,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3635,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u65 Z225 65)⟩,⟨Z986,(R (R Z4758 u36 36) u100 100),Z986,Z986⟩,⟨(R Z2081 u100 100),Z5642,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2841 127),Z6535,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3823,Z7762,(R Z400 u88 88)⟩,⟨(R Z1260 u26 26),(R Z4985 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2223,Z5824,Z2223,Z2223⟩,⟨(R u63 Z3035 63),(R Z6754 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z588,Z4176,Z588,Z588⟩,⟨(R u94 Z1535 94),(R (R Z5156 u36 36) u100 100),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2475 u46 46),Z6091,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u63 Z3235 63),Z7017,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R Z7272 u82 82),(R u65 Z68 65)⟩,⟨(R u79 Z787 79),(R (R Z4558 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z5379 u36 36) u100 100),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2700,(R (R Z6352 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z273 u38 38),Z3680,(R (R Z7537 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1046,Z4796,Z1046,Z1046⟩,⟨Z2125,Z5689,Z2125,Z2125⟩,⟨(R Z2885 u24 24),Z6575,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1343,Z1343⟩,⟨(R Z2265 u60 60),Z5959,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3109 124),(R Z6822 u92 92),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4264,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5215,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6130,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,(R Z7335 u92 92),(R u65 Z128 65)⟩,⟨(R Z886 u26 26),(R (R Z4588 u36 36) u100 100),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1980,(R (R Z5444 u36 36) u100 100),Z1980,Z1980⟩,⟨Z2764,(R (R Z6383 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z305 15),Z3724,(R (R Z7559 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1074,(R Z4909 u76 76),Z1074,Z1074⟩,⟨Z2156,Z5735,Z2156,Z2156⟩,⟨(R u49 Z2927 49),Z6631,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3992,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1393,(R Z5048 u76 76),Z1393,Z1393⟩,⟨Z2338,Z6002,Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4324,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5255,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6176 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3298 127),(R Z7117 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R Z7195 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z4452,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),Z5295,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6212 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3595,Z7455,(R (R Z191 u76 76) u100 100)⟩,⟨Z966,Z4720,Z966,Z966⟩,⟨(R (R Z2052 u36 36) u38 38),Z5605,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2801,(R Z6460 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R Z374 u24 24),Z3774,(R Z7672 u92 92),(R Z374 u24 24)⟩,⟨(R Z1154 u24 24),(R Z4940 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z2181 110),(R (R Z5774 u36 36) u100 100),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u124 Z2992 124),(R (R Z6717 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4106 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1483 94),(R (R Z5138 u36 36) u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6064,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u110 (R u94 Z3213 94) 110),(R (R Z6956 u24 24) u88 88),(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R (R Z7236 u82 82) u92 92),(R u1 Z38 1)⟩,⟨Z758,(R (R Z4514 u36 36) u100 100),Z758,Z758⟩,⟨(R u102 Z1905 102),(R (R Z5353 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2669 u60 60),Z6288,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,(R (R Z7523 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4765,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2087,Z5651,Z2087,Z2087⟩,⟨(R u127 Z2850 127),Z6542,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3830,Z7797,(R Z404 u88 88)⟩,⟨(R u90 Z1267 90),(R Z4991 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2235,Z5847,Z2235,Z2235⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6777,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z618,Z4190,Z618,Z618⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5174,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2479,Z6100,Z2479,Z2479⟩,⟨(R u63 Z3244 63),Z7030,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R Z7290 u82 82),(R u1 Z89 1)⟩,⟨(R u79 Z794 79),(R (R Z4568 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1962 102),Z5397,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2727 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3690,(R (R Z7543 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1052,Z4831,Z1052,Z1052⟩,⟨Z2134,(R (R Z5710 u36 36) u100 100),Z2134,Z2134⟩,⟨Z2897,Z6591,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1356,Z1356⟩,⟨(R u124 Z2274 124),Z5970,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3119 u92 92) 124),Z6851,(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩,⟨⟨Z669,(R (R Z4274 u36 36) u100 100),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5235,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6139,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R (R Z7087 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z146,Z3539,Z7361,Z146⟩,⟨Z917,Z4632,Z917,Z917⟩,⟨Z2004,(R (R Z5465 u36 36) u100 100),Z2004,Z2004⟩,⟨(R Z2777 u38 38),(R (R Z6392 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3729,(R (R Z7566 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1083,(R Z4915 u76 76),Z1083,Z1083⟩,⟨Z2165,Z5743,Z2165,Z2165⟩,⟨(R u113 Z2943 113),Z6643,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4006,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1411,Z5060,Z1411,Z1411⟩,⟨(R u110 Z2375 110),Z6022,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3162 127),(R Z6912 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4332 u36 36) u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5261,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),(R Z6182 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,Z7134,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z745 79),Z4466,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5304,Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R Z6223 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R (R Z7494 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z972,(R Z4735 u76 76),Z972,Z972⟩,⟨(R u102 Z2059 102),(R (R Z5611 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2814 63),(R Z6472 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z379 u24 24),Z3799,(R Z7681 u92 92),(R Z379 u24 24)⟩,⟨(R Z1177 u88 88),(R Z4946 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,(R (R Z5779 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u124 Z3003 124),(R (R Z6734 u24 24) u88 88),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z579,Z4138,Z579,Z579⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5144,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6070,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 (R u94 Z3219 94) 110),(R Z6973 u92 92),(R u110 (R u94 Z3219 94) 110),(R u110 (R u94 Z3219 94) 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R Z7255 u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),Z4525,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z5366,Z1923,Z1923⟩,⟨(R (R Z2673 u36 36) u60 60),Z6300,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨Z249,Z3649,(R (R Z7528 u24 24) u88 88),Z249⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4780,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2105,Z5660,Z2105,Z2105⟩,⟨Z2871,Z6551,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z411 1),Z3847,Z7832,(R u1 Z411 1)⟩,⟨Z1280,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1280,Z1280⟩,⟨Z2240,Z5859,Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4216 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5195,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨Z2505,(R (R Z6114 u24 24) u88 88),Z2505,Z2505⟩,⟨(R u127 Z3250 127),(R Z7044 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4576 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1966 102),Z5404,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2738 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3696,(R (R Z7549 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1059,Z4855,Z1059,Z1059⟩,⟨Z2139,(R (R Z5714 u36 36) u100 100),Z2139,Z2139⟩,⟨(R Z2908 u88 88),Z6603,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z455,Z3907,Z455,Z455⟩,⟨Z1367,(R Z5032 u76 76),Z1367,Z1367⟩,⟨(R Z2317 u46 46),(R (R Z5976 u24 24) u88 88),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u124 (R Z3123 u92 92) 124),Z6876,(R u124 (R Z3123 u92 92) 124),(R u124 (R Z3123 u92 92) 124)⟩⟩,⟨⟨(R Z693 u46 46),Z4285,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5240,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2532 113),Z6148,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z155,Z3553,(R (R Z7401 u24 24) u88 88),Z155⟩,⟨Z940,Z4646,Z940,Z940⟩,⟨Z2022,(R (R Z5470 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u102 Z2782 102),(R (R Z6398 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3741,(R Z7650 u92 92),(R u79 Z334 79)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4924 u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u110 Z2169 110),Z5751,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u113 Z2953 113),Z6655,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4024,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1447,Z5066,Z1447,Z1447⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6032,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u127 Z3166 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u110 Z715 110),Z4357,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1737 u38 38),(R (R Z5269 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2549 49),(R Z6194 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,Z7157,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3328,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z728 15),Z4426,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1786 u36 36),(R (R Z5274 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2570 113),(R Z6200 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3575,(R (R Z7408 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z950,Z4680,Z950,Z950⟩,⟨Z2029,(R (R Z5588 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u102 Z2791 102),Z6416,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,(R Z7660 u92 92),(R u79 Z344 79)⟩,⟨(R u94 Z1122 94),(R Z4930 u76 76),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u110 Z2174 110),(R (R Z5765 u36 36) u100 100),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z2965,Z6672,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),Z4048,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1471 u30 30),(R (R Z5092 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u110 Z2384 110),Z6044,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R (R Z3201 u30 30) u46 46),(R (R (R Z6947 u24 24) u88 88) u92 92),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4482,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),(R (R Z5317 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2634 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3620,(R (R (R Z7505 u24 24) u88 88) u92 92),(R u1 Z211 1)⟩,⟨Z980,(R Z4747 u76 76),Z980,Z980⟩,⟨(R u102 Z2071 102),Z5634,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2834 127),(R Z6490 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z392,Z3814,Z7753,Z392⟩,⟨Z1248,(R Z4980 u76 76),Z1248,Z1248⟩,⟨Z2217,(R (R Z5787 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u90 Z3010 90),(R Z6749 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z585,Z4158,Z585,Z585⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5152 u36 36) u100 100),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6080,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),Z6998,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R Z7266 u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4550,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5376 u36 36) u100 100),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u124 Z2688 124),Z6343,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R Z270 u38 38),Z3666,(R (R Z7533 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1032,(R (R Z4789 u36 36) u100 100),Z1032,Z1032⟩,⟨Z2119,(R (R Z5671 u36 36) u100 100),Z2119,Z2119⟩,⟨(R Z2882 u24 24),Z6566,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5011 u76 76),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2249,Z5954,Z2249,Z2249⟩,⟨(R u124 Z3100 124),(R (R Z6803 u24 24) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z646 79),Z4253,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5204,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6122 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z7058,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,(R (R Z7315 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4585 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1973 102),(R (R Z5433 u36 36) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2750,(R (R Z6378 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z294,Z3715,(R (R Z7555 u24 24) u88 88),Z294⟩,⟨Z1070,(R (R Z4867 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2150,Z5731,Z2150,Z2150⟩,⟨(R u49 Z2914 49),Z6619,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,⟨(R Z1389 u92 92),(R Z5043 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u110 Z2328 110),Z5994,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3136 63),Z6891,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z702,Z4302,Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5248 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6166,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7112 u92 92),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7183 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z734 15),Z4440,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1791,Z5291,Z1791,Z1791⟩,⟨(R Z2593 u82 82),(R Z6208 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R Z188 u76 76),Z3589,(R Z7427 u92 92),(R Z188 u76 76)⟩,⟨Z961,Z4706,Z961,Z961⟩,⟨Z2040,(R (R Z5598 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u102 Z2796 102),Z6443,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z354,Z3765,(R Z7667 u92 92),Z354⟩,⟨(R Z1150 u24 24),(R Z4936 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2178,(R (R Z5770 u36 36) u100 100),Z2178,Z2178⟩,⟨(R (R Z2989 u26 26) u60 60),Z6712,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4074 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1480 94),(R (R Z5117 u36 36) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u110 Z2390 110),Z6052,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3209 110),(R (R Z6952 u24 24) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R (R Z7230 u82 82) u92 92),Z35⟩,⟨(R u79 Z754 79),Z4502,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1899 102),(R (R Z5342 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2647,Z6264,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3637,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u65 Z226 65)⟩,⟨Z990,Z4760,Z990,Z990⟩,⟨Z2083,Z5643,Z2083,Z2083⟩,⟨(R u127 Z2846 127),Z6536,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z401,Z3826,Z7766,Z401⟩,⟨(R u90 Z1262 90),(R Z4987 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2224,Z5828,Z2224,Z2224⟩,⟨(R u63 Z3036 63),(R Z6759 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z589,Z4178,Z589,Z589⟩,⟨(R u94 Z1536 94),Z5168,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2476 u46 46),Z6095,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u63 Z3237 63),Z7021,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R Z7276 u82 82),(R u65 Z70 65)⟩,⟨(R u79 Z788 79),(R (R Z4560 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z5381 u36 36) u100 100),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u49 Z2706 49),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3686,(R (R Z7538 u24 24) u88 88),Z275⟩,⟨Z1048,(R (R Z4803 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2130,Z5694,Z2130,Z2130⟩,⟨Z2886,Z6576,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1345,Z1345⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z5962 u82 82),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 Z3111 124),(R Z6827 u92 92),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4266,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5218,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6131,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R Z7070 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R Z7336 u92 92),(R u65 Z129 65)⟩,⟨Z887,Z4624,Z887,Z887⟩,⟨Z1981,Z5447,Z1981,Z1981⟩,⟨Z2768,(R (R Z6384 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z308 15),Z3725,(R (R Z7560 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1075,(R Z4910 u76 76),Z1075,Z1075⟩,⟨(R Z2158 u46 46),Z5737,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u49 Z2930 49),Z6632,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3998,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1399,(R Z5051 u76 76),Z1399,Z1399⟩,⟨Z2339,Z6006,Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4329 u36 36) u100 100),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5257,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),Z7130,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z742 79),Z4456,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),Z5297,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2609 49),(R Z6214 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3596,Z7460,(R (R Z192 u76 76) u100 100)⟩,⟨Z967,Z4726,Z967,Z967⟩,⟨(R (R Z2053 u36 36) u38 38),Z5607,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2806,(R Z6464 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R Z376 u24 24),Z3793,(R Z7676 u92 92),(R Z376 u24 24)⟩,⟨Z1167,(R Z4941 u76 76),Z1167,Z1167⟩,⟨Z2182,(R (R Z5775 u36 36) u100 100),Z2182,Z2182⟩,⟨(R u124 Z2994 124),Z6721,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z567,(R Z4118 u76 76),Z567,Z567⟩,⟨Z1491,Z5140,Z1491,Z1491⟩,⟨(R u110 Z2397 110),Z6066,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u110 Z3215 110),(R (R Z6957 u24 24) u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R (R Z7237 u82 82) u92 92),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R (R Z4515 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1906 102),Z5356,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2670 u36 36),(R (R Z6294 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3644,(R (R Z7524 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4768,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2095,(R (R Z5653 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6543,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3831,Z7798,(R Z405 u88 88)⟩,⟨(R u90 Z1268 90),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2236,Z5849,Z2236,Z2236⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6779 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4191,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1540 94),Z5175,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u110 Z2491 110),(R Z6102 u82 82),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u63 Z3247 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R Z7291 u82 82),(R u1 Z90 1)⟩,⟨(R Z810 u76 76),(R (R Z4570 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1963 102),Z5399,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2731 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z285,Z3691,(R (R Z7544 u24 24) u88 88),Z285⟩,⟨Z1053,(R (R Z4839 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2135,(R (R Z5711 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2902,Z6595,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1361,(R Z5029 u76 76),Z1361,Z1361⟩,⟨(R u124 Z2280 124),(R (R Z5973 u24 24) u88 88),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 (R Z3120 u92 92) 124),Z6864,(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨Z671,(R (R Z4275 u36 36) u100 100),Z671,Z671⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6143,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z147,Z3540,Z7387,Z147⟩,⟨Z922,Z4634,Z922,Z922⟩,⟨Z2006,(R (R Z5466 u36 36) u100 100),Z2006,Z2006⟩,⟨(R Z2778 u38 38),(R (R Z6394 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3733,(R Z7645 u92 92),(R u15 Z320 15)⟩,⟨Z1086,(R Z4916 u76 76),Z1086,Z1086⟩,⟨Z2166,Z5744,Z2166,Z2166⟩,⟨(R u113 Z2946 113),Z6647,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4010 u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1416 u26 26) u60 60),Z5061,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6023,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3163 127),Z6917,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u110 Z710 110),Z4340,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5264,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),(R Z6184 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z746 79),Z4468,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5307,Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R Z6227 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3616,(R (R Z7496 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z973,(R Z4740 u76 76),Z973,Z973⟩,⟨(R u102 Z2060 102),(R (R Z5613 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2815 63),(R Z6474 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z380,Z3800,(R Z7687 u92 92),Z380⟩,⟨(R Z1179 u88 88),(R Z4948 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2193,(R (R Z5780 u36 36) u100 100),Z2193,Z2193⟩,⟨(R u124 (R u90 Z3004 90) 124),Z6738,(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨Z580,Z4142,Z580,Z580⟩,⟨(R u94 Z1528 94),Z5145,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6071,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3220 110),(R Z6975 u92 92),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R Z7256 u82 82),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),Z4534,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1951 102),Z5369,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u124 Z2678 124),(R Z6302 u92 92),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z250,Z3651,(R (R Z7529 u24 24) u88 88),Z250⟩,⟨Z1023,Z4783,Z1023,Z1023⟩,⟨Z2107,(R (R Z5665 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2873,Z6552,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z414 1),Z3848,Z7835,(R u1 Z414 1)⟩,⟨Z1287,(R Z5004 u76 76),Z1287,Z1287⟩,⟨Z2241,Z5915,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4234,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5196,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2509 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),(R Z7045 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,(R (R Z7310 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4577 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5405,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u113 Z2739 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3697,(R (R Z7550 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1063,(R (R Z4860 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2140,(R (R Z5716 u36 36) u100 100),Z2140,Z2140⟩,⟨(R Z2909 u88 88),Z6607,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z459,Z3911,Z459,Z459⟩,⟨Z1381,(R Z5033 u76 76),Z1381,Z1381⟩,⟨(R Z2318 u46 46),Z5978,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3124,Z6877,Z3124,Z3124⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4287,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5243,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2533 113),Z6150,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z158,Z3559,(R (R Z7402 u24 24) u88 88),Z158⟩,⟨Z941,Z4648,Z941,Z941⟩,⟨Z2024,(R (R Z5472 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2783,(R (R Z6399 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u79 Z335 79),Z3756,(R Z7651 u92 92),(R u79 Z335 79)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4925 u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2170,(R (R Z5761 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u113 Z2955 113),Z6663,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,⟨Z1464,Z5069,Z1464,Z1464⟩,⟨(R u110 Z2380 110),(R Z6035 u82 82),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3175,Z6933,Z3175,Z3175⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),Z4359,(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨(R u102 Z1756 102),(R (R Z5270 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2550 49),(R Z6195 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z7158,Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36221 ok36221)
