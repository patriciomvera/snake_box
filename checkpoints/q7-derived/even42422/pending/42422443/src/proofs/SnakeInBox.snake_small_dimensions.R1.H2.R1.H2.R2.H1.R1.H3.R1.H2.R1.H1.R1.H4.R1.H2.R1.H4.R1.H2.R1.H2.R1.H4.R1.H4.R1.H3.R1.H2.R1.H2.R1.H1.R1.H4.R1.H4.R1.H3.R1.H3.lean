import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s27621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963877533110681628) (lf 1098997064119550032) (lf 90117)) (node (lf 102816082665643) (lf 8043555121041219354652) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762089264516544363790356) (lf 882780300131205128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980628) (lf 6051198665889813790732) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5033271307) (lf 1080971124630487086) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412517) (lf 131948911968296) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 1004400584444756004) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 801722102901522452) (lf 2023647) (lf 2023647))) (node (node (lf 14161240211) (lf 1008922877850550356) (lf 14161240211) (lf 14161240211)) (node (lf 14295801989) (lf 8265069181109560524844) (lf 14295801989) (lf 14295801989)) (node (lf 1925349) (lf 1004423676336767044) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 8560136017098110894116) (lf 3440955) (lf 3440955))) (node (node (lf 990878240020267148) (lf 8264916043329066860560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535523139655) (lf 8265105217603160948794) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 630578719991365640) (lf 16846250155) (lf 16846250155)) (node (lf 3424633) (lf 9002893911361545863218) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 13086670888) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 8855364982673246896156) (lf 3020201997) (lf 3020201997)) (node (lf 119311307415701) (lf 1098953083654496264) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 7231889365801174908940) (lf 2056315) (lf 2056315))) (node (node (lf 9887652997285959254020) (lf 131952334995508) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 94905178124558541550665770) (lf 981902372551442472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 1004411579695415334) (lf 68725987057693) (lf 68725987057693)) (node (lf 3187075) (lf 9002902902068126203924) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 1008926174237950042) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5436399685) (lf 8855446056262632734764) (lf 5436399685) (lf 5436399685)) (node (lf 7852597349) (lf 111057050402890) (lf 7852597349) (lf 7852597349)) (node (lf 3244363) (lf 8117540260117842952228) (lf 3244363) (lf 3244363))) (node (node (lf 2214830097) (lf 79172890689552) (lf 2214830097) (lf 2214830097)) (node (lf 62127843434513) (lf 981897976518230094) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 6936714436824497684488) (lf 7584210991) (lf 7584210991)) (node (lf 3441023) (lf 972880879511273532) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630814725) (lf 783720904101576748) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 9298167905236374257692) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215052822) (lf 945832893937762316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227619388) (lf 891789697402585100) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 11745239183) (lf 138551552344118) (lf 11745239183) (lf 11745239183)) (node (lf 33539064504349) (lf 783720896786710572) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353237) (lf 1044928579018416170) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 9003056024455457079316) (lf 3326229) (lf 3326229))) (node (node (lf 118757323341960) (lf 1135039060579942512) (lf 118757323341960) (lf 118757323341960)) (node (lf 7047159889) (lf 8855446057362144362542) (lf 7047159889) (lf 7047159889)) (node (lf 1892455) (lf 120952655151184) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 8117540261217354580006) (lf 3424599) (lf 3424599))) (node (node (lf 88255274414891845003001860) (lf 8855391997673941401616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410953392339) (lf 1008922872817385556) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194345) (lf 7305676339897124077576) (lf 16175194345) (lf 16175194345)) (node (lf 878304191582781456) (lf 990899676335702084) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 9597689991) (lf 1135001675037114412) (lf 9597689991) (lf 9597689991)) (node (lf 7583670313) (lf 95661135872040) (lf 7583670313) (lf 7583670313)) (node (lf 66526963769431) (lf 1004410478975811604) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056887) (lf 7305649324896429572116) (lf 1056887) (lf 1056887))) (node (node (lf 9731948684) (lf 954876383787122766) (lf 9731948684) (lf 9731948684)) (node (lf 516155) (lf 1135001672419278892) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537232) (lf 1004413780195098684) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195179) (lf 7969759141945038684196) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069845) (lf 79168461406224) (lf 51129237069845) (lf 51129237069845)) (node (lf 13893197963) (lf 981902372551442484) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 1044953867785855064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 891806190077001770) (lf 3514795) (lf 3514795))) (node (node (lf 2751782949) (lf 1134986279257047056) (lf 2751782949) (lf 2751782949)) (node (lf 51132995625029) (lf 9298239996915272777818) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 9002893888271801679880) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1135014318145765392) (lf 990900775847329862) (lf 1135014318145765392) (lf 1135014318145765392))))) (node (node (node (node (lf 155659) (lf 1008913529384468508) (lf 8117540285406610391122) (lf 155659)) (node (lf 8633913991695816810658) (lf 9297933718055750565916) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134704738771155) (lf 909801897895477256) (lf 134704738771155) (lf 134704738771155)) (node (lf 8121147447) (lf 8559955859918876213260) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 1135014320159031342) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299797) (lf 102262634922024) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 1004413778584485924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 846758099175309332) (lf 8658067569) (lf 8658067569))) (node (node (lf 29139004465157) (lf 1135023665269669972) (lf 29139004465157) (lf 29139004465157)) (node (lf 6912925767) (lf 8043735273822407524396) (lf 6912925767) (lf 6912925767)) (node (lf 1925351) (lf 1099000917779185732) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 7969876235535350530084) (lf 3547567) (lf 3547567))) (node (node (lf 270359) (lf 783705503489703952) (lf 270359) (lf 270359)) (node (lf 113813078204559) (lf 9298167921729048674362) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072811) (lf 9002641686692668473352) (lf 2072811) (lf 2072811)) (node (lf 3539321) (lf 972875381953134642) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 116561319460904) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 954848890963263516) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206549) (lf 1004392886252634124) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599027) (lf 8560054939110678544396) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731940485) (lf 102265520603190) (lf 9731940485) (lf 9731940485)) (node (lf 103916399648923) (lf 1135024762163740712) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788973043740) (lf 972868785353195558) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293443) (lf 972858889278717972) (lf 3293443) (lf 3293443))) (node (node (lf 1237127) (lf 119859854639194) (lf 1237127) (lf 1237127)) (node (lf 5973352519) (lf 9298239971626505338924) (lf 5973352519) (lf 5973352519)) (node (lf 7852564517) (lf 972888576562495562) (lf 7852564517) (lf 7852564517)) (node (lf 3440975) (lf 9003001990056021557284) (lf 3440975) (lf 3440975))) (node (node (lf 319523) (lf 7896044212248988041232) (lf 319523) (lf 319523)) (node (lf 62128917192721) (lf 9298167932724164952142) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 7969732104954111623176) (lf 16175194319) (lf 16175194319)) (node (lf 734172510832263184) (lf 8560262131081817030716) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 13221568645) (lf 107213926875180) (lf 13221568645) (lf 13221568645)) (node (lf 96218677297294) (lf 94561490010152) (lf 96218677297294) (lf 96218677297294)) (node (lf 135804116164807) (lf 990868890211549196) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025498824769596) (lf 972854491232206860) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 11745222791) (lf 954870335869190202) (lf 11745222791) (lf 11745222791)) (node (lf 68723570810925) (lf 8264925065921484406828) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976811344028) (lf 1004410480989077554) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3359007) (lf 7305658340891777351716) (lf 3359007) (lf 3359007))) (node (node (lf 6107389979) (lf 6346382602065745772560) (lf 6107389979) (lf 6107389979)) (node (lf 12101532535098593296452) (lf 9298239972726016966702) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16040927463) (lf 134148203995216) (lf 16040927463) (lf 16040927463)) (node (lf 3440987) (lf 9003001991155533185062) (lf 3440987) (lf 3440987))) (node (node (lf 125355399856260) (lf 8265105194513416765456) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410819158163) (lf 8265123247394833252438) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679251) (lf 9002812823478508863496) (lf 7852679251) (lf 7852679251)) (node (lf 954870333050617872) (lf 8117513256112264724548) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 11208351879) (lf 107214061092910) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 1008901980485435432) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 81370236452884) (lf 8120901717) (lf 8120901717)) (node (lf 1007711) (lf 8560027921910960783380) (lf 1007711) (lf 1007711))) (node (node (lf 3422724115) (lf 981897981551394894) (lf 3422724115) (lf 3422724115)) (node (lf 2097340) (lf 963864884029079596) (lf 2097340) (lf 2097340)) (node (lf 106390194929471083827036192) (lf 1004421476776607804) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178801) (lf 6936777502612443775012) (lf 3178801) (lf 3178801))) (node (node (lf 51131384569877) (lf 963849490866176016) (lf 51131384569877) (lf 51131384569877)) (node (lf 8634058124478159274122) (lf 1080983764853276724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957033582820) (lf 1044956066809110620) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309923) (lf 972870983906623530) (lf 3309923) (lf 3309923))) (node (node (lf 7046766631) (lf 954848888546983964) (lf 7046766631) (lf 7046766631)) (node (lf 46734814781461) (lf 1135030259722158176) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 8560181037701221892104) (lf 68727597867061) (lf 68727597867061)) (node (lf 783715955829489692) (lf 9002956972751445442630) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1138821) (lf 1134996726765027356) (lf 9003002015344788996178) (lf 1138821)) (node (lf 1417261) (lf 1008892084880834588) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 945830694914506760) (lf 121510330785941) (lf 121510330785941)) (node (lf 135805928259798) (lf 6936714439023520940044) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 11476885643) (lf 113262784528436) (lf 11476885643) (lf 11476885643)) (node (lf 11437260579116744491030) (lf 1008919572671741992) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332555817045) (lf 1004421475165995044) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969249) (lf 7453367392674450538516) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182981059645083369476) (lf 1008923975214694486) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 127008023109831) (lf 9298113870836938735660) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 1004418178912763974) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 7969885242734605287460) (lf 3293509) (lf 3293509))) (node (node (lf 86441664369572614215221262) (lf 8855220860888101011472) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998050958) (lf 954876378753957966) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2072817) (lf 7231790284410349322248) (lf 2072817) (lf 2072817)) (node (lf 3391869) (lf 9002983983354093436978) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409359877) (lf 123156241842216) (lf 1409359877) (lf 1409359877)) (node (lf 11611234445) (lf 8855401011470265925660) (lf 11611234445) (lf 11611234445)) (node (lf 9003002018649834406036) (lf 846753702135431180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315739) (lf 846753701128798220) (lf 16846315739) (lf 16846315739))) (node (node (lf 11611119757) (lf 116561319460918) (lf 11611119757) (lf 11611119757)) (node (lf 138001394393243) (lf 1135026961187029032) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 1099000915765919782) (lf 121510733455517) (lf 121510733455517)) (node (lf 3244301) (lf 7969939277134040809492) (lf 3244301) (lf 3244301))) (node (node (lf 1237141) (lf 1080987068958376032) (lf 1237141) (lf 1237141)) (node (lf 5973270537) (lf 1080959575597154350) (lf 5973270537) (lf 5973270537)) (node (lf 15638241477) (lf 1044946171204460618) (lf 15638241477) (lf 15638241477)) (node (lf 3162451) (lf 9002857875967457067046) (lf 3162451) (lf 3162451))) (node (node (lf 1368227) (lf 8043708236831480463376) (lf 1368227) (lf 1368227)) (node (lf 47834460741651) (lf 8265105231896812109908) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911055) (lf 7231871349203642138632) (lf 16040911055) (lf 16040911055)) (node (lf 774708755769425936) (lf 891820483728162884) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 11074183301) (lf 954870334929666092) (lf 11074183301) (lf 11074183301)) (node (lf 1071952929991475342) (lf 954857684640038952) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571222) (lf 1098955282677751820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719069) (lf 8117540246923703418892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187857) (lf 981891933633462330) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 94561624293420) (lf 12685107357) (lf 12685107357)) (node (lf 778327) (lf 1004418177570586674) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 9002758795676143108132) (lf 3178789) (lf 3178789))) (node (node (lf 14698127515) (lf 6862891436130552741904) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 981897974504865844) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 990907373118521426) (lf 16040911047) (lf 16040911047)) (node (lf 3277149) (lf 7231970447087142141994) (lf 3277149) (lf 3277149))) (node (node (lf 30239321546759) (lf 8855419019271705673744) (lf 30239321546759) (lf 30239321546759)) (node (lf 8929188018558074372242) (lf 1008923972329013334) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846332147) (lf 8117414143935113560072) (lf 16846332147) (lf 16846332147)) (node (lf 981891930814890000) (lf 8560262135479863541828) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 13356032135) (lf 954858789453594670) (lf 13356032135) (lf 13356032135)) (node (lf 102266595197074) (lf 113254932578344) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101272279) (lf 972858889748545556) (lf 15101272279) (lf 15101272279)) (node (lf 2105595) (lf 747678907372978196) (lf 2105595) (lf 2105595))) (node (node (lf 5570453523) (lf 1080977173353726030) (lf 5570453523) (lf 5570453523)) (node (lf 614467) (lf 1135001672419295276) (lf 614467) (lf 614467)) (node (lf 140752589668568) (lf 891820484734795844) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424565) (lf 7969795170742057713700) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186389) (lf 1134986279256391696) (lf 103914386186389) (lf 103914386186389)) (node (lf 1810635) (lf 1135030259721961524) (lf 1810635) (lf 1810635)) (node (lf 16108036324) (lf 1099005860212703327) (lf 16108036324) (lf 16108036324)) (node (lf 3457393) (lf 8117540263416377835562) (lf 3457393) (lf 3457393))) (node (node (lf 57727112224777) (lf 85769960357916) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133264076821) (lf 630578720997998600) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676557187077582389332) (lf 972852292208951304) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 89620667088924) (lf 8560280150977884684358) (lf 89620667088924) (lf 89620667088924))))) (node (node (node (node (lf 1138823) (lf 95668450738216) (lf 9003056064037875679324) (lf 1138823)) (node (lf 33538124898341) (lf 9297996768450533867548) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510599237829) (lf 990866691188293640) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872528070710259515480) (lf 7969732107153134878732) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 80999653353768227677749252) (lf 119857706909748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1531963) (lf 1008922871206674472) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 1004400584578973734) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952545) (lf 8117450179329202356244) (lf 17248952545) (lf 17248952545))) (node (node (lf 14295408787) (lf 117658683899990) (lf 14295408787) (lf 14295408787)) (node (lf 963883583311200390) (lf 963864886311043116) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990819) (lf 1044943972181205062) (lf 1990819) (lf 1990819)) (node (lf 3375433) (lf 972867685371740196) (lf 3375433) (lf 3375433))) (node (node (lf 1237135) (lf 954842291477315600) (lf 1237135) (lf 1237135)) (node (lf 7583965263) (lf 8855401038958056620110) (lf 7583965263) (lf 7583965263)) (node (lf 2072749) (lf 9002677715489687502856) (lf 2072749) (lf 2072749)) (node (lf 3539325) (lf 882808886426894396) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483134469) (lf 10939727912) (lf 2483134469) (lf 2483134469)) (node (lf 12684992653) (lf 981870488727535644) (lf 12684992653) (lf 12684992653)) (node (lf 1761367) (lf 909804096918732812) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 882782498147827724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301739535) (lf 131952334995510) (lf 5301739535) (lf 5301739535)) (node (lf 1126003273486385306) (lf 131949449314344) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101305045) (lf 1004411579963850794) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 8560262109091584475156) (lf 3178773) (lf 3178773))) (node (node (lf 1220745) (lf 1135030264486920288) (lf 1220745) (lf 1220745)) (node (lf 5436383241) (lf 8855364992568851546158) (lf 5436383241) (lf 5436383241)) (node (lf 1876133) (lf 115455096930384) (lf 1876133) (lf 1876133)) (node (lf 3424597) (lf 8560181054193896308774) (lf 3424597) (lf 3424597))) (node (node (lf 29140078370853) (lf 9298086833846011674640) (lf 29140078370853) (lf 29140078370853)) (node (lf 102157552558725185994768402) (lf 8855419056655101018196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 8560036922513145774088) (lf 1974385) (lf 1974385)) (node (lf 107212047810576) (lf 9002902928456405270596) (lf 107212047810576) (lf 107212047810576)))) (node (node (node (lf 2617319431) (lf 1080958479508570156) (lf 2617319431) (lf 2617319431)) (node (lf 3154452497) (lf 1080958476085461032) (lf 3154452497) (lf 3154452497)) (node (lf 53332287348821) (lf 1004393986301149204) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664395965) (lf 6272631656766815633428) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5435957257) (lf 107214866939962) (lf 5435957257) (lf 5435957257)) (node (lf 16980091053) (lf 981879282806980652) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 1044957721042681906) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 7305676355290286866468) (lf 3326245) (lf 3326245))) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519691862294538) (lf 963886874261880884) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15503777959) (lf 1098993765584724050) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 7305793452179133595690) (lf 3408225) (lf 3408225))) (node (node (lf 95668720124038) (lf 1008885489422041104) (lf 95668720124038) (lf 95668720124038)) (node (lf 51133264076883) (lf 8855446081551400173658) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880243) (lf 882780299124572168) (lf 16577880243) (lf 16577880243)) (node (lf 1080971122617221136) (lf 9003056050843736145988) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 9731907717) (lf 981891932828155950) (lf 9731907717) (lf 9731907717)) (node (lf 33538661834789) (lf 131948911951912) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 1044957719029415956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 9002776801278559600660) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 963886879429279828) (lf 14161191059) (lf 14161191059)) (node (lf 1663171) (lf 837764096744439852) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 122608700489796) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 7231970443788607258660) (lf 3506487) (lf 3506487))) (node (node (lf 121506572181645) (lf 6862963493724590800912) (lf 121506572181645) (lf 121506572181645)) (node (lf 14832672909) (lf 1008922871206674486) (lf 14832672909) (lf 14832672909)) (node (lf 1925323) (lf 6272523563778688778248) (lf 1925323) (lf 1925323)) (node (lf 3309941) (lf 7969840214434912895026) (lf 3309941) (lf 3309941))) (node (node (lf 32438613270539) (lf 774704901438930972) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327672045637) (lf 1004392885984198664) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 9002956938666584981512) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 927848736091652124) (lf 1044950569250865232) (lf 927848736091652124) (lf 927848736091652124)))))) (node (node (node (node (node (lf 155653) (lf 981870486713819164) (lf 1044956066809086032) (lf 155653)) (node (lf 96218878664843) (lf 8264916049926136627228) (lf 96218878664843) (lf 96218878664843)) (node (lf 102762974726248130400632852) (lf 1004410478170505224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138554908639444) (lf 7231790286609372577804) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 5033287691) (lf 95668451344430) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 963872580610506792) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855771) (lf 1004406082002976804) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 7969795161945964691476) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 1080980469741125716) (lf 14161436819) (lf 14161436819)) (node (lf 1026937276495052932) (lf 8855364991469339918380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 1044942872669577284) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 9002857874867945439268) (lf 3506491) (lf 3506491))) (node (node (lf 990895282651873428) (lf 8855211853688846254096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 61028197556295) (lf 981886981401952314) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 7969624018563054534664) (lf 15772246187) (lf 15772246187)) (node (lf 3449251) (lf 8117459203021131530290) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 102265520603176) (lf 1335435) (lf 1335435)) (node (lf 4094009357) (lf 8043735265026314502172) (lf 4094009357) (lf 4094009357)) (node (lf 134704738771093) (lf 1099000913752653832) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615707) (lf 7305676342096147333132) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887652997286160605188) (lf 131954482479156) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 94905178124558541550665754) (lf 1008923970718318632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 91265841102886) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 7748542319452104507412) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1008926176385433690) (lf 1237015) (lf 1237015)) (node (lf 5973270597) (lf 1008900882584829996) (lf 5973270597) (lf 5973270597)) (node (lf 7047258181) (lf 122609103142986) (lf 7047258181) (lf 7047258181)) (node (lf 3260747) (lf 8560262117887677497380) (lf 3260747) (lf 3260747))) (node (node (lf 6509830173) (lf 1134986279256490000) (lf 6509830173) (lf 6509830173)) (node (lf 7584096337) (lf 9298140911126400680014) (lf 7584096337) (lf 7584096337)) (node (lf 7449731119) (lf 7231862342004387381256) (lf 7449731119) (lf 7449731119)) (node (lf 3506559) (lf 990895278289190972) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9463472261) (lf 878297596391964716) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 9298239962830412316700) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 1004418175020449804) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 7969885229540465754124) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892722831) (lf 927843788759089210) (lf 13892722831) (lf 13892722831)) (node (lf 68723570860085) (lf 6862972516317008347180) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832803997) (lf 1044957720505810986) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 6567788577942053109796) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 138549404860536) (lf 1269787) (lf 1269787)) (node (lf 5973352457) (lf 1008901982096457774) (lf 5973352457) (lf 5973352457)) (node (lf 7047274567) (lf 122610311200848) (lf 7047274567) (lf 7047274567)) (node (lf 3490135) (lf 8560262118987189125158) (lf 3490135) (lf 3490135))) (node (node (lf 88255274414894044026257412) (lf 954842293893496848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 133605092925651) (lf 9298167936022699835476) (lf 133605092925651) (lf 133605092925651)) (node (lf 17248952553) (lf 765686708812726280) (lf 17248952553) (lf 17248952553)) (node (lf 927831143100301328) (lf 1044942872669454404) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 10134560903) (lf 95668450787374) (lf 10134560903) (lf 10134560903)) (node (lf 7583670289) (lf 837765192095219752) (lf 7583670289) (lf 7583670289)) (node (lf 8120901719) (lf 1004411578487455764) (lf 8120901719) (lf 8120901719)) (node (lf 1056863) (lf 738671708118220820) (lf 1056863) (lf 1056863))) (node (node (lf 9731948680) (lf 963883580894396494) (lf 9731948680) (lf 9731948680)) (node (lf 516151) (lf 837764092583657516) (lf 516151) (lf 516151)) (node (lf 106389051217826615441096736) (lf 103360469008444) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3244331) (lf 8117333094534983532580) (lf 3244331) (lf 3244331))) (node (node (lf 51129505521685) (lf 837748699420753936) (lf 51129505521685) (lf 51129505521685)) (node (lf 15772377291) (lf 1008923970718318644) (lf 15772377291) (lf 15772377291)) (node (lf 7584161833) (lf 1044957723592818776) (lf 7584161833) (lf 7584161833)) (node (lf 3539297) (lf 7969885246033140170794) (lf 3539297) (lf 3539297))) (node (node (lf 22542605918217) (lf 774704900767809564) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045651) (lf 1135026961187274842) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 891787498379329544) (lf 2007157) (lf 2007157)) (node (lf 89620666974236) (lf 1044943972181082182) (lf 89620666974236) (lf 89620666974236))))) (node (node (node (node (lf 286739) (lf 1080953531236483100) (lf 8560262143176444936274) (lf 286739)) (node (lf 8633859947400709554314) (lf 8855220867485170778140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530389) (lf 1004413776705437704) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 9002677717688710758412) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 13086670900) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 954876376337989672) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 90166329475108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 7969840197942238478356) (lf 8658067553) (lf 8658067553))) (node (node (lf 46732801187861) (lf 1135023667417153620) (lf 46732801187861) (lf 46732801187861)) (node (lf 5839052807) (lf 8265096202707324796972) (lf 5839052807) (lf 5839052807)) (node (lf 1990887) (lf 1004413780866187334) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 8560172045895129923620) (lf 3178821) (lf 3178821))) (node (node (lf 270351) (lf 7600842263873569800208) (lf 270351) (lf 270351)) (node (lf 131405532684431) (lf 7896161339924160348238) (lf 131405532684431) (lf 131405532684431)) (node (lf 1925293) (lf 6051198663690790535176) (lf 1925293) (lf 1925293)) (node (lf 3187075) (lf 1098976173398556722) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 117658683621416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 9298113862040845713436) (lf 11611234469) (lf 11611234469)) (node (lf 134704470204565) (lf 1004393985764278284) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599019) (lf 9002776796880513089548) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537279629) (lf 107214866432054) (lf 10537279629) (lf 10537279629)) (node (lf 138001394393267) (lf 1008926169741606952) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305051) (lf 1004421475300212774) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 990873288056635412) (lf 3318163) (lf 3318163))) (node (node (lf 1761431) (lf 1135026963804553306) (lf 1761431) (lf 1761431)) (node (lf 7047094343) (lf 1135001672419835948) (lf 7047094343) (lf 7047094343)) (node (lf 6778560549) (lf 1004421477716131914) (lf 6778560549) (lf 6778560549)) (node (lf 3457359) (lf 9003056033251550101540) (lf 3457359) (lf 3457359))) (node (node (lf 352291) (lf 8855274904083629555728) (lf 352291) (lf 352291)) (node (lf 12396716473473078771728) (lf 1080977168320561230) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194287) (lf 8560027915313891016712) (lf 16175194287) (lf 16175194287)) (node (lf 878287698908119056) (lf 8560280145480326545468) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 10000375941) (lf 837764099630121004) (lf 10000375941) (lf 10000375941)) (node (lf 130853629149350) (lf 94561624227880) (lf 130853629149350) (lf 130853629149350)) (node (lf 118211661586583) (lf 1004423672578670604) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599029) (lf 990868890010124300) (lf 16980599029) (lf 16980599029))) (node (node (lf 13892706439) (lf 963872585778118714) (lf 13892706439) (lf 13892706439)) (node (lf 68723570810909) (lf 8855220876281263800364) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 1004411580500721714) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 747687703466000420) (lf 3408159) (lf 3408159))) (node (node (lf 10537361555) (lf 6420169578360718196752) (lf 10537361555) (lf 10537361555)) (node (lf 12101532535097922191368) (lf 1080966172666970164) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16577798375) (lf 134155384815696) (lf 16577798375) (lf 16577798375)) (node (lf 3490139) (lf 7453286339975785627690) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 8855401004873196158992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 133605361377491) (lf 981902374564741206) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 7231970428395444469768) (lf 7852679219) (lf 7852679219)) (node (lf 963859940119330832) (lf 8560235113882099269700) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 13355835527) (lf 837765199141748782) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 1080959575597105192) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120967257) (lf 122605479264276) (lf 8120967257) (lf 8120967257)) (node (lf 974959) (lf 9002749779680795328532) (lf 974959) (lf 974959))) (node (node (lf 5570207763) (lf 1008919577168183374) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 1008900880973873196) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942040) (lf 1004423675799896124) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162419) (lf 7231925407792333471780) (lf 3162419) (lf 3162419))) (node (node (lf 51131384569869) (lf 1008885487810969616) (lf 51131384569869) (lf 51131384569869)) (node (lf 14832722117) (lf 1135026961187029044) (lf 14832722117) (lf 14832722117)) (node (lf 131957033582820) (lf 1044957723861254236) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342691) (lf 990885382684540970) (lf 3342691) (lf 3342691))) (node (node (lf 57727112241161) (lf 963856087935942684) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158293) (lf 1135039055815180400) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306044981) (lf 9002902895471056437256) (lf 66528306044981) (lf 66528306044981)) (node (lf 878297595318222876) (lf 8117540278809540624454) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 1204357) (lf 1135014318951071772) (lf 8560280160873489334360) (lf 1204357)) (node (lf 3020251173) (lf 1080949679992504348) (lf 3020251173) (lf 3020251173)) (node (lf 134704470319301) (lf 1004418174752014344) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077785) (lf 7231862344203410636812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624500363) (lf 116561319460916) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 1080977167783411752) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 68725987057755) (lf 1004423674189283364) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 882786896194338836) (lf 17249050865) (lf 17249050865))) (node (node (lf 83418980840616371454885892) (lf 1008923977362178134) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 118211393151111) (lf 8043744281021662281772) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925315) (lf 972886377539240006) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 8117459195324550135844) (lf 3342661) (lf 3342661))) (node (node (lf 1269911) (lf 783705508053106704) (lf 1269911) (lf 1269911)) (node (lf 1071978770998018190) (lf 9298113889528636407886) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980517037) (lf 666607517010395144) (lf 16980517037) (lf 16980517037)) (node (lf 3416479) (lf 8560280139982768406578) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 123158389325864) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 963856090218020892) (lf 103915460010125) (lf 103915460010125)) (node (lf 9002984002601856041108) (lf 1004406080392364044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315707) (lf 7969840193544191967244) (lf 16846315707) (lf 16846315707))) (node (node (lf 6346382602072256233604) (lf 117660831105078) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846779546229620890) (lf 1080987063388209192) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16980353243) (lf 1004400584847409194) (lf 16980353243) (lf 16980353243)) (node (lf 3260685) (lf 8117513229723985657876) (lf 3260685) (lf 3260685))) (node (node (lf 14563860629) (lf 123156242038880) (lf 14563860629) (lf 14563860629)) (node (lf 7047012361) (lf 95665565106222) (lf 7047012361) (lf 7047012361)) (node (lf 15638241445) (lf 1044957722653294666) (lf 15638241445) (lf 15638241445)) (node (lf 3195219) (lf 7748515307749944885286) (lf 3195219) (lf 3195219))) (node (node (lf 1400995) (lf 8265069165716397735952) (lf 1400995) (lf 1400995)) (node (lf 63228026216531) (lf 963886876543598676) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023)) (node (lf 878296495001272336) (lf 7748524331441874059332) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 13221666949) (lf 981879287706239020) (lf 13221666949) (lf 13221666949)) (node (lf 3154485289) (lf 963864884028997672) (lf 3154485289) (lf 3154485289)) (node (lf 9076798002144061472918) (lf 1099000914021089292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249050813) (lf 8560262104693537964044) (lf 17249050813) (lf 17249050813))) (node (node (lf 1140957193) (lf 1008913531397734458) (lf 1140957193) (lf 1140957193)) (node (lf 16980091067) (lf 837764092583641132) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 1004421476105519154) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 6567806592340562624548) (lf 3227941) (lf 3227941))) (node (node (lf 12550627475) (lf 7822122127965194256400) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 1008919572671742004) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 1004423677276291154) (lf 16040911015) (lf 16040911015)) (node (lf 3342685) (lf 7305757423382114566186) (lf 3342685) (lf 3342685))) (node (node (lf 56628540153895) (lf 981863891657768976) (lf 56628540153895) (lf 56628540153895)) (node (lf 8929206032956583854226) (lf 9298167937122211463254) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662547) (lf 8560136001704948105224) (lf 16443662547) (lf 16443662547)) (node (lf 1008895936393117712) (lf 9002983993249698086980) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 1122313) (lf 954870335063883822) (lf 1122313) (lf 1122313)) (node (lf 133053390676130) (lf 116553870114856) (lf 133053390676130) (lf 133053390676130)) (node (lf 15101272277) (lf 1004421474092253204) (lf 15101272277) (lf 15101272277)) (node (lf 2105591) (lf 7748380189865518874644) (lf 2105591) (lf 2105591))) (node (node (lf 10134659219) (lf 113262784872526) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 7822257251347178405932) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1004411581708681284) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 8117369123332002562084) (lf 3359031) (lf 3359031))) (node (node (lf 121506572230805) (lf 6420241635954756255760) (lf 121506572230805) (lf 121506572230805)) (node (lf 14832722061) (lf 131949449314356) (lf 14832722061) (lf 14832722061)) (node (lf 1925227) (lf 1099005867393450088) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 8560262121186212380714) (lf 3482023) (lf 3482023))) (node (node (lf 7046766601) (lf 1134992876326158364) (lf 7046766601) (lf 7046766601)) (node (lf 64327403610181) (lf 1004379691844468744) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434528969722038816768052) (lf 990866690986868744) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 107212853133340) (lf 9003056051943247773766) (lf 107212853133340) (lf 107212853133340))))) (node (node (node (node (lf 1204359) (lf 10939170856) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 7822347314543632957468) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007239381) (lf 1004423672310235144) (lf 134705007239381) (lf 134705007239381)) (node (lf 13872496543863466164312) (lf 8560027917512914272268) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9887580933094851559428) (lf 119859854393396) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33539064487979) (lf 1080980466318344232) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 1004406082137194534) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105585) (lf 9002893894868871446548) (lf 2105585) (lf 2105585))) (node (node (lf 10537312389) (lf 117660831383638) (lf 10537312389) (lf 10537312389)) (node (lf 1035941177349128326) (lf 8265123224305089069100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1597603) (lf 1044957722384859206) (lf 1597603) (lf 1597603)) (node (lf 3457353) (lf 990882084149657636) (lf 3457353) (lf 3457353))) (node (node (lf 1826967) (lf 963849490866274320) (lf 1826967) (lf 1826967)) (node (lf 5436465169) (lf 963883578008715342) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063198040236) (lf 6125057697579801018376) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3359103) (lf 8117450201319434911804) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630618117) (lf 13087211560) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 9298140883638609985564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106587207) (lf 1004413776973873164) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 7969876222341210996748) (lf 2072701) (lf 2072701))) (node (node (lf 5301985295) (lf 131954482479158) (lf 5301985295) (lf 5301985295)) (node (lf 1126002723126591642) (lf 1135039055815114792) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218709) (lf 93464864358442) (lf 139103322218709) (lf 139103322218709)) (node (lf 3227925) (lf 9002983966861419020308) (lf 3227925) (lf 3227925))) (node (node (lf 14563844233) (lf 131952335061104) (lf 14563844233) (lf 14563844233)) (node (lf 7047159877) (lf 927837188803641390) (lf 7047159877) (lf 7047159877)) (node (lf 16443547845) (lf 122609640030288) (lf 16443547845) (lf 16443547845)) (node (lf 3490133) (lf 1044926379995037734) (lf 3490133) (lf 3490133))) (node (node (lf 88253503491431971867082756) (lf 7896161305839299887120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 102158438002440724053245970) (lf 981901275053113428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584211049) (lf 9002758780282980319240) (lf 7584211049) (lf 7584211049)) (node (lf 89619861782544) (lf 7969903274725300846660) (lf 89619861782544) (lf 89619861782544)))) (node (node (node (lf 4764803079) (lf 1080971124496269356) (lf 4764803079) (lf 4764803079)) (node (lf 7583686697) (lf 94566053412904) (lf 7583686697) (lf 7583686697)) (node (lf 5973401685) (lf 1004396185324437524) (lf 5973401685) (lf 5973401685)) (node (lf 16980353213) (lf 6567779561946705330196) (lf 16980353213) (lf 16980353213))) (node (node (lf 79724190736521) (lf 1135009371618508858) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091037) (lf 1008900880973856812) (lf 16980091037) (lf 16980091037)) (node (lf 1827023) (lf 1099000916571226162) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 7453250307880231714852) (lf 3162407) (lf 3162407))) (node (node (lf 14698373275) (lf 774698303698042896) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 981901273039798324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 1099000918718709842) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 882798990822244394) (lf 3440993) (lf 3440993))) (node (node (lf 126455515504802) (lf 9298167898639304491024) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933972369477) (lf 1008926171352268890) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 7748515291257270468616) (lf 16846315731) (lf 16846315731)) (node (lf 89619862323216) (lf 7969903275824812474438) (lf 89619862323216) (lf 89619862323216)))) (node (node (node (lf 79174032212100) (lf 1008901984982138926) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538661834773) (lf 8053489704) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 1098959680724262932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 6936777493816350752788) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 963886881576763476) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 9297996777246626889772) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1004418178778546244) (lf 942187) (lf 942187)) (node (lf 3522871) (lf 7305757420083579682852) (lf 3522871) (lf 3522871))) (node (node (lf 121508719730837) (lf 7600833256674315042832) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613965) (lf 1008923970718318646) (lf 1613965) (lf 1613965)) (node (lf 1925291) (lf 6936606350433440595976) (lf 1925291) (lf 1925291)) (node (lf 3252619) (lf 8560136024794692288562) (lf 3252619) (lf 3252619))) (node (node (lf 58827831877675) (lf 6862963500321660567580) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995510293) (lf 1004393985495842824) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908754148) (lf 8560262102494514708488) (lf 138554908754148) (lf 138554908754148)) (node (lf 954852741669879836) (lf 1098993765584617552) (lf 954852741669879836) (lf 954852741669879836)))))) (node (node (node (node (node (lf 286725) (lf 981874339434151964) (lf 1098999263142838352) (lf 286725)) (node (lf 102815948431499) (lf 8855211860285916020764) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510599237843) (lf 891787499385962504) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023543) (lf 666609716033650700) (lf 2023543) (lf 2023543))) (node (node (lf 5033517067) (lf 107214061633582) (lf 5033517067) (lf 5033517067)) (node (lf 33538661720085) (lf 1008908577555300392) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 1004410480049553444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058960071049438) (lf 8560090972305744085012) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1220629) (lf 1080980471888609364) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 927836089292013612) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1044957722250641476) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 7305793448880598712356) (lf 3522875) (lf 3522875))) (node (node (lf 990895282651873420) (lf 774698308798349328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 100949364644900102929432590) (lf 9298140900131284402234) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517099) (lf 8117197971152999383048) (lf 16980517099) (lf 16980517099)) (node (lf 3473785) (lf 9002902918560800620594) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597579) (lf 107214866432040) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 8265096193911231774748) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007206597) (lf 666609717040283660) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 765688907835981836) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321394720907) (lf 138549404860468) (lf 86321394720907) (lf 86321394720907)) (node (lf 94905178124558541550600218) (lf 1080981565829988392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 122606687223846) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3219847) (lf 9002920916466635718676) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 1080983768276009050) (lf 5838921751) (lf 5838921751)) (node (lf 7047012421) (lf 9298167914032467279916) (lf 7047012421) (lf 7047012421)) (node (lf 7047258149) (lf 945866978798223434) (lf 7047258149) (lf 7047258149)) (node (lf 3342667) (lf 9002983975657512042532) (lf 3342667) (lf 3342667))) (node (node (lf 6509830161) (lf 963849490866290704) (lf 6509830161) (lf 6509830161)) (node (lf 6510223377) (lf 8855446074954330406990) (lf 6510223377) (lf 6510223377)) (node (lf 16175194347) (lf 7305649318299359805448) (lf 16175194347) (lf 16175194347)) (node (lf 3539327) (lf 1044938474622943292) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000343173) (lf 94568939159596) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 1134992876326813724) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415303) (lf 972854491702034444) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227422780) (lf 8560181039900245147660) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11745222795) (lf 927848738104918074) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860061) (lf 7822203208151649861676) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 1099000916034355242) (lf 139103053717661) (lf 139103053717661)) (node (lf 3391773) (lf 6936723459416915230756) (lf 3391773) (lf 3391773))) (node (node (lf 3959660571) (lf 138551552344184) (lf 3959660571) (lf 3959660571)) (node (lf 7047094281) (lf 9298167915131978907694) (lf 7047094281) (lf 7047094281)) (node (lf 7047274535) (lf 127550328922192) (lf 7047274535) (lf 7047274535)) (node (lf 3359067) (lf 9002983976757023670310) (lf 3359067) (lf 3359067))) (node (node (lf 94569074278532) (lf 9298113855443775946768) (lf 94569074278532) (lf 94569074278532)) (node (lf 118211795902611) (lf 9298239993616737894484) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541480) (lf 8560054936911655288840) (lf 140753663541480) (lf 140753663541480)) (node (lf 927848735286345744) (lf 1098986069003206724) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 11208302727) (lf 107214061076526) (lf 11208302727) (lf 11208302727)) (node (lf 7583637521) (lf 927837185984806952) (lf 7583637521) (lf 7583637521)) (node (lf 6510288981) (lf 909808494965243924) (lf 6510288981) (lf 6510288981)) (node (lf 1007735) (lf 7969732111551181389844) (lf 1007735) (lf 1007735))) (node (node (lf 9731932296) (lf 963883583041880142) (lf 9731932296) (lf 9731932296)) (node (lf 516143) (lf 927836086473244716) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537184) (lf 122608163618876) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326251) (lf 8560054952304818077732) (lf 3326251) (lf 3326251))) (node (node (lf 33537050976269) (lf 927820693310341136) (lf 33537050976269) (lf 33537050976269)) (node (lf 14698504331) (lf 1080981565829988404) (lf 14698504331) (lf 14698504331)) (node (lf 8121032745) (lf 1098997064119607384) (lf 8121032745) (lf 8121032745)) (node (lf 3162467) (lf 8560181056392919564330) (lf 3162467) (lf 3162467))) (node (node (lf 57727112241189) (lf 783712100156768284) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995624981) (lf 1080987063925211232) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306159669) (lf 7748524298456525225992) (lf 66528306159669) (lf 66528306159669)) (node (lf 107212853018652) (lf 1098987168514834502) (lf 107212853018652) (lf 107212853018652))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971123422527516) (lf 9002984000946279481426) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 954848888547082268) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330785989) (lf 74773166686216) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 6272631652368769122316) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624254603) (lf 107214866432052) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950764785700) (lf 963883575726948392) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9224371956382669815962) (lf 122606553006116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034801) (lf 9002857866071852417044) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182836931262867980292) (lf 981902377450422358) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 56630687948871) (lf 8855392013067104190508) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 108858027147334) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 9002893903664964468772) (lf 3227973) (lf 3227973))) (node (node (lf 221207) (lf 7895990169053459496976) (lf 221207) (lf 221207)) (node (lf 1071978770998051014) (lf 8043735292514105196622) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974501) (lf 6567707497755597504520) (lf 1974501) (lf 1974501)) (node (lf 3219847) (lf 8117540267814424346674) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 117660831105064) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 8043744272225569259548) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002018649834406084) (lf 765688908842614796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980599003) (lf 7231970430594467725324) (lf 16980599003) (lf 16980599003))) (node (node (lf 11611021453) (lf 113260637044790) (lf 11611021453) (lf 11611021453)) (node (lf 103916399583387) (lf 1080983764853276712) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 1004423674323501094) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 1044916484390387732) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 1135026965952036954) (lf 14429642899) (lf 14429642899)) (node (lf 5436399625) (lf 927837185984856110) (lf 5436399625) (lf 5436399625)) (node (lf 1908965) (lf 990902975072010314) (lf 1908965) (lf 1908965)) (node (lf 3490127) (lf 9002812839971183280166) (lf 3490127) (lf 3490127))) (node (node (lf 417827) (lf 7822347307946563190800) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 1135020364117508174) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 9002749773083725561864) (lf 16040943823) (lf 16040943823)) (node (lf 89619861667856) (lf 9003002003250161090620) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 11074117765) (lf 927848737165393964) (lf 11074117765) (lf 11074117765)) (node (lf 130853629149326) (lf 837764092583575592) (lf 130853629149326) (lf 130853629149326)) (node (lf 9076798002144061571270) (lf 1044912086343999500) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598973) (lf 1044912086343876620) (lf 16980598973) (lf 16980598973))) (node (node (lf 13892968591) (lf 963877535123947578) (lf 13892968591) (lf 13892968591)) (node (lf 68723570745373) (lf 783720901215895596) (lf 68723570745373) (lf 68723570745373)) (node (lf 794719) (lf 1004413779524010034) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 7969741127546529169444) (lf 3490079) (lf 3490079))) (node (node (lf 10537361547) (lf 702640710196887568) (lf 10537361547) (lf 10537361547)) (node (lf 12101532535098593296392) (lf 102262634922036) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 15638257863) (lf 972892974609006674) (lf 15638257863) (lf 15638257863)) (node (lf 3178845) (lf 7748434245155675324458) (lf 3178845) (lf 3178845))) (node (node (lf 1368103) (lf 963849493148254224) (lf 1368103) (lf 1368103)) (node (lf 8929206034056162730178) (lf 9298140915524447191126) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 846751502105542664) (lf 7718199347) (lf 7718199347)) (node (lf 963877532305375248) (lf 9002956971651933814852) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 11208417415) (lf 878304193596047406) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319405306755432466) (lf 95665565057064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709622509781) (lf 945837291984273428) (lf 123709622509781) (lf 123709622509781)) (node (lf 974943) (lf 7231871355800711905300) (lf 974943) (lf 974943))) (node (node (lf 5570224147) (lf 1008919579315667022) (lf 5570224147) (lf 5570224147)) (node (lf 565315) (lf 1080958476085542956) (lf 565315) (lf 565315)) (node (lf 123709958095064) (lf 1044957721713770556) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375413) (lf 7305712384087305895972) (lf 3375413) (lf 3375413))) (node (node (lf 85837127663781805736280084) (lf 1080943082922639376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663173) (lf 1080987063388209204) (lf 1663173) (lf 1663173)) (node (lf 15638249700) (lf 1098999263142862940) (lf 15638249700) (lf 15638249700)) (node (lf 3285391) (lf 1044928579018293290) (lf 3285391) (lf 3285391))) (node (node (lf 2751766537) (lf 1008892084880736284) (lf 2751766537) (lf 2751766537)) (node (lf 51133264076869) (lf 122608163479612) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528305913909) (lf 909801896888844296) (lf 66528305913909) (lf 66528305913909)) (node (lf 89620667072540) (lf 8560262136579375169606) (lf 89620667072540) (lf 89620667072540))))) (node (node (node (node (lf 1335429) (lf 94568939094056) (lf 9003002018643323879512) (lf 1335429)) (node (lf 4094009387) (lf 85769960456220) (lf 4094009387) (lf 4094009387)) (node (lf 117112149942421) (lf 972852292678778888) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445950943320) (lf 7305649320498383061004) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1155085) (lf 117658683621428) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 113257751363624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555816989) (lf 1044957720103157796) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050849) (lf 7748515297854340235284) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182981059645553156100) (lf 1080981569252753494) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 127007486173319) (lf 8265105209906579554348) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925283) (lf 1004421477447696454) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 8560181053094384680996) (lf 3162439) (lf 3162439))) (node (node (lf 1269903) (lf 9297942718657935556624) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 8043744299713359953998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974445) (lf 7748299118475156291592) (lf 1974445) (lf 1974445)) (node (lf 3441021) (lf 9003001997752602951730) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630585349) (lf 131952334995496) (lf 4630585349) (lf 4630585349)) (node (lf 12684992677) (lf 8265123215508996046876) (lf 12684992677) (lf 12684992677)) (node (lf 9003002017000365523092) (lf 1004410478438940684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250203) (lf 8560136003903971360780) (lf 16846250203) (lf 16846250203))) (node (node (lf 1171471) (lf 119859854393398) (lf 1171471) (lf 1171471)) (node (lf 1126003273486450858) (lf 123153356161064) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832853149) (lf 1004406082405629994) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 9002956945263654748180) (lf 3293453) (lf 3293453))) (node (node (lf 1237129) (lf 123158389522528) (lf 1237129) (lf 1237129)) (node (lf 5973352517) (lf 1008901980485500974) (lf 5973352517) (lf 5973352517)) (node (lf 2007269) (lf 1098989367538212938) (lf 2007269) (lf 2007269)) (node (lf 3227987) (lf 8560172046994641551398) (lf 3227987) (lf 3227987))) (node (node (lf 1466531) (lf 8855364976076177129488) (lf 1466531) (lf 1466531)) (node (lf 50033618214931) (lf 9298122900026426048596) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 747672310303211528) (lf 16040714415) (lf 16040714415)) (node (lf 878297594512916496) (lf 7969885260326791331908) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 13221798021) (lf 1008900885470511148) (lf 13221798021) (lf 13221798021)) (node (lf 3154485265) (lf 981879282806915112) (lf 3154485265) (lf 3154485265)) (node (lf 9076798001593970114710) (lf 1004392886789505044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549853) (lf 8560280119092047478796) (lf 16980549853) (lf 16980549853))) (node (node (lf 44531361882121) (lf 1080966176089964602) (lf 44531361882121) (lf 44531361882121)) (node (lf 139100906021021) (lf 927836086473228332) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 1004423675128807474) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 6936741473815424745508) (lf 3260709) (lf 3260709))) (node (node (lf 14698111123) (lf 8855139796094808195088) (lf 14698111123) (lf 14698111123)) (node (lf 58829979607051) (lf 1080977167783411764) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781959) (lf 1044950569250971730) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 846770193803214890) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 9298140877041540218896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206034056095482002) (lf 1080981566367072342) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 9002857859474782650376) (lf 16443662515) (lf 16443662515)) (node (lf 1008913528579162128) (lf 8560280149878373056580) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 2751602697) (lf 963877534318641198) (lf 2751602697) (lf 2751602697)) (node (lf 133052920774802) (lf 117653515960360) (lf 133052920774802) (lf 133052920774802)) (node (lf 123159866687700) (lf 1004423673115541524) (lf 123159866687700) (lf 123159866687700)) (node (lf 2105583) (lf 7969741118750436147220) (lf 2105583) (lf 2105583))) (node (node (lf 10403094675) (lf 1135020366734786638) (lf 10403094675) (lf 10403094675)) (node (lf 1614019) (lf 8264979109117012951084) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1004413780731969604) (lf 876645) (lf 876645)) (node (lf 3408183) (lf 8560090981101837107236) (lf 3408183) (lf 3408183))) (node (node (lf 103914386186381) (lf 774698304234946576) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663117) (lf 1135039055815114804) (lf 1663117) (lf 1663117)) (node (lf 7181262891) (lf 5460866824533992112136) (lf 7181262891) (lf 7181262891)) (node (lf 3178869) (lf 9002983978956046925866) (lf 3178869) (lf 3178869))) (node (node (lf 1400875) (lf 6420241642551826022428) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 666607518017028104) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676543674628493180980) (lf 1044909887320621064) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 837759151358033948) (lf 990902974870585418) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 1335431) (lf 13086654504) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 8043708243428550230044) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510599237781) (lf 1044909887320743944) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872528070710259417176) (lf 9002749775282748817420) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 9887652990688889487364) (lf 123156241842228) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 67623924949035) (lf 116556286296104) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 882796792805621798) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105569) (lf 7748524305053594992660) (lf 2105569) (lf 2105569))) (node (node (lf 14295474325) (lf 1135024764781297750) (lf 14295474325) (lf 14295474325)) (node (lf 1035945575395639430) (lf 8855419034664868462636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1098987168514957382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490121) (lf 1044925280483409956) (lf 3490121) (lf 3490121))) (node (node (lf 1826959) (lf 1008885487811067920) (lf 1826959) (lf 1826959)) (node (lf 62128917192783) (lf 9298122896727891165262) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 6272631650169745866760) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 8560172059089269456956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 138549404860456) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 76972189941772) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329235005) (lf 8117450174931155845132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956875) (lf 10939727926) (lf 9731956875) (lf 9731956875)) (node (lf 1548349) (lf 138546787581992) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1004421475568648234) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 8560280123490093989908) (lf 3277077) (lf 3277077))) (node (node (lf 1777813) (lf 131954482544752) (lf 1777813) (lf 1777813)) (node (lf 5973254153) (lf 8265096203806836424750) (lf 5973254153) (lf 5973254153)) (node (lf 16443547813) (lf 118753631862864) (lf 16443547813) (lf 16443547813)) (node (lf 3359063) (lf 7969939287029645459494) (lf 3359063) (lf 3359063))) (node (node (lf 88255274414894044227608610) (lf 8043735258429244735504) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 102158438020455122562727954) (lf 9298140914424935563348) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584161873) (lf 6936741458422261956616) (lf 7584161873) (lf 7584161873)) (node (lf 107212047826960) (lf 9002920942854914785348) (lf 107212047826960) (lf 107212047826960)))) (node (node (node (lf 4764852231) (lf 94568939716652) (lf 4764852231) (lf 4764852231)) (node (lf 7583686673) (lf 1135001672419213352) (lf 7583686673) (lf 7583686673)) (node (lf 66526426882133) (lf 1004400583371014164) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513900345000124) (lf 6936714443421567451156) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 79724123619464) (lf 1135014320964337722) (lf 79724123619464) (lf 79724123619464)) (node (lf 139100905906333) (lf 1080958476085526572) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 1004410481660166204) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 765702101975515172) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 783705503087001616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698537163) (lf 1008922871206674484) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 990910671653404760) (lf 1908841) (lf 1908841)) (node (lf 3473761) (lf 7969876238833885413418) (lf 3473761) (lf 3473761))) (node (node (lf 1035923583015338118) (lf 1080943083460100112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327403610195) (lf 9298167939321234718810) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 7969876220142187741192) (lf 16846315699) (lf 16846315699)) (node (lf 107212048367632) (lf 945864778902536262) (lf 107212048367632) (lf 107212048367632)))) (node (node (node (lf 1138699) (lf 1008913530592428078) (lf 1138699) (lf 1138699)) (node (lf 64325524299827) (lf 138546787024936) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 1099000914557960212) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 7231925398996240449556) (lf 2056415) (lf 2056415))) (node (node (lf 14161207443) (lf 981901280086278228) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 7822347323339725979692) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 972885278027612228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 846766895268331556) (lf 3359035) (lf 3359035))) (node (node (lf 121508719730829) (lf 7822194185559232315408) (lf 121508719730829) (lf 121508719730829)) (node (lf 1810573) (lf 1080987063388209206) (lf 1810573) (lf 1810573)) (node (lf 16040943787) (lf 7231754255613330292744) (lf 16040943787) (lf 16040943787)) (node (lf 3375481) (lf 9002857882564526833714) (lf 3375481) (lf 3375481))) (node (node (lf 90068884478223274941366282) (lf 7822194192156302082076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045589) (lf 1004400582565707784) (lf 64327672045589) (lf 64327672045589)) (node (lf 138554908754132) (lf 8560280116893024223240) (lf 138554908754132) (lf 138554908754132)) (node (lf 954870333855924252) (lf 990910671452045392) (lf 954870333855924252) (lf 954870333855924252)))))) (node (node (node (node (node (lf 548869) (lf 981891931620196380) (lf 1099005860212703312) (lf 548869)) (node (lf 102816082649227) (lf 774704905868115996) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311307530437) (lf 1004411577682149384) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 1135002774548742190) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299813) (lf 1080966172666970152) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 1004411579561197604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 9002812830075578630164) (lf 8658067577) (lf 8658067577))) (node (node (lf 29139004465171) (lf 116561319755860) (lf 29139004465171) (lf 29139004465171)) (node (lf 5839118407) (lf 7896161321232462676012) (lf 5839118407) (lf 5839118407)) (node (lf 1876131) (lf 1098986069003329604) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 882795692287361060) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651824268) (lf 9297933711458680799248) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 131405532717255) (lf 8855446063959214129210) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974507) (lf 8559919828922833928200) (lf 1974507) (lf 1974507)) (node (lf 3506553) (lf 8117477217419641045042) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 113260637044776) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 8855392004271011168284) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 1004384090159480844) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 7969759128750899150860) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940491) (lf 138551552344116) (lf 9731940491) (lf 9731940491)) (node (lf 103916399648939) (lf 117655797940264) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839366271999406669852) (lf 1004418176765280294) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3285391) (lf 945837291111841812) (lf 3285391) (lf 3285391))) (node (node (lf 1237139) (lf 1080983770423492698) (lf 1237139) (lf 1237139)) (node (lf 4765294601) (lf 1080958476622889004) (lf 4765294601) (lf 4765294601)) (node (lf 7852564549) (lf 1004418179181199434) (lf 7852564549) (lf 7852564549)) (node (lf 3359055) (lf 8560280132286187012132) (lf 3359055) (lf 3359055))) (node (node (lf 303139) (lf 1008885487811084304) (lf 303139) (lf 303139)) (node (lf 7583965201) (lf 1008919574282502222) (lf 7583965201) (lf 7583965201)) (node (lf 16175194343) (lf 738665111048454152) (lf 16175194343) (lf 16175194343)) (node (lf 95668450910254) (lf 1098981670956695612) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 11074084997) (lf 94568939175980) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971407) (lf 783720896249823272) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441649815) (lf 1004421473555382284) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675216444) (lf 945832893065330700) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 13892706443) (lf 954865386523361338) (lf 13892706443) (lf 13892706443)) (node (lf 33538661785629) (lf 7895990184446622285868) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353181) (lf 1004406082942500914) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 7231871364596804927524) (lf 3522845) (lf 3522845))) (node (node (lf 6107144219) (lf 702640709391581200) (lf 6107144219) (lf 6107144219)) (node (lf 7047159817) (lf 1080959576134516782) (lf 7047159817) (lf 7047159817)) (node (lf 6912794663) (lf 127558314950736) (lf 6912794663) (lf 6912794663)) (node (lf 3391835) (lf 8560280133385698639910) (lf 3391835) (lf 3391835))) (node (node (lf 125355869642914) (lf 8043744265628499492880) (lf 125355869642914) (lf 125355869642914)) (node (lf 133605361361107) (lf 1135023662652391508) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 9002776794681489833992) (lf 1990771) (lf 1990771)) (node (lf 954852740864573456) (lf 7969939303522319876164) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 13355786375) (lf 95668450803758) (lf 13355786375) (lf 13355786375)) (node (lf 1369119578441187344) (lf 963865983540641832) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 66526963769429) (lf 1004413777510744084) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007727) (lf 8117306064141126238228) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 981897979403911246) (lf 1204243) (lf 1204243)) (node (lf 2105533) (lf 954857684640120876) (lf 2105533) (lf 2105533)) (node (lf 106390194929471084095471648) (lf 1004418178241675324) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359023) (lf 9002776810074652622884) (lf 3359023) (lf 3359023))) (node (node (lf 51129237020685) (lf 954842291477217296) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314800843) (lf 1008926169741606964) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582820) (lf 1099000919121363032) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260771) (lf 9002920928561263624234) (lf 3260771) (lf 3260771))) (node (node (lf 2751782921) (lf 85765531172892) (lf 2751782921) (lf 2751782921)) (node (lf 64327135158341) (lf 9298240000213807661152) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 7969885227341442498568) (lf 68727597867093) (lf 68727597867093)) (node (lf 878296495806578716) (lf 7969939304621831503942) (lf 878296495806578716) (lf 878296495806578716))))) (node (node (node (node (lf 1106053) (lf 107212853674012) (lf 8560280157574954451026) (lf 1106053)) (node (lf 8633913991695749628042) (lf 981870486713958428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206611) (lf 122604673957896) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 6567779557548658819084) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 113260637044788) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950764785684) (lf 981897974504865832) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810525) (lf 1004418176631062564) (lf 1810525) (lf 1810525)) (node (lf 8658034785) (lf 7305793440084505690132) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981046450943836164) (lf 981902379597906006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 98531217821735768159698950) (lf 954857687056285740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 122608834707526) (lf 1892515) (lf 1892515)) (node (lf 3260741) (lf 891802891542118436) (lf 3260741) (lf 3260741))) (node (node (lf 188431) (lf 8264925050528321617936) (lf 188431) (lf 188431)) (node (lf 999912930287337614) (lf 8265096221399022469198) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175112365) (lf 6936642379230459625480) (lf 16175112365) (lf 16175112365)) (node (lf 3375485) (lf 8560262125584258891826) (lf 3375485) (lf 3375485)))) (node (node (node (lf 872488965) (lf 119859854393384) (lf 872488965) (lf 872488965)) (node (lf 12684992683) (lf 8265105201110486532124) (lf 12684992683) (lf 12684992683)) (node (lf 8117540287063797563540) (lf 1004400582834143244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980598971) (lf 7305757406889440149516) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537246853) (lf 113262784528438) (lf 10537246853) (lf 10537246853)) (node (lf 138001394393259) (lf 119854821228584) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 1044957720237375526) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178765) (lf 1098959680724140052) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 1080987066810892384) (lf 14429642887) (lf 14429642887)) (node (lf 7047159879) (lf 1008901980485484590) (lf 7047159879) (lf 7047159879)) (node (lf 16443580645) (lf 1004423676739420234) (lf 16443580645) (lf 16443580645)) (node (lf 3211601) (lf 8560136018197622521894) (lf 3211601) (lf 3211601))) (node (node (lf 1351843) (lf 7896134284241535614992) (lf 1351843) (lf 1351843)) (node (lf 50033618231379) (lf 8043744303011894837332) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 6936723444023752441864) (lf 16040943791) (lf 16040943791)) (node (lf 107212047712272) (lf 9003056046445689634876) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 13221601413) (lf 954857689941966892) (lf 13221601413) (lf 13221601413)) (node (lf 130853629116558) (lf 927836086473162792) (lf 130853629116558) (lf 130853629116558)) (node (lf 8191327264458147414166) (lf 1044957718492545036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050869) (lf 1098955282677628940) (lf 17249050869) (lf 17249050869))) (node (node (lf 7600842263877932630150) (lf 981886984287633466) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685107373) (lf 9297942734051098345516) (lf 12685107373) (lf 12685107373)) (node (lf 778331) (lf 97862910869554) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 8560036937906308562980) (lf 3522847) (lf 3522847))) (node (node (lf 12550643867) (lf 702640710331105296) (lf 12550643867) (lf 12550643867)) (node (lf 12101532535098593280008) (lf 954876376337989684) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 15638257831) (lf 1004421478253002834) (lf 15638257831) (lf 15638257831)) (node (lf 3244381) (lf 8117369126630537445418) (lf 3244381) (lf 3244381))) (node (node (lf 30239724216359) (lf 8265123208911926280208) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043744303020015894674) (lf 8855446079352376918102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577896691) (lf 7969840191345168711688) (lf 16577896691) (lf 16577896691)) (node (lf 981874338628845584) (lf 8117540277710028996676) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 13355901063) (lf 927848737299611694) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 1135002771930857512) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564384981) (lf 1004418175557320724) (lf 14564384981) (lf 14564384981)) (node (lf 115457138689183988937637950) (lf 7305658332095684329492) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570256915) (lf 1080977171206242382) (lf 5570256915) (lf 5570256915)) (node (lf 581699) (lf 94566053494828) (lf 581699) (lf 581699)) (node (lf 140752589668572) (lf 1099000917242314812) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391797) (lf 801730898994544676) (lf 3391797) (lf 3391797))) (node (node (lf 85837127663781805736280076) (lf 79172890591248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624713357) (lf 123153356161076) (lf 13624713357) (lf 13624713357)) (node (lf 16108036326) (lf 1099000919389798492) (lf 16108036326) (lf 16108036326)) (node (lf 3441009) (lf 9002956957358282653738) (lf 3441009) (lf 3441009))) (node (node (lf 7046766629) (lf 1080949679992406044) (lf 7046766629) (lf 7046766629)) (node (lf 64327672078421) (lf 127558314950719) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329169461) (lf 945830694042075144) (lf 68727329169461) (lf 68727329169461)) (node (lf 107212853116956) (lf 9002983994349209714758) (lf 107212853116956) (lf 107212853116956))))) (node (node (node (node (lf 1597573) (lf 107213926793256) (lf 9003056061838852423768) (lf 1597573)) (node (lf 3020251149) (lf 8264979100320919928860) (lf 3020251149) (lf 3020251149)) (node (lf 134704470319253) (lf 1004421473286946824) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515496) (lf 738667310071709708) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 24740957921293) (lf 117660831105076) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544503480342) (lf 981901273039798312) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725718605909) (lf 1099000915631702052) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105597) (lf 7969876226739257507860) (lf 2105597) (lf 2105597))) (node (node (lf 10537312403) (lf 1080981571400237142) (lf 10537312403) (lf 10537312403)) (node (lf 1035945575865442498) (lf 8855401020266358947884) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990851) (lf 1004423676470984774) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 9002902910864219226148) (lf 3211591) (lf 3211591))) (node (node (lf 1826971) (lf 837748699420852240) (lf 1826971) (lf 1826971)) (node (lf 6510223439) (lf 8265105228598277226574) (lf 6510223439) (lf 6510223439)) (node (lf 2072805) (lf 8117233999950018412552) (lf 2072805) (lf 2072805)) (node (lf 3506557) (lf 9003056040948131495986) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409392645) (lf 131954482479144) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 8855419025868775440412) (lf 11611185293) (lf 11611185293)) (node (lf 9003002018649834291348) (lf 1004411577950584844) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16846119099) (lf 7305793435686459179020) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154255887) (lf 123158389325878) (lf 3154255887) (lf 3154255887)) (node (lf 1126003273486450842) (lf 1135030259721961512) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766813) (lf 1004410480452206634) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326221) (lf 8117540251321749930004) (lf 3326221) (lf 3326221))) (node (node (lf 1777815) (lf 1135030262339436640) (lf 1777815) (lf 1777815)) (node (lf 7047094341) (lf 8264979110216524578862) (lf 7047094341) (lf 7047094341)) (node (lf 1876165) (lf 1099000918181838922) (lf 1876165) (lf 1876165)) (node (lf 3277139) (lf 9002893904764476096550) (lf 3277139) (lf 3277139))) (node (node (lf 1351717) (lf 927820696129224720) (lf 1351717) (lf 1351717)) (node (lf 102158438020456222141603906) (lf 8265123246295321624660) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 7969741112153366380552) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 89619861766160) (lf 8560181070686570725444) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 1105927) (lf 1008913530458210348) (lf 1105927) (lf 1105927)) (node (lf 7583686701) (lf 1008900880973791272) (lf 7583686701) (lf 7583686701)) (node (lf 1777753) (lf 747678908379611156) (lf 1777753) (lf 1777753)) (node (lf 16980549821) (lf 6125057704176870785044) (lf 16980549821) (lf 16980549821))) (node (node (lf 5435957261) (lf 1080971125435793466) (lf 5435957261) (lf 5435957261)) (node (lf 12684992669) (lf 954857684640104492) (lf 12684992669) (lf 12684992669)) (node (lf 1827035) (lf 1044932977064927282) (lf 1827035) (lf 1827035)) (node (lf 3309861) (lf 7231889378995314442276) (lf 3309861) (lf 3309861))) (node (node (lf 12550627467) (lf 702640714760290320) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500754599946) (lf 113257751363636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781927) (lf 1044957723190165586) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 8560136020396645777450) (lf 3375457) (lf 3375457))) (node (node (lf 88859811120682653817520134) (lf 8855446040869469945872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1744981) (lf 1135024762164019286) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 7305793433487435923464) (lf 16577880275) (lf 16577880275)) (node (lf 1080953530431176720) (lf 9003002007648207601732) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 9731907719) (lf 981880387217866798) (lf 9731907719) (lf 9731907719)) (node (lf 1089973376418857106) (lf 123151745187880) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 1044916484390510612) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 9002758786880050085908) (lf 2105567) (lf 2105567))) (node (node (lf 12013707411) (lf 1135020368882270286) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 8855274919476792344620) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 107758515519556) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 9002812838871671652388) (lf 3424567) (lf 3424567))) (node (node (lf 103914386137229) (lf 774698304369164304) (lf 103914386137229) (lf 103914386137229)) (node (lf 1810629) (lf 138546787582004) (lf 1810629) (lf 1810629)) (node (lf 1958123) (lf 6051162634893771505672) (lf 1958123) (lf 1958123)) (node (lf 3277173) (lf 9003001993354556440618) (lf 3277173) (lf 3277173))) (node (node (lf 32438747504683) (lf 774704901304713244) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327403610133) (lf 1004384089891045384) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576213) (lf 1098953083654373384) (lf 139104664576213) (lf 139104664576213)) (node (lf 878304192388087836) (lf 8560262138778398425162) (lf 878304192388087836) (lf 878304192388087836))))) (node (node (node (node (lf 1597575) (lf 10939187240) (lf 1597575) (lf 1597575)) (node (lf 4094009381) (lf 8265069172313467502620) (lf 4094009381) (lf 4094009381)) (node (lf 134704738771141) (lf 1044957718224109576) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872528070710125199448) (lf 6936741460621285212172) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 9887652997286160605194) (lf 123158389325876) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 94902964506261946789871642) (lf 1135023662652096552) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555767837) (lf 1004410480183771174) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162371) (lf 7969885233938512265236) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 1135024766928781398) (lf 14295408773) (lf 14295408773)) (node (lf 8486466157489704943750) (lf 9298140892434703007788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 1098968476817162276) (lf 3162443) (lf 3162443))) (node (node (lf 122056126677134) (lf 1080943082922737680) (lf 122056126677134) (lf 122056126677134)) (node (lf 53331750412305) (lf 8265123242996786741326) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 6567779555349635563528) (lf 7584211023) (lf 7584211023)) (node (lf 3408255) (lf 891816085681651772) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630683653) (lf 138551552344104) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 1008892086491807772) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 122604942393356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227619420) (lf 8560172032700990390284) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731956871) (lf 13087211574) (lf 9731956871) (lf 9731956871)) (node (lf 33539064504365) (lf 783720896652492844) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101304989) (lf 1004423674591936554) (lf 15101304989) (lf 15101304989)) (node (lf 3293461) (lf 9003001981259928535060) (lf 3293461) (lf 3293461))) (node (node (lf 1777801) (lf 1135039058432458864) (lf 1777801) (lf 1777801)) (node (lf 7046995977) (lf 8265105211006091182126) (lf 7046995977) (lf 7046995977)) (node (lf 15369543845) (lf 122610042732624) (lf 15369543845) (lf 15369543845)) (node (lf 3408215) (lf 9002956955159259398182) (lf 3408215) (lf 3408215))) (node (node (lf 88255274378863047984037892) (lf 8265096187314162008080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102158438020456222074355730) (lf 8855446078252865290324) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323209296) (lf 7231889363602151653384) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 837759150552727568) (lf 972885277557784644) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 4765048839) (lf 107213927415852) (lf 4765048839) (lf 4765048839)) (node (lf 3020234769) (lf 95661001654312) (lf 3020234769) (lf 3020234769)) (node (lf 6510288983) (lf 1004406080929234964) (lf 6510288983) (lf 6510288983)) (node (lf 1056891) (lf 7231862348601457147924) (lf 1056891) (lf 1056891))) (node (node (lf 79724123619464) (lf 954876381639639118) (lf 79724123619464) (lf 79724123619464)) (node (lf 1135011022429847708) (lf 94566053478444) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 53332555800657) (lf 1004411581171810364) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162411) (lf 7748398213060121411620) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 79168327188496) (lf 1286173) (lf 1286173)) (node (lf 15772278987) (lf 1135023662652096564) (lf 15772278987) (lf 15772278987)) (node (lf 8121098345) (lf 1004423677678944344) (lf 8121098345) (lf 8121098345)) (node (lf 3490145) (lf 8560172049193664806954) (lf 3490145) (lf 3490145))) (node (node (lf 126455045701766) (lf 9298239956233342550032) (lf 126455045701766) (lf 126455045701766)) (node (lf 48933972369429) (lf 1080983765390327898) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 8560172030501967134728) (lf 16309182643) (lf 16309182643)) (node (lf 1134996725959720976) (lf 972886377069412422) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 2885787659) (lf 1080959579020197934) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 123151745204264) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439131) (lf 1004393987374891044) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 7305712375291212873748) (lf 2023663) (lf 2023663))) (node (node (lf 12013756563) (lf 1008922875703066708) (lf 12013756563) (lf 12013756563)) (node (lf 11953940565910645915652) (lf 8043708252224643252268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892581) (lf 1004421477313478724) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 7969840206738331500580) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 7895981161854204739600) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 120959836651660) (lf 8265096210403906191418) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846250187) (lf 7305541231908302716936) (lf 16846250187) (lf 16846250187)) (node (lf 3408249) (lf 7969876243231931924530) (lf 3408249) (lf 3408249))) (node (node (lf 90068884532266470469812234) (lf 7895981168451274506268) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 1004406080123928584) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 9003056017858387312648) (lf 134706416615636) (lf 134706416615636)) (node (lf 963859940924637212) (lf 1044953867785797712) (lf 963859940924637212) (lf 963859940924637212)))))))
set_option maxRecDepth 524288 in
private def p27621 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9e3ce87668d5b1e7435647458f3a1d1239ec79d0e791c9e3ce87268dfb1e7437e46f38f3a1bca3b6c76d0eed1d463b687508e9f1dec3a747218ef61c82358c77b0d611cbe3c6872e8ecb1e2c3b2469f8f161a7a398c78b0e6119be3d2866e8f371e7c337476b8f4619ba3b4c7a10cdd1d9e3cd866e89fb1d9c27e47658eca13f2367c76b09f91b363b484fc83231b340c846c98d9e0642356c6c903210036356800c8d531aa400646a38d46003234fc69f00191b160d184cd09ce1d643c986c5028a05b43c886250c861d5c3ce86fd05060a8a14fc2e1053d0a8e17082a2854b0b841524479899e11e221fc4d1087d11062688440870b134c1c2435785e20d5a1acc2f106b10ef617983bc89cb133427244e1899a1382271c4cd09c50c0e17a8302a07f135c81f50c583624312855c4d92155432617d90c8a13b06bc84e5081834a4202852c575214941d62ef9074a0a30bb4828506985c241a281ec1af207943be2989034839306bc0e441c5835e07120e3c1af038d0e5626d8394841706cc105420983660822242c4d709090da617c83688c0706d4301438f89b60e3a1c6c4db07190e4e26d8392879b0bec1e641df8362077a0edc1b103b508360d9820c84e306d41384275836a09d21eac2fb07a90f3e17d83ce83b306c40ec431d85ee0c7222ac4d908a9114e26c845288a313642284273836a09ca13bc1b504ed083e0d9820e863f0bdc18f431b85ee0c6a18bc2f7062d0c6617b831887a70bec1e9444d89b21132227c4d9089d123626b848c8913135c244448789ae121a245c4d7091513b626a84ec89d7135427544ef89aa13ba865c2f721dd08de29c8236a1870bec86150b5836642d228dc51b219543e629e907aa14706bc8515065836a419207ac1b101e943de129826116e62ccc2d585c4a1eb038c03481dca1e707640ef855304991b2e3658190a1e305c40cf4f3f8a1617ea79bc12b1e7e05023a1c7610e851bde3c186f69cdb39b479b50ef80e2156418f4f33819203140154eb18a1a007c0ee420582ae0812739ce7307ba0fdc1f98e949ce739cc1f583e71d2d39ce75883ff1f8d39b67368e7307fe3cca736c3eb07ce39b2876c0c120853f261f58fc89f970ffc1f58fcaa1d7056405e819ea1d31a3c26890e1075e1d143a3879d0f261d5c39f908d031210fa873c52d0ad943963478467093e365c0d190e38ec605b4363c7090d8d43860a48627075e11e286fc62f056913a626684e88607012418150dd89b2135423a50db8a9e15b286cc5a70b4a147286bc1a3093e4356266868f211a1854869c75b0f031e0c3c04d97899a068c24f84e49b1f363c6cb816902d635d26cbcd9702ca3612868c54f0ad1363e6c78d7b02ce3742867c53f2121404674d8fd307be3f327ebcebf1fae0fa480850cd85f60bd42194f3f89b240b4862860f08a53cde73b8f3f07d23cda11bc04d046e40c2865c50d003e077a372c7070dc9432607c83d2a18f4304862c06503bd430e26b84d9079943062ab85530d090f4617d80f907a142fe31782b6a17b0bec1e850bb85ee153418d50b98362153c0ed50b7829e061285ac58301260832859c6870bd2190a0e5c1af0a7a072a858c24b215f16cc2d7851c83ff06ac03f81fea15b1a2432150ab82561142854c1930281429e2e885d5056942960d5808503fd426e0d7823321351c463aa8710a14714fc02a81c8a14303ac01e828b07d6412c84fd04702211afe3aa86bea13b01340e2509b809a072a84cc535212f195c2fd50958cb2424e20d85fca0c30bb40b3905120c21c4c360c7070d81424602a90308c7314242858638a05b1564816508f821605b2846c46709c90e4626a80c30721422e34e84eea1131a74174508781820382842c2db21071a5c1745081899a1a441d484e6a0ff0bdc26d84d9063d41f634e84f08dd71e2c375507b835e01440e450798186037a83bc1ed03ce3b1a83ac10307a90a561718294a0e714cc818507185ee01ac066831ea0df013481846e78f3a1b9a315c7930d8918a631586290a3941b606080e283bb06c40ee502d836240b2835c2f701c601ac061831ea073136c06690388ebf1d843af50698c4e05241515067839201540288436a0cb177c0818274a0c7030406e506185060ffc0748112a0bf14940e0505d8122143c2868509041e416e0a9802aa0b307bc10981bea0af0ab40cf46ab8e221aac36b905583de06fa38fc71f0f161c2a829c16701414146293803f07fe0bfa827c5c30b821a12826c3eb01d6044a825c5290516070a824c113208f1b5435ec76d0d79411638f878b0d5d410e2d5824ea0831bcc3ce877ca07f18b4244503d8a66071a81dc08b016513c626a84f081eb153c03681de81e703d4079819ea07316d41c8503789b616d41ca5027836a409a39bc4db07211c563c5871e8d431a8438a46df8f161b7a38bc12b033d1a9e35387368d4b1a9438b46dd8f1a1b72370c6dd0f1a1b8281ac42120651b6e3c586daa0670bd418146e38ef61b8a818c1af039504a6096812f0055049e0948127005540be29685c4a05b01c40ef502b85a20ba2814c6fd0f3a1e3a301c0f704e917f630185030bf9409e07b85d504e940960ca8184837f069c0df42058ce2081415c50238ce2053c15b50218cee407e034806d033d407680e846708ba2f2280ecbdb08b22f2a80dc04b0241) (q (ReplayFast.packedGroup 6 0x7228ffc42b23fb014c81951fb8a16439a8fcc457028147de29d8302a3eb14c418151f388ca29ca8f8c0470a7a07228f7c06503b147b617086250ecd47ae0d981b1049517762ee83a5072e26ba2eec9c907362e5a2ecc5dd0bb147a6304826b052545fe0158f3322fd06ee01e81baa3cf04ac275867308a5479634c84f0a3c71ae408851e1832612328efc12b028146663459198a3bb02f405f802a829705340a5916180f245828edc1450c4a0a8a8ecc68b0926139a8ebc2d705d1408633a9021049d47560d283a509d1474e3058125052d474637b8700a39f1bfc3cd51cd8db21b3a8e5c4a1153d43ce8798648a3931d6c3ae87810ee2187433585bea38f102422a51c58abe2aca8e1d1c1163e125450451c18926128450051bf8abe2af25ebc46b08be2f2c2498bd6a27f188c89f41018c0e186207ec10101fa067a8dec3c108992eae0a7819e936f26dc5f289dd073e2eaa4dbc9b707520e845d349b793b20e744db51bb8b6a03341c9518f824a463a8dcc08b236f15ec10551b58416023c04580e096770e5c59d51b38baa17fa2b8c1470932423a2b7c56f09fe15c28d8c1250c16064437c8294a35f046408f802aa35b010c05951ab878211428d0d1a102aa09c28d4c5350bf5464e2da9192a34341948d08272a34f140c84d51a58b0208328d1c6230c8946862ee8488a15b1274856472b8e561d728cfc26b20d11bee09286faa15b42b48799080a33b04ac229519b84ca098c52d519989ca43cc32146fb89a20b84305826b052a19be37d866ea27f1a2c89f436586ca0f0433c8488a32f0bec17c8486a32b02c408e8186a327033412751918baa42628c7c60b05290d961e0848708a20d94094518b86ba462a88fd11f0e5146360aa819ea31719c433a91898916461e0ca8736970718943118b82a30b2b7c0b751838d3a443e25c910ea303012c05946c589421b128bfc203049945f60ca848aa2f71564038831ca2b30b3c8ac5111819a44428bcc09d0d6e1c4a8bbc0450a5e45ca8bad0f309c944d60ca80e296e718b489a49a19342072c5b95173885640ca8b8c0bd01c145be6fa8da703ca36d28b6c37d09dd45ae3a38758a2d314cc83d516780f200ac0a5811702fd455e0a29156a2cb052c0a6802aa2c7054c0cf5157858a455a8b0c0770055457e30686848bb3176434241cb8d360ba2028c0510395457602890308c6706848ad82c50c65456e250868b09cd456617482010ce219d415c81951665455e31282a4a2ab1a6427751538a7640ca8a8c2211c491c5e26c8716a29f1a64875514d8d3617128a5c71b0eb9452608d81170055451e1e4802aa23f1d0422050f78d2a43da88dc249049e16bc1065119832a40fa87dc6d90e25417e34990f696ef02ec1c24b6f8c6e12325a6c3070c16049422046338c4a128434590fa84df18cc0a9826f05752cce100824c8e8b1d143614adf8d8e1e6253dc0c301c5268688f89a0942b06640a049a1934229ec16b8adf223629ec0558adf210e44624d0c9a120be2dbc5bb868b142a068c25084e716e61a6c5a68b3315bd2d5e03281dc9343417c5b78b57074a26825abcb7320be2dbc8a2839716ad45162d480c3228703848a0c3750e6d44fe87d84e6a1ef12f4277505f96e61a645b98b330b2a2b7a599ca7b20be094c87b90db166616ac817513d8b52030c2e2902f22120e4a89dc539038d44e60a8848aa26f065406f447b8c4611ea89ac35d091544b632b843696e72dcc8968a7aa26704740c05131815644a2897c15b0c6e122a896c26504c2096c4d08adf16660304895c0ad01c144a606180e0a24f03041265125808e0722889c0c12225447e53d911f0b222dca891c52f0ad944862cf83070709438602390e0a23f098416c8adea23b0c1c1a6511b84be268288cc2531665445e86a807aa22b051c31183af08f1444e2d5824ca22316d4126510f88e613aa886c0470a720722885c531221315342b64b4d8eb21ddc15e82cf169a441e3128644a20b04fc072510384664272880c6a70e1d43fe3118478a1fb1ddc3cd50fb8c8a43ce3bb8758a1d712fc27750e98dca1b3a870c5330391435e3b38756a1ab0184031819ea18f1aa436650a18a5a15a2846c5a90725422e3b684fca0cf011c0e250618b56092a82fc25304c2097c5998b7321da268282cc2a50e0b1c143b1504b8206177c13b5011801e006c0904f37836243ca3d2c1b11e6d1e8e30390e88f43119c86a479f8362431a3cec1af20cd1e4e23390d68f2339cc808478d8d1e42323c5c4d721d51e0e26790e08ef713548454773834e42823b0c03f20c11d5601e904a8e97069c82f47098a4a41620ddc1a7037507f60d581fc86b70bc41ad44e7899a139a14bc2e3052d075e0d481d683ab06a40ea429385c60a4a148c2e305210a8617082a084830b9412041c1834e07020dec1a70379070e0d381c284db06b413642ff85da0bfa1ddc2f307750c3e177830e876f0bcc1db43bf85e60efa1dcc2f3077111ee267847a8d931c2436447058e121c1237dc7090df506463b081908e771d8439d472d8ec21cb238ec7610e951c1e3b0871c801b1c1c00646d98e0e1b6235bc7070d6d1aa63aa86a88d6b1d5435a47718ee61dc2395c7730e551c6e3b9871a8e731e0c39c46f18f061bc23a0c7830e811dde3c987908e8f1e4c3a346ff8f261bfa377c7930ddd) (ReplayFast.packedGroup 6 0x1b4a35ecd6b14ea34cc23b8095032e44cc1eb8d0500760204178898d09b2135c26d8c7902ce03ac4018a1d021e1ae4183869f16f6346a359c98d0336136426d86b30826107c2158d571ac6050421d92631a351ace08a8d6b0a6a29d469992751aae0ec48fe8c78876302540cb84d7020a059c0c0847707ca288a08ac1150caa17f44c6840f08362862005ca751a6602046b9800b1ad61acc5cc92731aae0ec41bb8d0507ce00ec29382ff0e1604f435e8d62876349cc6ab898d07620ed49444b998d6626342138411083a341450ccd570da7358c21d8bb51a351af626d84d9131a10ec68d90cb195e06a453a8d3305e22e62359cd7309b2135c63c803714321acc35e82fb20ea10345f78cd91a0a03a492290508d7b35cc63c8a190da6084401b8d5701d60ddc68290510e261b04088828b22763252359cc79006e307c6ab8cc30d7a1c3c3594cc381d6286401b84d509ae043c925815f19da196c2644c1f9432136426b82fb20ea0f3c66c80e705060ddc08892411a0928661ff81148da731e401b8d7314ea34cc04086b30e260ddc35b8d051a8e027406a8c1f027e0cd46b146b3a0a204561bb8d04801735cc53a8d3301021b4c66190531432489c63c816707fa028435986b70d6a1af438986d7021e002c08a5227a0a6286453a8d33091e35cc04084d7250e341429383f905fe1c4c35b80a102d633b411792271aae11dc9478b08a0a700dc01d8c79250e341250cc2111ae6136426b8a19250e4a346ab80f907aa140c8ae9052a51b123c1d6928d251f04f4216528d94ea34cc23b8d731a0a0fe4945c98d2513135426b8bb708be04f46b1528794ea34cc4c6853700a642446ab84772066135426b84211ac64a1c2318bdaa50f137c6a3521989aa135c51a84611471424620a92729433084463c8a191a0a14dc84890538442325250cc3fd02ce1d848288cd90e262a0c3608d570dc703ac08746d394ea34cc6b98a19042e06ac53a8d330dc61c3435d86d3022a31e493490530072325250cc1f5091e35cc04a867d0cee13540cb84d719da0ae40c2865d02d618f450c8a3b053611dc66c8a831aad414e91392691aae325423b85292499045601b816720a20ff408a87551a0a0a2464a853719da015490c46e38aea020426c84d70dc61ac439090a5247a355c17d907519b20a6c676922718f200dc829522789b2135c17d907519b249cc20a926907ae341464a803b0a4e0a0491352858646346a922d2450e2528ae26a84d714562ef424a8bc28127135c26d80930b060da2941c65909914a062ea827694eb0db46a38d05064229d25f7c4d909ae41d42088cd9050631e25dac4d909b60cf418c8067183d2e6634f8b7b80ae0c62599c19724d208dc0c04aa98a7a41ba541c4d909ae49c253acd1b13d7136426b84db062e0c64284801906d1273611b8c94938f0e5c6a349af89b2135c249849d175d26a626c84d7176a12445e649a589b2135c24984a1145926364cd898c8bbb135426d84d90bb9266e34186770b89263626a84d9250226345cc8bce931b2fbc33b8b7b05d20b3c8eb82bd05b2266c1328bef16f619dc17482cf23ae0af416c899b04b61a440ce912b1319266e34884d909b62a3453a8a8313d62aa41ce86c4931b1a0c0ce84d90996135c26d89af1336271c4c689a5139a167c1278b330c1207344d491e90c4e19ba5bdc4db09aa13645cb859f09ae2f2433b84cb05d20b3c5b18b7b17a20af45c086090d1a473e31391cf233d4a0626a84d917322c545e78261154549fe0c484e8a4fb09941318a529733351c1d184d909b60e5c5cc527989aa136493c927b88c611ac55152799ac6305c1a28d3ea4cb4994627527781f20f5283dc53920f549ce26c84d724e549d62e990c2a4e703e41e7527185f641d2937c65b02f61322936c235227549ae14581c0985730dc8658c2aa4d308d4933c53922b9499626c84db067e0c945f98c3724c7019c18c52619abe35ac19d8d00a4bf1a2c324525d8926288a92dd08913d94966266849d0bce1e3492bd0d30c3149562098302a4a70a64106525180be07526c6c0d70139362e6c682810506362a6c6cd8d0516367a927c4fb077926b61c089aca49b15d403f821b06b21c9437286b70db207f404e8259037d492e1448165209944063168484a18f020404e46dd82a21232351c6dd0d4507ee02081c283f3440417f41d3808214ac17f41d183f607e40d481d103a6431a924c0f10b9a0ef2913d2270385483e29a8600970b14d49074a19970a2e2424a8a18a48f149c01f92470e260bfa923c0e9248b1b0408852438db60752920c6bd0e1e414291fc3e705fd489e91386d6a47b020423b8358a477034c91081bea473171407085bd01ae26d291bc52f083e40ca91ac0eb022148ce11d857b041d43a62ba90e92149483629a920ca46301fc04e474b80660a043a5522f8a520a040e0504781d209fc823522d888648ae033831ca45302142ba8358a44f1c4417f52258c260fdc2f952238ba617e2877c05321dd488690b809ca43f14fc819521d80fe028290dc0d30139486611a9030a42f1ac4369517380a645ca90ac52f0bfd484e0bc901aa42319542fe520f8ba6483632a8600a08f0444823874aa41700f490243d188860f42904c5cd01e20eea903c53b083e0c0a8b9c53b22e5481684f81c0a4071db436a52018026))) (q (q (ReplayFast.packedGroup 6 0x305a511c4d909b632ac8658d148d971b2c005472589b2136c65890cb1a3d014602886cb8676359a16ac4d909ae49da028c03b0a4619f433b84d509ae0fe417f870f0eda01442168bbb1782124c24a85f1178e28a42e385cb0b92197416a86cb19a101461fc852309b2135c17d907501f20f542e385030be217cc31e872500a20a0419d8cd28e4b457419d823519d1014619d8c90805b0034005802d0e4a34040288d53138e0cec6af4051801a00b439283ad085a002c0288d008e4b002c2108d5f068e0cbc1dacc1b022a345a016c3b5005a00ec01c8d01243e324a1dacd6f00160ed468086e580a61aae29b9032876b1c949398d530b921aac2908d2f01020bc426b83e705fe1c2c38986b70db21d942ba83b5197e1b946498a2304422c22511c4d70422166411780a100aa2ef41658cea876b49cc6a982f109b2136c1da835317151c960d381ab192632fc372c53904564572355c4d909b615142a181ff995a432c68b405182760cfc60d400d801a014407681fe8b13162428e43b5876a1a7c3558d170876016c6af813b18351aae02b84d909b60c6227dc57b0b350d661108c8e83ff02541bf40ed8a7647f2028d275012a065c26b8c7518ce0604637847701da014451140ed98ce31d493a8c6f08ee135426b816b18be03b45db84a10cae2ef2076d27518de01461ec90dd18e5003604a800b032e0f5c0068c7518ce0604040805103fe104c630852300760bfc38587130d6e1b64050816b18be03b4117823518b61c2462a41ff98ea02540cb818109aa135c26d8c6f08ee0d640ff8c550a4a13ec62f816b143a28d42ca8a37073a31aa27dc039045e493462d435989aa135c5008b1b02d6470462f8657163d07fe33b823505d101562928039038501460068c6700160d643858c75012a065c0c0800b09f6195c108853507ae0b7c0288c6f00aa3174153821718b5015623b821124921cd4390923d09ea07fc818802d00aa0bfc630435986b213ee1118c5e86b3084404a81970302319c0768c7483ff088462a40ef88ee4922076c6570e621c541eb82df00a231bc23b923d249215d462e82a718b50146209840918c20cec639400d80160f5c2158417084603b41ac807f035601446af8d531a5e340417985750a4600ec17f870b0e261b7c39880ef145a335407885cd077600343b2843b00ae150483f8d1681df19f40cb8299057207fc934821b1925014600583d70856105c21180ed06b201fc0d580511a4e34ac67a852300760bfc38587130e621aac27d80ef082e349c17984231a560f5c26c84db01e20eec006843b00ae0c6468546ab8e621b7c179807f03561aac5168ccd01e217341dd800d0eca10ec02b854120fe342a355c67d032e0a6415c81ff24d2086c64440518cfa065c2ba805119f611dc91e87250e461b943539249199228b414c82b903fe49a410d8c8480a315d4291803b05fe1c2c38986df0e2a1b6491e86ab145a33440288709191d014602892690422339c14d90a4945b1754365c0f704ed1aae33e819705320ae40ff92690436323a1acccb7067632f2076c41708560f5c04a800b032e135c07681fb190a324c6478c890a4600ec17f847701021c2c389870f0e621adc3a892491902175407b8277054e0614641816b014212a41648a0e83f708ac02840ed8846105c21583d70016149401c822101da08bc93081fb0d560bfa0fdc4d509b2135c67f8cfb19ea11dc58d845f162503b61eb842b082e108c110809509b2065c26b818501da33fc67d8cf51a02337423b816b243228b2076c0390a4a0bfc01c85250e161c4c38a87310d6e1b640fd81bf03e20d6404080a116f633ac673847701d90d66670827901dd03b62f1924901da03be8138ccc81db4924040835701420d6404e84fb034202e41de80ed01de1b2c5bdc16b0272306a365c4cb17da0a3c37786ca955314ac0fd47698c2a1e043b44a7589ae136c1c08477143928661e790c30036142c83f49cda1a6187202ec05d0d3d271e2059272931b08cc554480380ce41fa369c3cf21861af6009850320650ec62099274822b136426d92628017002c62783b10d7a04541eb800b189e200c6b1842318f200fc36982ff0a562732369c1150d7a200c6b184091aae29d4699841b1ad611dc2118c79007e03ac1eb870b0e261cc436083bd021e171c0b4909919d91af60058c4f0da61af2401cbb525091b4e2478d73022a0f5c0058c4f06f6341429386d3046e325402082ff0e261c3c36c876d10060a0466c813d150610b2401c00b189e045411b8c95023e04741eb8a751a66135426b81c30422200c66c8a831aae172423b85f5141e12845b348038cfa065c13485cb0bea18ec31e8ced05be0aec04591b7207604e483646d39a0a35cc1eb84d909ae31e421a803f20a20bec83a871319b21b040748283022104560058c4f09b2135c08a8d57079e430c00d850b20fe346c1bd8d050642351a35ec37d1ad51ace1ce8bb8822b002c627837d1ad6002c6278a751a6611dc08a83e107630dec682411589aa135c26d8bb7138e2e32005ca751a66002c08a8d6b0d66341435e92751aae11dc1d883e1251631e235ec6b31a0a00ec53a8d33022a35ac04082f1131a136426b83d70d7a355c17d9075082e102466c8c791ac606b40748167021e1ae434f8bb50616346a35ec1150d6634144c686bd0846) (ReplayFast.packedGroup 6 0x2dec1eb927320a6136c26c83f7219615cc02591528ae71c941f183e71a2e0de467943f78aba2dec1eb927320a60fdc39283dd027a288a1fbc55d16f60014615804b001a40ec1fb833f193d0fde1eb915287670c64007903285ab03ac07482d520a6177c08842b789b2136c64d41bd87ae0fdc1ef9218801b045468781150eca337c2de86770aba1a0c2e282b721d2142402891f1190e149400681ef043e30ac6768d0b037a2dec1428572837b0bc40d384d909ae136c6a39053183e2d545b28b69037a0d4c1d991cc983f09e481381108ecb04542de86770aba1a0c2e282b721d2142426b91f1190e07bc3b2800516f630ac6a38cc319da414c68b8d0b08ee2ab23b2c115056e32848f88c870cee157434185c500ca43a4285819d0ae609fc088860384e60a9c79b45738b7a135426d8b550a830e5c5b6400da1d2142c2ae8525001a0b54142803d044a05940e1810d8dae1afc08642d589b2135c07380eb07aa414a15bd0e90a1a1c9416a8115056d0b5626c84d70b92172c829907502210ade2b98c87034e328403287250a4243a4287850d0a161424028855d0a82307c0028b7b03de30ac02282d50c0633b48298d0b05e61d942ba8cb9011600ac07380f7056e044260fc573190e1c94145803d0a4207bc0e086d50eda307a2a0c5210eea15041458c1fa44a04fc51146038502180c0884573a1d213fc89242b78126342c1788269035a022c15b822d0dd606b43b2826d0ae6494a15bc08b0126342c178867d032e337c15b821f037a1b443b285730a8b08c4106454395660e5c54945418aba41fa028c5410a8a150c028903b100615142a18051207615048524b13992a04140a04051868e0142088c4d909b63262028c5430a8a288c028833f162501462ae91c10a82363402885430a8a307c392841f0a7617fc2ea8ccb04fe044260fc051051604468518c1e80a3150c2a2855d21f2288c09f903b2382150c2a292390e4a43e45119203162613cc26c84d7006248fc60f921f0dae1afc088805120a5044607583eb022148fe90190a3162548e69018b130a86151487c8a23244f107c86e521f83e2070290cc72524ea414a901c5430a8a43e4511833f027e40ea8e0c13d16f545e690181c0a1f343e42a28543068e40ea87cc5430a8a1504874c115214b4314650507f82722dea82ac03d0221326e66f90cb1935326666590cb1931414e26c84db194e432c688503b89b2136c60390cb17f5363626c84db062d30ae26c84db185535ce0f281f117f5307e26c84db183d35ae045820a963b001458e8c4a9ac72e3424e8ba29aaf10ec5e54d47882e49ca699d26518692d461c08b5099eb07bc0054ced89ae136c046836899d70cbc1928cfe963b49941bb8c3494872c745214c95800a346c11b8c26973319dc174400580160014049800d06da2e6464a8cb798f232da64ac36d0016325466ccc7919f132561b68371001631e404a8197190a34049348cdd030a08740b580d7012a002c0ce8c9501c2252264ac19d0b2a03842de895497db08740b580a0978b103c93a4bbb8bda2f1227ec4fd14092c765f0849517cd13f626a84d71642125458e400d8072002c00284d709b608844db86d70d6a15e41b6836918f201f46c68cf8800b00345dd84fd0009272e26a84d724dd13f627e83770016313c4cd8ceb139633ea27ec00b085210741bb80390a4a313c00384fd0e261b644dbc0390a4a088482a44fd86762fb2003ccff068233e2002c00d1776313c00589b7000a001c01d83771a6633d467d8c85162649a466e899b192a0f5c214841d1a1233fc29085c90c26499c1158cb70aea43a427e876d0be20b0c2f94c95989e0ddc67d800b139702540ce8cf901c216f406b84d909ae272a4dbcced1776025400586830cee33646a38c950b8a067426a84db01c226dc6464d478422499a699cc8524d2088c66e4cd9801a2eec1bb800b19da1484627867d032e336467a8cfb190a2c4c17885c924d23374933822b057232dc0d590e90536332407b827099b3346c0058521189e323c64483e701020bfc66c8c8c9a3719dc93482e89a0b04f46a74ced801a2eec6758377190a43e46844ceb98f2002a66cc0d722f1274608a8c86939727044e883af1395330e0bd84d509ae10a49414c958c2604f46484c7f8af6083263cc33f064a0cdc6878115181d313e2089272983f15142a18bef98fe432c6434bed99fe359c91f8d4e9777319c5dd8c6b070231ac04a800b0d06067433b84db24712eee0068bed18c62eec0054bed86ee3182006c00d16f52e666308b9918c62eee08a833f17ed2e661928c60945328a45dd4b7b96f6002a514cbc1092a28a25bdcc6b0656318c08a834517ed1b4e26c84d700a3101c369402d802640ca006c02d00a22dec006813d2122002c5cc9091178e11dc1a3832f182604546884bc789aa136426b8bdb177b117c5e54b9989aa135c26d8d4f08ee2f6c5d083971a7d0036016800d00a22dec848800b17322ef4309800b0aca49e408a8d15065634fa5dec4d509b2135c6b38d5b08ee2ed6235846317912e6626a84d9084211d25bdc00b16f604f46954b7b868e0cbc60581151a15014609e80509627136426d85450a861b2e64f90cb19e501460288139001633fc1a38c0280a30034016800b0d9601443098b130272305c0f592789627002c51181390666)) (q (ReplayFast.packedGroup 6 0x2732968c3331c294b3e03881dc9b37366c0f48daaa59b01b40ef4ecd9b52079c76652cba55e067a37ac6ef0de94a6e062929a93832a6c12f89c09b5b362c6d652a59b4e4a9478352578bd2495a95cc6090bda495e92b84e8977717a45dd52a3832a4a8c12452b79bd637fc1928de0a56b056c0a882de93234ad44b6825313214ad612a825f14d541c695a92b70b6a1a0c18f907100324ae2964c26b24054ad62da92b4a56f16d4341844722d6006406492b6a5671a1c2f48618a553030495992a8a58f3c8c0f48ecca58b03d40cf52c39c2e034c6d352c19302099452b4e579da2395c1418ec2a57f2944132897ca55f05d40594973a55e096c1328972a57b292412d8abea527140427f9292a57712ac25c83d2a57301bc95bd11b20ae092295ad16b062e0064064912b22360ab412446e18dc20752954c6830ee204d40cf809125514ace33d86830cea1e7a954d2a90ee149f693e897ea56308fc52352af92b6097452352ad86463c3a955c13f026a114a954c2ad22354a9e238919ca54b0c9c787473d860e447422087198e7a1c6294fd29f149d452e8a584e8a4ef1a3493b47858c3a1c6e38d8784a5470ab4048911aa5430ab4106529f860e294a07dc68304ea09cc15480fb033d4a760d189cca537022c1245299860e110294bc2d304ed466e8cd8984a52b182430c5293a0da038c948c0c30b6d4a3e31390d6a51b2b5c58885e9161d4a2e07e83d4a51309942b08984939b11ac4e684e8a50f09944a440a38c12187204fc60915e100060518001013d4a1603390baa5070e7c58150d3a1a613a293cca5d04ca261a93bc60924df16fc30e87810edd1dc606082488ebb1d743b885bea4ab495452c52658de6493a930c067063549662da916aa4ab157c52d525380120282927c77d0c3145fe8f5917ea36313448d84459892211625f6c07f17d947ce34391f2a27f124c89f5047807a411a3d1c4610f451b1616186c4a43f489490f50538346414a4d7c03b05fd26a64d789a8a043032481051218732448288ac49922291e36266878c970b103c5c2524d8a7649528f3c47123cd476e16291da87a3102c1e8515b8346456a5b9c4b316e51d560d38754a0e7011c83951b9846246e2846c105192932be061908c8c27184c657524b836206cc924cf6d047e3cea920c21f04263d5a91fc19501c148f610f82131ea948e61a0832b1e21489612c82551029487e3d682530f61486629790daa40b15242a58684a3e7119c92c44b1896247ca901c609052947e60458087049947ce1e091c0a3b30dec07251cd9fee404c23b900aa38305442444fdb9fd63f9c23b8fda936326c41d2839b173d26c64e783971361463633f867b0bc243626f3c50d0a0a159a5d2cba506720cb47da4ba59bce0c846ee49b5936a46341cd83a7174946364da89b30732275a4dac3a507460e5c4da516b8aa20c6a895c67f09b204bc22990f980d6067a874d0e91b07036406b8d82a1d337c40698e48a187430c74182791cc9430e142827b1de1429687c90a521d20ccc86150a5a1f242946ec832b1bbd43e689590e921f2430a895d0a51bad43e687483451f61430e8618fc2a1d30ce48744f97864a0cdc7874f8b9f160c9419090069f173fcc19b8fe49f0b3a1473f832b1d033a0413f828b1f153a0675782811d0139fe73f828104fe3a8273fce7f05163e12742d0f91f2e0a2c74250f9850209fc76050e9867e0c9c7f150c3868a0cb47db50a5a14a37d41928de2a14b0cdc1908de8a0ff47cc53b501fa182407c0ef507589b6030c0cf5053892a139250cc46114314126135828ea00b3aac78d828b2009409e16c9082997316b428e4c9b895632668c584ee985719ec39b4c1f81720e842cf838497df022c1064b698f16458426b918c96cb030c895445988b21e0c8b584e2945f06941cf91d894331a3c080460385160a0c64042d5801a065c2ae82d514320ec45178603188e353c002810506ee06042ae80051abe059c69f8a7515170db46954a2f86f6286616a8ceb00191db626c84d70ecb174c1ea474b8f021862392c5d50bf50fc601e904903810b5616a922707e11b565458a99073a2a6a365cc2902ce324a35ec6bd19020a1466346bd84fe09ec641467788ee493c91e4613801a0cac6524603865e00322f9c49b145d0fde0ef850b0c0500b60068325005a0fc6006832b19f10b56192800c856f14f42ff402d8a6e0f5c18183d7001a136426b802d07ae0ccc60983df21ba305a016c02d079d012e1fe83f11acd00ce1f883e51a9d003600680332146012a0dec19b23f100361fb800d067e40ea088c4d909ae2862025c4d909b62fba019c1110e4a012c829800d207600cc0f885250aba0d1c511813d16f60b5414583eb24090446006903b0aba04445bd813d068e288a088c11107ae06f486e8a228223003481d803303e20adc8238110856f003481d81f105aa00cc2929205050a464415b4573820a066c0a0404b801a40ec01981f109b2135c2ae82fb20ea0444025872524ea351c1eb904716f5012e26c84d705f641d4088804b0ae60f5c1ff83cf21861af41fb4573801a40ec0f88033208d012e006903b03e2136426b82fb20ea04443a586d50eda0a042e585250aba2dec02589c70be6184c51143f789b2136c365404b801a40ec26c84db07ee432c025833f19e5012e2ae80051856) (ReplayFast.packedGroup 6 0x2b7430f8aec8f27466c95c84670d1e0994944932b12ee028c2f686090f0e1e4c3af9287260e421424e9278a573119c347895b25c2292c30fc1a52571186e30f86610c354d1e32c85fca5831ecc3d8851ca57f4b04590519ba3362c9a895d2bf161905ce33f9261062e0c6c85591df003644ac2088173024149462f4868f268d1bb634786090c321e1c3be875f0e5a1bcc274818b03120e149288296851b09ac304828d26a61bb40c6934ea6a70a3437686ef0dfa1dfc151865f0c2d100e2f7810b08054d4630480a304d627343be8189269f1bcc901534da69a097c1298992a69b29b412a896ea69717b42f48a9e9b7704fc6dd528d82163a8237dc5ed251912c633d859d0df612c452a534994962934304862523da1e3c859409f8eb61e042f686190cca027a9a3c66509c14d1612c8a4ca5274a4c4f1497d930a4aa43479239266625f4233849d0cca1e3427081a526870e5c4bd46658eb61d643c087770c321994859497d92fa09645285239a4722972988c4cd0cea16745628acd15822afc23385ed0d1e0b8c30486190f0e1df43af87671b2e27d48159085158618945674f97811e082a7b6d3111f2e084c7b653419ffe3efc1928fdea67f12340c98454a67b02ec88fc125223d4cee3218adf02d94ce62f789a0a2eb45d48834b2d872e2cb288fc3070c16447a99bcd6b0416023c06e4da99b5207bc6fd533583de4ca60f08db89f173e2c7ec832b1f7144e689c9328a66717a42f38ad6a6630e5c52753299e3a078479d4dc781ca36ec6b5823f1b8d43d65ab90f4a27307bc0f48eca9d9f07cc0f381ed1d9d12de25b9138a49f47b492750e3854e082257ccb0f15f2127c0a290e309c53d6e7b6833f1eb503ee2c680faa5cf4b9c12f825313114b9e4af825514bd4b6e537825512e11bee52e8a4d1496295c52986250d161bea92fd17524bd4aa64ba8a4904b22afa4c2ca5b130a09645665293929209644fa5239930e09645674f858d1e17a487940fb81f6165c28084ff255216dc33a82e90a0e14149499239026a02ac053907525ce0b7a07dc67505d214dc29684ff12e603ec83884f1177704fc85240fb81f619d496e897317764c742da82e90a6e14e429685350a0613fc96d9071136a42947cb846b027e04e41098f851ed20a9c13952dba64a2aca5ddc67505d214dc296853509fe260c5938a5925b641c4278859700ea11cc09f8bbb256d4b6e5938aed0c1229644c185b516424ca40d2868f0aca2732937ce851cfe0ccc6c5516d824a10fa879c4a122b60b2c87940fb8a0213fc07d926f04c2098c8b686750b3a25cc2da84f126424a444b08457073249da937c0fb0a0213fc8b686750b3a25cc2da92f709e24a4422b84710abe49bc93e52bd87461d76235927681f719d43ae82e90a7214b429a85030a0213fc95485b71b5a030c07d929302723bb2954c67505d24aa4949475d8a6e14e4296853509fe19d42ce89730b6a1d7494382e92056421415e92bd136a4cc295ec26104c64b6c95e896312e2133434882e10c4a4a444b085e90c1243f4320475d92e616d429b85390a5a14d427f859d136a4cc413092bd03461d74948533192e619d4995929105d2157c8388f1d200e429414581391d594cae99592e0a64f4c9c4f7532f9576097c4ef532d9cd6088470551cf85c6473a991c3a926454cae13289749dcf3b9c10b8e1ca6534a0c4c15327940a097c4aa532593ae097c5905323873a25ea990c96504c6293a95ec96b04c6295a948d19b04c24a4277acab904a62d1a777c68f15713bb674085bd1d0b3a147768ef51e553a067408f1f1cc60a0c7774dada57a098412b8a5e9b17362c6d6531f9d820cdc74d531d9572097c4ee5071a4b241c296ed2dd25c14c6e10b8e12a4ef157c93b4e399b02393419f8e389deb0a0c1458ef4a6330e8c3ae511fa23e0e1298bc21f044638627cbcf971e394c5609f84f0a4df181c9375313844239228b6c675262616dc060916ca4df1a3493753138cea030c8b6d16d01c14c467cb82131ec20c947ad530f9f163f127cbcf971e0d28c651881f303de369a986c00f06354c2e245848502aa42f2518cf1d03da37d2510ca21060e28c2984c7770efd4c1e34884e09ddb3a147344e7f9cfe3bb273cce79042639aa845d08b0be91d762af875ca60b11cc25d84ea831f063c1c25303867e0ccc78253019b4e3c1c19f8f1ca5ff4a8c0cf475d88d61d7297ec04105fd1d76348875d09d11c6e1cc83a316010d3e38d834e861f151c1874d799af2388c1998e28a5f701040e05243a4861b4297cc307183d49462a39250a5ef0e9c1cc897aa5eb3d6c7b083271b854bce3798296a5d719d497552f19d7209fc7c752ef898644ca918c039230a48c2976c0390002461690b81be9b93051c8c291a29b1706dc6c58d9904fe3722975d2a905d14ba6015812722c54b9e0a991608cdf19bc8f452e582164392971c3ad08054b8696d8a78a5bf1e3c32052dd95ba097c4cf52db9492098c4af5287a5b6098494352db928e098c4f14973932225cc52c898304b22b2a362c68b0d894b6618d80c904914966967807124b14a464b782631571259e131826112cd48e628084ff210e4a440704e598506396278bcf1924723c8a776cf171cc20a0c77652af81124aba96bc14d02ae0b7a4c8c99104c6095c130895ca5ab04fc83e52d38d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x18242d380fb0ada076c0e38665255217b48759293051e4ae487b9238851f062c04f92a9021619bc84482bd0cf619fc3c3877f0e761bbc824828f158609a416985fd2472178425192e28cdf2b04525825912ed19965628a5115ce47940e78ecf0aca04fc6dc429d813e12c4586818b09622b2c07d930714b2071c5768add039e11a49a792c70efa49e4379847123a62c5a14bc1a5073e13a2120c39709c1027e96085a70b5216940c580fb0cea076c0e3809f16462c3c5828465159a296c57781cf13422c3c1748241140e42148158b2b0bfa08242f78ed11eea07b46dd424193422c3c15e81a302160904169839715f10a4e0f68db6848326845878b2b0bfa17bc427409f8cea4b042d4818b0b3a199404f9085205609042338ac91602295c5758adb164a2bd417284d30c12073c343866e848319d404f90850df640ac960866505d20af42d4818b0b3a0a4c1208ae1093a43f2149cb0115d62c9457a84d30c121a1c92742418cea062c2d2902b041242142fe86fb0b4e076c07d81c71eea04fc17482bd0b521674347931112fa090452e8af115f618240e7926523d1090634784cd057a12749a480e51b8e05f40f38f48813f4b0433280fb0cea071c0c585a703b60ba42d4859d08d2027c50189f513c627e44fb868f039e18242f686190efa1bcc8f4829713f6062416991f31411027e04f8adb157e2b545248ad1099a1a3c6cb81a305ca02ec0e786090eb61d5c8f986f70dce1d9c95e829304820a74569409f857a17b4085809f05a62b5c5648a5715d62bd40e790490dea47a256bc5ed0d1e365c972875b028a1e0494a8ae2813f042c2f685fd013e2b2452b8aeb039e213e95f813d1e89027e3478d97093e027a332c675031616745858ac514a22b9c56b84cd0d1e0b940e786090cca42148158b1115e619be312866e8ccb062c562867515ce29440e785a915fa02ec07d85a70b4a213c17489fd08d6068c573860903162b14172868f099a2b5c15e867b0b3a19fc3328b1105a62bcc0a291cf04d647a414f91b116121bcc2728b070efa123c1e5861923424a22960c4b1031619d45658b2716424b04586534581560392960c4670d1e29645768add039e18242f686190f0e1df43af86f31b2e47a4502902b15ed43f63438abf15aa2b4c56882e509a6189430490fd0c85489628585110b6d43ae07d85a50b4e4b040c5922521d52b0e4bc934515852b7e0b68adf21654cee8b58454a1d7169c2d2818b01f64b0487590d8a66741bc818804701c94be60ab820aa5ef066407152bf9cd6078473b52b1833203827bacf751e4a3d140f092b0a57b0b4c57052259086096440b50eba44a2102872c4a3267536b63439364959f03ec9ab44b18cea4394887818b257e4be4235818b0cea4afc9ac860905d243ac6d69085159e17a497c83a3099a1a3481590e5057a1674928861909261df425891ed26bd0a7e135875b0eae1bdc37e829ea1d7062c33a82e9057a4afc97c935526b236b48758acf05a60e8c23581a30d1a13a4346875b0eae1bdc3c086fd014615845238a4d028a09ac14fd1e9047e0a7a875c1a30d1a11ac33250e58cea439487590e521ee062c2dc80fb257e4c1c95e9355159e4ccc2fe8dad021611a42af92f7027a405a872c67505d24394815908503160af42ce92bf257a4be45678dad0d1a133424e931104b64d22872c67505d2062c9b182d3057a4afc95e92f926aa36b4085931121ca096c0a28a4ca6cb068c3325363a57e4af497c9355159e1a3423381a30cca36b29b0c1450582423a52ac4ab14a94d7e12d8ac2a6bb02ac070535b878e0d7424246fba6661bec57053599582096c52553578aee166a332c2cb094217a433284e4a6ab278c12d89f4959f297412d8acea6a7134488a862326571d1c3cd53078a92159a97cca5704b62b2297bc5b90ade157c76052bf959a096c52d52bd958a096c5284cb98b6232e23c9c46f0f254ae634385e70c314a262f185e0825f1144226812f063549f617d82f7089944ae1be80e48bbf06d417d85df0a39215e42a88570a39213e42788510a393bc623884f08dd31cb4890461f89561212133c2831de1062e133918304ce03ec0e385ab0b6615ac2da859d0c3e2c0c52c8b2715da2c84963860908d61a3c1cb89cd24f2062c237911f162d187e2da85ab01f616cc2b5867505d241c40e382670c3e167433f86e90ac64a248ce9279223b1bb4591845f16311bb6235846316291ba652b8a5b257a292a30fd19b136a4afc963846b1ffe3f8c09f846f260d099e30f92b90c3e034407d8675038e16cc17490710b5615ac2da823d0b3a19fc88e8267251246743cf86e908be118c59146e9962a1194583426794ae293c1338a4914a2296c525933108ca1ba42f686db0dd9447630f807320d91c1e78a83271e15187e07d8675038e16cc17490710b5615ac2da859d0cfe466c89584690e0e260c5818a5915da0e6c05c80750c3e447c3cf92bf08e22c5a383d19b08d24b1c97b932b0c3e4d3c95f87870efa1c1c39686f3254e49f497c935304ca44744bd5353a5f201d40f391d312ed4be699092f912b54d3e96385ed0c354c1e518929ea58f157c2b28a58a57341f4944c13f20d949e63cf81ed1e4536a60d981b10ee11e7e33d86830cea36a43cf8f43a58e07bc0f08f428f270f0c855461fa3361a3c23387931306) (ReplayFast.packedGroup 6 0x19ec33f933e8f3f12848ba472b9d7a3c9c13f8f92869b452c1a64729808200f474b45b78a1e14542db472795863a1237dc0c3071d177e9788f228b5f2e946f88fbf064e3f7a2d2cdf11f7e0cfc7ff457d8afa169449a457d88d615f22d3c45f1465169622f891a8afb118c489438581ee406a138c0ad01c9091e2af8dfd1fe20c9c7ea4173860e0e1439487270e821d5c93f929882e31a0c33a80fb02e605c413885ab0b664c1c174813f026a431412392a321aa19d42d582e901f64d5c32d84eb0cea027c2d582e920ce16cc2da9071136a01ec0248f6c853f0224043819e84e305cc04f8171269a19d409f809f132213c433d86830cfe413c2d282e9026a15f483385a70b5249848ce8a8c82e309c407d81710b564c1c33a82e90b6641c4332427182e6027c0b885ab12fa03ec9838270848f1a0c122824725fd09c607d8675013e16ac0e382e90b5e16cc2da867f20e24d5c84282d30cae09c4278919d136a28c437d846326263c5a138c9c1027a04dc2ef89b514623a04832827108aa0084106829f0df60c1c9908a928df72a9413189688bbf4a9c239884f0bda4cb40859287144105c60b8867502e60ba404f89910b4e16a407d86830ada0dec3cf90a48afb1a0c2be8f9720ad05c607d8173038e027c97389910b4e076c9a6856d02e23b3c2b281b91b5505c633a817305d2027c4c885a50b4e16a407d86830cfe299c39586fb0e2e177c8ef919d01e605c418d800f0241177e0b98a670cea03ec04f89910b52169c2d2872b0e2e1bec09581c725ce0ba433f813d0bbe0bdc18d8443003a006c2c885fd14fe4632395c56d05d20c5c8528a95269a1cac23181c713ca2b2c6c18ae592d60e5c4b249e5838e4b9c23a813d13ca107c37a80ff14ff0aa41384a6782e6027c4c885a701f615b433a81c725ce16a453590a514fe299c54ac37709dd29fe2d485a714d606642d2867f0df6467409e85de94d701ac18d45df88aa177c2c885fd0de9299e0b9809f132216947cb81950b4e03ec2b681c70b524d3418b90a5151a27969a6872b08c6181c0e392e7132211d409e841f083244cc37a82690b224b6c959877d13ca1bcc6d6918f14fd27964f28255128d1e7e18b831b0256003c00c806b25951cae4b4825514cd063e3038307031e110214fcf61042e39020b9c29f02e619d498a4577827e479214fc17301f6039414f930701c602fc061916b0cc90a7e072829d86fa45520b9c173053e4bac14e429f82e641b414ec09f04c2095c2ce8a6d14d20e8c235927714c105ce395829f25d603ec983809f0f3e3bd433a8135027e0ba407d8079206201dc2ce868f08d605cc5358835106e2a041728609053a16b4061907516d2052c2cd8aad13de0b4c5608a86853b167433f916b233a0a7214fc72b20da027c77a809f0f3e19d417482bd01f6071c983868f08d615dc284850b0aa616c42cd9099210a0b4c1398a9514d6150c4f78a7915022a1c0d18145053e13a254ac25302e63b3c598813d1b150a765358a93154a0a74540479f9566094c5a0457794f615da395c0fb0b4e15b42d285ab0b52027c33f81c70e56076c3cf9261027e467454a8aa304a644e459d8b4295472ad422f8aa6952b027c0b98acb152a0e5c55a479f954619ba395c5a70b5219fc3cf872b15c74984955472b8f3e16ac0e580fb0b4a4cdc07180e50e5602ac2c882de9547169c2d4831b017e038a3cfc0fb038e16942d385ab0b520c5c3cf813f236a2a3604f8a8d08c63c5c56582131ee60cac7b14a8d813e2a342358aa304a62cfa546c09f02e62b2c546839715452b7e235845f17a915de2bb85b695af0e5c4c54ad388d636b2395c5a50b4e16a433d867f032a066405f872b05752b2e78c8221042639246b58f68958f48f477e82151db92b1625684849587178c30d4ac1899a4a3c8294a478c46126c0a38ade93cb252c12f89e48afb15f41044a2193de28842b281b91e2927ee33d867506fa19724fac48f08692706970826125b92616943932692fb4a4498e4967a65e09841318970909f259c4e0472ba2d6177c22a44b18cae1802147cdb503da3b2a0c5c397060e1cac274409f851e027c33f80fb10ba12c4593885f21b21e4c58c85a9160a169c0c58acd0b3a296c57781db039e182c09291d30df21d0c396856d062e0c1c94c8b7706823ce23cfc5a70b520c5c337472b8e562dda39dc3a526851bee2d385a90cfe1e4c095846f24fa114c86c86ed803a0c6a14ec0bb072e447a147c09f2306027c07d867f051e16942d3829d08d61bb43c98856853b0a3c2d385a90b4a03ec0e3809f0316167433f829d0ada05cc5258815102e1e7c28e879314a50a760c5828f0b4e076c2d480fb038e027c2ce846f027e15b418b86fb0e760a743cfca57148e293c998933c8e77294c5638ecf0aca073c6dc46fb95ca292c57483071d9e15946f4429d9d9e15949948daa851f12c4590868f08d6062c2588acb14b22bb40e780fb260e071c04f817308de2c5c96391d32082028a0b9d27903e61e7a04fc28f013e12c459385a7031603ec4c2856d23ca05cc09f906b0cdd0a3e04f829d051e115c8f246f59d02362c1968e7e8ddf03dc90941738b4e16a433a867f08e24a9c275930d02e51b9e7c5930e8cdf0394332c37b21490a3e04f829d051e45548f2813f22550a3e04f829d229e062c14e809f0cde)) (q (ReplayFast.packedGroup 6 0x31142378c39176d31c668c83211a0531b61ab83ab18f61a9c1b683750e1e340c6268527135d311626984cf099a2e7c62883ab188a13342678bdb0b222f74632c5e916cd31165ec93070ace0e9c2a689cf1883030c1c94c399ad20fe41fe8c319a0647f463b4c2d89a2133c2668bc907562f2c6168473175d30b626784cd09a22f242f390f71799309633f838708a9306619c8c1c9747152c306851c97432e842f38ba297e3014c20a903286af0d5c5f88337068a04fc6004c09865633c25fac34518012fc61ab8341066e33f21abcc510756133c266834106f60ddc1b68357188a3574694851f0e461a9c3a88345182a0c0c1eb84a718f6059c6a6841518e10d5e628835707ae0c0c1d58bf107fa0d145fa4bf1868a30621abcc5107560d5c1818c09068a2fc2604c303184a147c1a28c08984b0c0c3918751068a306418184cf099a129c0b38bf5a3fa2fd21abc4cf099a108420383570e6a31ec6208d511a4a31b428f81670e461d44253435789a6133c26884cd0e421d3c6328c4918723094253835706b605a403e8c2d186208bc8db8c7f207244bc5cf846d172931963a78721099e133428f8d2d217e31926acc04f206534d62bc84849a3b15e428e435b89a6133c042857506b5314629b8c5098230c5c9308c150886304228fc4d3099e147a683c13b18ed104620890c898f7133c26885c9076d31462968c5106720cdc19a8c1d027e3582628c52d1a060d141a08c01027e33f2610c08d0055021e043808d0e6d1cbe024807a8a3f02041ab43ab9ebe31ec1d58d07007e0ce419b8335064230846b88d651a3a153491584431ab20fa483886a70e1e0bfc28f856c87573d7c63d90d318420d1419683431ae234746b2854d1a6a003c027831d18a2110c06a8d59075641c41f283771ad90eae29884d3099a1ccc39783ab0b72159a869cf5f18f6012469a50bf82ce129a838c4cf09a203ac1dc4d3589a6133c266853706f640cc628837706da0f5c6b68d3502ce0204253874d86ae1c543a64f5f9ebe341c8388d7121de14c46b2832922123472838cf5f1a0e14dc7af8d0700a60d0481984211ac941ae34c84ea9ebf3d7c6108335027635927afc34506720d0c6b88d0721de35927acc22b236d3b9e03f8af1047e13d40fe4b57a24a13fc5ab4e7d808e019403d407180e241c2715cee70442084c7154e5f9cbe0a2c1408e7c9b7f3d647af83331b7d390e71d8e43064a394a7cec69b0b563e742e24707a0d64c0c38350a988e613b2838c559063541ae6d58da3064a369282bce85065e39fa827c60f08a53bae15791a49cbf397c1418eea9fe316ac8218ff10495140628485010ad940be817890b128a17b4453502fa052241c2f488929f3b42243bd85ab0d36196c81784d51f3a15b48a78595240a0abc16f5049a58a410a820c24b049a03240ef50298bce4ce22ebc5db0bae1a1280dc60d0d0a176c22a4ff1818a08327eac22720793f2e85d854d14d601c48214faf8a9e077a7ced0db04953e5e343862522ae40a43214f8b8ba2173c3424f758c624d6a7b9c2bd21113b4e34c85c49c1f1a440d283a909d1380670082831c1d396672c8ed29ed348142b34f638af20da27b0c69d23ad3c5e9a58f169eb742a40c04f55827a13b20a6c11b022e3ccc0cf814d22913d262b08e849e770b5c0c34ef59342159477a4f2f845e092a78ed1eb00563ccc032824e9e2f268454e85ef15793bd62af8a7884a306c41284ecf802a007403d4765886e1d94217410d807a04340e0418f8e861cb40c74ecb8a2614142cd4eb38ba60f32376c50f0dd939b62858a6a9cd313fc284859a9c9301ec0308067072537f625f877a9bf325d456e8265149137c6033807a9b93068416680971b9137a605881869bb70b540054dc385ee370a3d1c4910f4512de31684b68f2718343c94dd38ab24b3a1b2d19706c9372e03b91669b8f154c92c4b898b822e226e1c5510a3915262a485310ad536ee6dd8fb1065e3f0a6ddc33b06463f8a6dcc06722d536de09a819e9b6b0c8c19d83351fc50fd63c88e7307ea0f6c75a4daf894a1c363a7870c8437086c7aa4d9b9f5e3cc40f28f028013059c08980090135361e2a981da9aff35fc1928d869b2b0cfc1938ff297ab39b40f18bd49b233b3c99a8d9a8897112c24645f58bea36446ca83e71b3117d62fa83ff07d237e22facde107d6376a2e5c5cb0be9360e2e485f483e307c46e98da103ca36ba0f8c1f11e0207ac76241f183c607c47974bd59cda07ac7958fcb1cd12e965d2890708b6246a5d2c46308d223ea5c4c54921412dde97b913501c641d45354b4388ea2cee0958454954749ec5514b19963245ba595c831074620d258ccb1903d607c47654b199e3a078c79d4af595ea36fc6e283371b852bd67ad834515e92c365868dd31b960cdc6e64b0d961a0d1419f8f98961b3e7419c8fa4960f14a45784b058abe3ffa57eceb307ce3a6257dc52515e12be61938e4495eb0ce47af4af386ba0e3a578c21b24612bbe86f92f9217d1c168ad870522ad1bc6378904895d71a3c92b4a198d1e11848698a1895d304f437a4ae7a40606341514acb898246ca561c5e708ce12748cc4aa58736287a0ebc05f03ad2a561658a46951b0b2c5c44a7f850a3aba533d0f70bf90c3e02f830e9467069434783a5139928863478397253926e61cb89b893cb) (ReplayFast.packedGroup 6 0x40cc00a8cb90c621cdc0ca83770915103649b806b062231442b643158b524c1a035c39106260d74206806b126e15349158ba080d70e441ae840d06260d5c62883151ac21534035440d89a21334636431587220d742368c5106520d0c18a8c65180a1034181431587220d7426884cd122211b41ab8c51062a01ae18e800f00d640cc5c88736862b0bec2d8854d062a1cdc60e80c7060601248a3446d87220d742364ba18b1233f419c8c148b130d0c19a8c0088db13442668589072231441d58c9908da12340ca873717222ec42f78b6288db0e4461684d1099a1624488891306ae31441d5867b0c620e342a6846d095a2ec25c5c193033230ac246458987220c4c5c085890cfe276633d838723c211422c4c3910b1206641e1458986262e041c884510cf20e241e1c35d0e6d0e260ca838909190e461898c5109a6133c26884cd07220f0c4918bc9173e24844ec8b8106222e2c228860d0b112e2e26784cd09a204ac5e44b81889e11340cc867f072527661d583c3099e13345c08bdc8787133c26889d91796134426783c313b22f3418983ab0bce2cfc5d749d997160c4c1c8845109e21a6433a84ed033211341e18c51075612e44ec83110e6e159c1b5893697170c4c33984f087870c4c34a84bd09d50e461e1831307222cfe25c84ec926f0c4c1ab8b3e87230f0c5d0831306ae31441d584cb126e13c48f290f70cea13b407e89d907a60e44285836b0ace2cfe6b083351a0524de1e183130756133c49b84eb0d321a545c5493787860c4c27883c3097a2e84189835718a20eac26784cb0cea1a644ec893701fa0e4c39b83a7079e0c445dc8567167d2e8618983ab099e13b427886990d2a12e44ec80c3171724dc1d38bb917be179c5f049d989a6133c5d08b8c926f26f44e985e713a90f0e17d8c510756134c26784d1099a2f245cf8921126e0c444ec83c30186273c1d38bd91736133c2668b8a9737161c28e43c389a6133c2668b9f13b21cdc2688bc9126e0c4449082fb06260d5c62883ab06be14741e18bb7167e15ac5c5cbdb099e13342688bc907862edc26585e717ba1a4c2eb4b3f987235841b583f31a05276626784cd09a22f2449084d3173e0bec189835718a216a465c83c3176e4c1c26784cd1ac211a45ed4937899a133c2698b9f09a22f2417d8313126e0e4c33f919c926f1334267892109a62e7c2688bc9062631440cc904f08a619fc306838d0bc30d7c28e446d87ae35541f383eb18610c4e26784cd17160c4c2f083ab16ce17b45ed438b871a0e3c33f819908a90c4e59f8b8b08da314426884cd13b20c4c17d838b1a322f4c49b8b9a9a332cfc2368d190966319268cc46d167e2e2c4ec8313071616a42d884d1099a110c9168bcf074e2ddc4e4438b89a2133439b838d032a110c5b98bd28627276459f8b8b08da31442668c990c6a0bdc189873713ca065449b862d09190c4e236867b091a2cfc5c589d9193218d41c58313088e30b42668d19074e12cc4ed89371a4934662368b3f0b522e2c4ec8c2d099a12cc5f34c99985a134426684b317a527662f08b8b0756134426685ef16c611b464c83ab18a22e2c2f08b3f0bde133431a82f713b222744f249d99716178459f83ab0bce11b464c86350cf63464246838b0626111c2f784cd074e276444e8d2582aa056417b802b01522da483c4d198b5213345f249d9899a276264cc3ab18a211b45c585e1167e17bc26682fb1932110c1e5838d0df616a465c87d3074e24ba64cc4d1099a2d8a636c38d0df616a44e483a7179d31961c6838f0cf645f2616c485090e19ec8c34b6f82b62dba59fcb8b0bc20eac26684d31a5a2e9a2f0cb8b08da134c26884cd0bc230b459f8b97171e2ea41e084af22012cfe5c584d1099a2cfc61685e1171611b462884cd08de23fc4808bc313ca18b465c83cb188b12cc2424c2d9716133c26884cd17922eb62378bb68bc32e2c1d584cf099a17845c0cc6517b517865c583ab09a613342f08d19174d1786628846d17162e0426685e10e6e0e340ca82f7088627942438645895a23fa2f0c46d170219ec2f083c11589178633d867f18a211b45c58b810cd2198c26688ff120232e41e584850dba12342f0848f144a056c1348b7f23b60b1437e878f0c892e6e1e58cb897032e2c26884cd167f2ec426884cd171611b42698b9720722cfc2678bc906ae31445c88737071a030c06380cb13920c741d385090a9a2f3c256912f1702083c660859503ee2c525c8c4d1099a24442698b97099e2f24489867b19720f1c5624b8b88e20eac5c584ab099e13445e584b9097a2ebc2f38bcc971711c46168c9908e20eac26984d11716134c2688b9117352e8626984cf174127961c6873708860c440ca8631091918d64f2838c8c6318c431a851c973b16a439b446d89a613442368c4506ba2e6c2668b97075643dc5ce85e7171711cc5c54b918bce43dc5ce446d988a0d741d584d318da349423690f7172240a45d64d2598da31141ae84d3099a2e9a636cc4506ba0dc41ab8c510756349463684711a5131b61ab83d7078231b46aa4d2989a6133461c8b8e9a4b314417c8c4506c61334269835d08e223ac5d18371075634945d48d29171e34b62f68b529a530f0481f819308aa15342c885669a4b13341ae84d31a3317a45a94c45985a11c41b88c2d06ae31441d584cf099a))) (q (q (ReplayFast.packedGroup 6 0x2e7c035841f084a0f04180812f06ca183c0c991aa8713314426984cd062223b447584d1172e133c5cf806b07120d7c1e58303249a109423691bc8713133418884d318a213445cb806b071211bc2ff4389899a134c2688b970ba6173c59d436785ae072a1afc3111742112c9428b9086270c4426984cf099a2e7c25a8313099a134c188806b099e2e7c6288151030a2dcc84b43578e1a129a189c06b0622134c26784cd173e2dcc0a88c5109a22e5c1ba84b7090e0f04300431180d614d41888357062601ac8c58651095a18021aec6930bf10d5e1ab835f0efe1ddc1ae831100d6178c33484cf0cc6133434d8bd9074e273c34b8b6517ba2c6c8988641059a28d21afc06b0bc619b433186190682185a1aec69d06210d5e1888589062619cc03583c308e213b434a90ab081e24dc2fc431386221a74189806b0ba60c4433984cf09a213345e490ab099a0c4c267831100d613445e4850306ae2f641ae83a7083e481c4e79033009e41e21abc69306ad0d7626784cd17b613445e4806b0ba6140c2858bd90ace157c2298d031aaa11bc09d8bb707d231da1abc46f0bf90c4e03585d3062219d4338835d071a0e2439b431180d61334189839109160d7c18885030ba2174c2e7836720720e2c1ab8b8b0712114439b841b0b522efc983860c86af133c266835686cf0c44562848a86af1e4c5db431186be122c1c8831300d61334188836706ae106c47f8c5119720d744f24357926e122c188836706be0e4418984cb099a19141ab436785f60be417b863486af32e41ab840d0c6214741b3873708921a12188c35f09160e44189806b099e132c2668923176e2484207842508362e04188844b126e32e428e857f0cf2161c7b4457f88a2066439b857f0d090d7e24583910626133c26685ad12462edc4908b9b06be0c443c98ba70bc224de035853b126d2e9e2458391099a133c2d6831317590d7e2678313099a0e442d68bb709161e4c1c8848b0b5a133c18984cd176e2e9c5cd8921124601ac65c839303320d7c28e860f238e413a5d3c06b0a762e9a5cdc391099a133c2d689211246122c0358c5117360e2c1c685d319712e6e1c885ad099e0c4c2668bb709161e4c1c885ad18a213342678921124632e426685ad0722133c24583111242248c03587370186273c1d38bd90a6a2e6a2d6c48b07220c4c03584cd06ba30b463282fb0ba60f04188844311fe16b48c485350c6116b603585ad1b8616c449b448b975e0c4c1c884cd09a22ec44888913099e2f240358bcb1eea0d7429a8cb9230e122a5e5c4cf099a13445e4835d099e13342688bc900d630b4632840908261534225448b8c6214741b3848a837706ec01e80e9213d2ebe1c884d1099a0c4c5d884cf095a2f221c8c4ef09723bc418984cf09a2326c5d74313862613bc1c884bd06252dce2e885d323810c4e1eb806b0bfa133c26684d106262f2403584b3099e13342688bc90c5a0f5c1ae930b0ba630b2579c54d2455162626784d117950f0e26784cd17b50c4e1e183131de20f5c0358535099601ac26784cd0186273c1d38bd90b523e2c2c885f888a7114c60c8d02889319e4224838887870c4c0ca8b7307230f5c2fe806a86270e441e1831307222bcc221806b070e30b4259909288a70cdc5fa4391862616241c88737071e11c422945b18a7640cc00a851c88a716b403584cf099a248429a8dc287230be42c485b106260f5c035845307220f4c2218027072632e45d3c52f174d0e461898471072116c62d8831107252e9e638833718110e460358589099a133c490812b184a0e4c18883908b131624562c06b0ba6132c0958c251f15162681c87370b52140c9838ac500d6174c2ea85c70b112b1628193070c1a133c5ef85651559183603585d30baa171c2de8589899e13446988cd71aaa03c41df87350e420d6c28f8cc123723132189c06b0626183433f858913b3174c85545898cfe49f403585890a6a32e2306c31307ae01ac265873707263e2c18884530b12183449bc52f0897112c67e83411a05183617c85e08b13133c26684f11241114e17c853b206600542f0439185f214d468e43138786314403583910ba619fc93e85ad0b620c4c28e444b866e0cd46b043918cfe27645c043138cf60c4c0c9835d08960e3a189c0150b6a16a433f83d7099a114c22883872066326c497887b074e1f4c83a847f06fe02b412b885480d70c4c1c8806b075712ac27643578a16143c188840c82ab0554015406b87220c4c62884d309a213340358b9711d623b41ab8b9107560f2c18184ad078211b6307812f8c6204bc69a851c87970f2c194834318090f2e689832d18290eae18984cd09a601ac1ab84d1233a2e5a097c3cb025d0d5e26684d300d623ac2688b9706260d5c23683ab025f1834097435787220c4c1ab8c510c1e15346b08937068630741818049095a46ac0c9836487571334269806b11da23ac2688b9707220c4c62883ab063618c428e800f08da2e9c2c483631589162626684d3171e40cc2348d4d07ce33f2236c31b001e49841c8831318a20eb41e090330b12304419c8cfc881b32e41c6839306ce0664827851c80d711b41c8806b07960f0417d831318a210345c8903306ba005465c838c97232e4467e83211a252e46194833519e110361c8835d00d60c44236839107960f0417d8c51081a) (ReplayFast.packedGroup 6 0xb3c174820525d1150e0d1834d8d22157c235834c863b03e406180670a860c742a891428a8703e406180e10a8619fc8a0454381f2273408a806705ee150c061812b01c20a7c4ec8079165624822a1c12b01f2030c07089cd00f21dfc08a806705ee0a7c47f80fd005620d441c88190abe492a07ccdd30efe27349318067063613fc28485550e7e036c05e82f70dda01e48ee870d032a142c08a912513b2273c2a1813f13b204ac03c90ab01f2040c1e283030bfe1b54740907f13c9150e1d1854293cb3efc80083ff1d512766238907c939f2acc5488ab514d2157c1cc82572492295c1079027059e2adc53b8dcb24b60b2c7d2470da24a44e409f90ab078a0c0c386473f80ce0c6c2aa926322d61bb44e68079022a0bdc38b905d027e01e409584ff215603f4015829f139e1cfc1739125047639a24e7c69721061934342473f825601e4342871716d218e439f905a939b1c444e3c77f229925f62358565069924de23790aa924300ac07e88ff827e42aa3bfc54d21cd1d1e0f08a508e8b1604157820e8e7f1c5c34281570c711b5636a8e8114e51c462d48db8836f397c0db470d9e860cd42d846f192d6097453446e19d7639941408e828dbf090c8b18c7e8d4725f48cd466d9d52035c70346699dfe0884719466393064a0c59046619dd60b9c3424651a04e1832322c3a90d891906816824e8c6b0f14219460d94f22aec5438ab9088a2a022f0ca6d04ba25ba2eec22720cd173e1279043159d16262bd85888b6316c476381e91e1516c60f781e11e69028611180a08b5b19cc33f85c48b1331fc104808f049d15fe1be81828ae3030c5ce45698af608c45f741b7836e3c3223cc55f08f113ae161826b233e47448c744bb89761a5427544f983be42e4034824c89eb0a04143828b1cf513ce279827f050a3df2279ce8d04f23a1a265c2cb0bd219220b7c145058a05ba11ac235219d12de1fc89ae896700fc922448b89b2457a151c2d903950a86060935c852309ac3ad87570dee1bf415182a1031a07d414881cd049504ce162910681e703cc090813321e10aa61548276890f14ac4d7447988d61a441d1935088db0b3c8444453873e456a225ce692141112662a8603192d111e34b82d305d1111616183aa881b3d8c1bf40f9a4fa11440cf80f923b906de0db8e5f1f0209fc74d41c38a9a428204cc0390386485c04c43db8a1e141c2b44251836609420eac6a303a9028601b816501410ed62d1933c83ff11ac3478565039e028c4e6877d03124bca016cd43005a324c0ce84d509b607fc005809d1a2e0cb460d9073046e1654188c0e1136907fe6a1832b068a0ed20fec1ab00fe1a7a04ec4d909b60c42016c4471a020dec01684471a0100b626d81fd183611140168cf5250a345c1b68d43189634bc0ce838101ae038426a84db136a16544bd402d83fe3404016836d1a5d00b60fe8c1b03fe340408a8d17005a14a46b792071a860ca46af402d989602040fe8c1b03fe340408a8d1705de00e422281a7037e1b5c35a809d081a1aa402f802d07b611246b7402d87ae00b48fa800a813b020408a8d1718ea001487790911abe354c21d809d01a217746a14449881a0a2c90543db8dae045468b82ef07b61034354805700be376c7d78cac87b731d48bb800483ff07f460d8c4b0072111429581bf0dae1c4417f84d50d02136c1eb81ff1ade49d46a983e907b600146af9285168507fe1f983ff07ce357c63a89c71aa507f662581fd1ade14a40ff8d2f03da024c65f8af101aa350a0ffc1fd1ade14a462581ed010200e4222923a83fb312c01c8445034e07b406981fd1a2e0bbc199800b0a5e112c69780810892340404e81ff0d5e1a7c20691ff18e9112e0498cbf15e214ac1b68d0083fb07b40ff8039088a136426d90cb195a112c6978093197e08fc0fe444b88961124680444b81020bc426d84d9219632b417b80d303da07fc01c8445034e0ec46a9809d0d5e1b7c34f8ee7081a03c465f8c75000a33542bd842b0a9a17542d841ff89b2136c02c805b03fd112626c84db067e0c9c00583111a2d111e26d8d4318f20c8419c800b1a2e4a1460d4445888a084c65f44458d06067426c84db0442312c8dc824f06f6432c6808d430642345a221c52922f2360a206c0eb01d233545418d5287971a2c92f43c381d60fac2e483bc83fb01fc1e184f509e61b840fe43c3837e0f0c36884f90dbe07f21e1d243037d0eae13586250d0e17a496f86f30dfa2b9a1c8c26b23b6042c3788700871312840d1919886cb125c3c1435f893215c43a2878286bb198432f83af087e11e40acc7470e7d04be2d9868480d704bc0ac8a6700d505660ac8473025d0c462a6831682b304bc1d5806b06be14ec097831109a6133c2688b9502b2109425e84f10ce627642fc415989da04ba0aac15902a90c4e0218c20825f134426684d306222e5c097835f08de0e24628910909a213342698311172e0e24097835f088e110c62888ed11d6133c5cf806b08a64984285831306ba26d42fc8b6909664462189c311071204bc26684d308a649842858db909a22e5c1af844518a2133c5cf806b099617e43168684825f314409790330606013c072831118a204bc819804f09a613345c78313143e26cc4da83770b2216545d48b010946025c624412f899a0c442698c5111da23ac2688b97099e)) (q (ReplayFast.packedGroup 6 0x68400f850d0d8e1b24091812503be291c00f850d03be2a1444b88cd088a246a542c505002e072400f850d05ee0bec227807b0ada11bc6c88829104a4d8440e4a47803e14142868017107e072403d856d1b21235e092812321120af441d8897119a0eac48d483b85ee0bec238844e8fab3b2c2d5869b0a0a14342b685c48e23025434b865b05d1139e34b82e905a62b321c8c4e70faa3e741c890890e22196c3f047118a0a144c31d859a8723139c3ea9089057a1a748eb915905b21eac3e087b90fc212e43e485ef07221ef2273c4e70fb2165427387d90d361c4441d82e90cb60b7a41dc4e70fb21a6c41d875905d21c443d589e50f8a0b4c3f0839722b520ee38887ab0f6620ec17d82f916de1f442478777088e1f8434591a289cf139c3ee483b858e1ee2273c691091e1c443d581a313ca1f141ce84e70ebe167c26988d70f820b8441d87b3148e1dac30487bc948f189481387e091af45643d9883b84c21eba388c9e50f8a134c24782f905f61ef417187dd0d1e182438887d90b3e0e7441787570ece188436e87d10c46131c3f0482f8d1e11ac27047118d36421481582e90e221f820b7c36720563fc204ac0950f7a20bc3ee860902de3e743ea868f13ca1f14269851700520bdc17c9085158a1eac3e8849503960af494b82d30f721f0413591cf1f060e0c7c3482f82de1a6c17487e10fba05bc7ce87d50d36145c0148505002e0be417d82bd0e222dbc8ac902b0fa22a143d587b904ea17ec81881a30bd2291c794827f1f291c4615e87bd0f820eac3dc455985ea0bec809900b07c23f420b7c9e50fba379c0b787c921521f642af87c507320bdc3ea846b1fc63ffc183846f0f9905be3ec855f0f8a0e6417a82fb1ff23f0c1f09002812b05bc04a4247848e24d4348893c848f1a343478930846706e4383416f82de007c289850d04661a6c8158ac8846705bc28285130e2105be05891d70cea0b5c00f850d204a077c12740958ab2009400b80b3048e08cc41d809502de20bc2cc8af1127120be2ac8025002e02cc11989e516ca16546f382f505ee3f047f08325200505be4f28b6522b22a142ca816e848f2cd41168b3682df0684123816f104a099446b42478c561d648ad883304ca24c2119c559004a005c059883b003e141417a850d05ee42247ce822d04660b6403d856b166e2d1441b883f048e20ba5b2c59516ca24c41d088ec96cb0e7c1d488f09077009400b855901661f942ca82651019091e24d824710752d1600f85050a1a005c03d856b03be364259bc2f905f6465c24281950cf6093259ac2f905f61214595c67105d12bc624a892c95cf099442d4acd803e144c2868ac983be3fc2562c2f905f64402542ca85093612844914a859012124c4034a7394e6128c250890094e71ff424e880894d304ac2274a67821617bc8724a6385f20bec3168c4491ff12d447f49e58b6a0bdc17c80cd0729273617a82fb1399273e17b82f90b520e524e6d0091f9e0f9c80a49c78b520e32490c679168523fe0a8919690a30bdc17c859d0b3e0e54470470d8e1a1562388d0850b351c360e580ab0f9202c4482826310a1150e17b82f9016e02e42a146fd819a40da330d02305d1156617a82f906fd150e470903710e5081e0a281a30d1e1184829875b0eae1d643c086fd0c5641a40b68283020103e698b8efe808b150c07c80450e2247ac08a82f70e1a13fc284850b0aaa15648588ff1040e19840e5470d81f249842a8d02d2325150e2ca8044840b45ec8c99262808b15bc07c8543040a04540338305205a464c2a8831b22d60654060850b0496445c009804511fe080413b82010a1613fc03990270c1a17ec490869d136a3bb43864921845e0ba247fc11500ce03e42a8919322d6092c18d8555018a23fc0978eeb05d123fe34b8e688e7f40e4038470d94ee257c53c89a1034a0d3236ac639050e13ca31cc6391cd609f472d463984f60a2477b4551a32645ac1274543808e37c40609067224a13fc930911104520382102d02d01f20454033919324c60c6c8b5850b0aaa093c0ca80c1222e004c09f90ab227226d495d84ec81f3019c6e980f900f6012402382050efe16c437683352271081607c82050bc24d3455c859514b5081607c820502e2271c4b942b1a56a0ac431c431d8efe1712102c06701f201ec02380450086004418e82d7040a05fa18ec0f9204e0c742a186d5059e154455b8a6f04ba04fc8f28aba8dab072c84486518de22aca2a8c0f9063a150c2a88a8514c6097409f91e50ca1154607c831d0a86019c03d80430022011c91982bd0aa20eac52f825d0b2a29e22a8c0f9063a150c530825d0b2a19422a1d02712e225ac4af9089059e258c2228960863b03e43bf902700e60c142a1831d074625b4388914c8a87409c0398305034a16541d2834d157627bc7c28a78863b25c44af89470d8a150c4b1896d059e072a102c14f246503e608a806705ee273407c831d0aa21c3436a873f018601e496a902710f62d145978205166e111459a473fa5aa2b241308b408e1b0c74129825b0aa203e406189cd00f2045403382f725aa1b54590892f204e08145f38b6d170e11145be46d5863a15443bf8dd30daa11ac83386ed827e3d0a36acb6501f107fe30481fe8aa30c7407c89cd0aa22d1c1298b65164d154607c831d04c2096c5b28acc840b) (ReplayFast.packedGroup 6 0x23cc39487dd04ba050c49e46fb85ee0be41d283970fba1bec47946c385ca12e449a89130eee1a1c26888250d861df49594825847a141400b82f70cc2168c49888ed195e273c26d81950c7207247588833222e3642361c2f905f61d9c8f686230d8520761df85170a0a17ec17a82f7091a17a440bc6390dcd1c0e3af811d13ea1382246c09511090efe3f285170a0a17ec4d083bf04220eec44b84d109720214239889f102e2004343848d0e061fbc25081a30316139444887570ece16840a188a2902f0be417d86250c4622345b7889a901b0bdc2d085a3114632bc44848018c12222a381c11d05ea0bec38147e58fca025428280172062145c2fd8029003e143417b87f3219a04fc0ee82750ada3644937881c8fe712e420e83bc8fcb145c28285fb05ea0bec216813d08691f5698492b28f330e5c0a188f68317168c0c547898c0e0bdc17c8a21146623dc37d87e08ed312e42b2825b014622ea1ddc46f07751b1e3bb86c7097219842af87688eef182445b47718d121a1c49e475589a2133c4874711a2aa1c42394c2f705f21bea388c2f505f20dfc0568eca8e07130c21a46f98c1223022bec6090fe512e622b83bb174a15f417d845709720bd421685170a0a12ec2fd46eb81860e52367c3411f6d15160f08db2897312e42a284390af91b1e172809510f91b0e4918b6f11a519862cf85a111da279443e44b98a8a12e422d8463120d15162a2866111f611a448d46ad84ba1562330c4b90af912fe25f880e8ab3025443a454793ca21ca2a2c4570775146e2d088f0891b0b941dfc09510c90eee17b82fb14d10d5610982211c4d0c2e0cb868483f3010429581f901dd0c2629592fa85d7025443942b3829e0aca042c0850a0a005c0e44085810a18e417a82f7021b4d0419083371fd9020e075810c80bb020c02e426d89a2133c1df4085877a151c04283ab07ae145c906408585ea3c242468355010a09fc28d408585ea0c247e983551e12151c04284291125021617d82f51f8e03c40d387291d2e478c17d82f51f8e03c42e682f91f760bdc7da80250a260bac375873104da0eec14c830b0d3e02140408f5d0a8a38ea184c2fb05ea3f1c78482f91f760bdc7da82eb06123a5c1dec13909190d5617a85591efd0c262e48529034e00f43aa80eb0da21b6439883bb077a0c2418586cf06aa1a7a2acc517005209d22a3c2f505ee151c7848f1106423c622a3c547091a145c28282f505ee0be417d8139085e18e42ac8fb51fce3a7c7ed83e10ee623f47f78a630c01156617b82fb091a04d422782f5027210bc3308559064a3f1c1f28e968cc320a447d830711c2279475886ec8c731414286856c8a8f0bd417b8fcf1fd60c847fe451b82723a5a273c85b04ba0254421448d85ea0bdc2d742939d9a078414943f58b42167c47989e51109075e2a381d687570bd417d8e731fa60e4675d83e920190d9e531802505ea131c055840c82df115c1fa416d825620ea0a1c2f705f2271a04ac095028605b40b742a1815a08ea0bcc7f7102611143f9416f8a2e00a40b7915904ee030400f8505004a0bd4286801705f20bec2fd81c903be43b43b8824f03ea19d4341867b05d20af41169063026a04fc09c819f086605748178485091e0a840bc89a08543379c17a82f7052339fc0db83251d0905e63f788a71f2e22320b7c1710182146c127416d82860254531908305a600942899027041a449c34180c1223600a4286815d259a067a0a1c2a1012b02541c8814302da05bc1b381791146099440e41798722123c17c82fb02f212fc1d59159210a475c33886750dba20fc148844510490a4649e893511b22e0c84082c305210eae0bc83ab102d114e168866087570e44131883682f3007c28681df0a0a005c0e48517005209d41c8817903722b9c16b8de71b2204e484285fb02fb13d427941798a0a005c0e48517005209d41d5817902fa131c26186010c7240bc78143ab803e14340ef8505002e07241c88517098e130c30090a1205e44e406b8e1c86cf0e440b7880d04ca1f92164c1391d0905be34d801f0a2614340ef816f003e14340ef90431f3a0e444f287f90fde20241cf8f9d1012072c15e8199091e203c16492511026409c27342c985ee0bec22b8461089e20020b6c143012a0e44247801f0a0a144c286816d0fe60b2416882d71592166a164c505002e0d9c81888490a2e1414460888b059217ec45f88210bd206e47814367a2b2222c7b08367116e22ec84087590eee230445588bf0c4a0b0c859416da10a1fca0a1c0950e221f548ac839113ca050c05c88f7118a05b4448844511e5050e4f287d522b20e44247814302db0684247816d115e22fc460888b11561a1c2f48625058a299c32188b10f2e1d7c25684b9116a28bc45b416d828a22aa0a1c9e50756456400f850d05f20bec0b68143028e0514468848d0ce219ec17481df1e5d0eae17b82fb099a134426988ed11ca11c4534416da2b206844f2801f0a1a1b1c3b1878902da048c09286ad0756077c52343ab91ae0b1436183ab1122114c44f46c3926a114c47946ad85ee0bec46e888d11b2233430492b308ae113a0b6c5170a0a17ec3c482e30d5a064436186f90e061e6446e888d11b20b2c8478609256605b44648457020a43323ccc799114e4b244a247998f32476c13589a10d0e04ca363c2e322b2))))) (q (q (q (ReplayFast.packedGroup 6 0x124448b820709c21d6c3c0809511021da441b420785ee0be417d838b077d02de12380bb016e23f449184b9210a201c0d1849f1b2e1d643159361113502de31380b7099e091c04280bb12021b1c0c5c5ed113d048e1d7916c816f091c05b81230e52062c2cf85a1012a21ba0c5c247010a02ec0c5820704671824458420785c212e456087fd098e0b6c386418b848e02dc091818b073a1ca431384cf05c2021425c849109c21d5c3ac87670c560d9c2be81a326c220020c5c72905c2021425c88af0c122b041b387f88247189c26782e1010a02ec17b82f905f61f243d184910f9a1ef430481230ece1d5c417839d07161f12091c59f0b421f144f287b4816f052431384cf05c2021405d84b9034a0ea47078757016e181c22c8122816f12e47078757099e021405d80b711621824091c7670b3e16842a388e0816f133c24886ad0972383c3b18757034a0bdc17d818b04661d9c302845502461b2405b80b9040d08ce2cf85a1040f22bc4f28868831712e470787570c121d9c2d080950c1206942af87a10bda21920a3c59f0b462202042c095110a051c49a84cd04661d5c0c58247127a0fd414b82070ece181405d84b905ee0bec12b8084840f081c494862711b2188c2238944852f0b942464233828e24d405d8907040e24a4248818b048e24f425c8e0f09c21f741ce872911e5081e10388ff101d081e0a3893514c6251417d82f916de23640c58247097208ca042cb430109062e0a3893509720be417d818b16de298c46c89450d16081c25a880f0467068c162879e840f051c49a818b14c6251405d8907093a145c28285f905f60be425c82f7090a24844e6418b828623cc0a389350176241c25c802505ea24a4248818b0b2225143458623081a081c3cb875f1b2e0a5c40780ab0fb9081e0a389350d1602ec1038906831716440c541f78052005c090418b828e02ec49485170a0a17e44a284c90316145c28280bb0bf2009428980170156165442f8095041640bc8188e2a83170bec45f8147126a050c47987dd073e062c7fd80bb2052241a0c5c14311e6051c49a8a2f0eae0b8c311868b03ee062a103d0290c7d07de0bd81ca8317050c4798147126a133405d890709720bd417b82f905f60eac0c583eb07d23ef47dc83830ece18145a1418b8176241c25c83ab028623cc0a38935099a0bd417b82f905f607dc5a186050ece0e0c74883e71d49051e0a39155097a12ac494816d0316246a0fbc2f505ee3a841f38e8e8317051c8a7880f0176241c4a284a30a2e14142fc814311e60bd417b82fb075e44543a48739031607dc1838fe907fe3eca0fbc2f705f20bec7518ea707023a720c5c147028623cc34c80bb120e12e417b82fb020a1004278813b060e3f7419c8de4828f1dec25e84bf128a051c42f82cd0315051e83e8147015a44120c5c095110a0b943bd84bd128a12ac4948623099e1dc425f848f127a0fd405d890705ee468c3cb878f0e3a1d9c88a8605254e246a0a3c77b097e1f740d08f730ef612fc2558929028e12f44a286230ee202ec4838a67134102ee0c580bb095e24a425c82a5126a1bec04a88851342409c842885f0dd6203c46c81a3028e1254163862703ee4164271418b831608cc10383bb098a22cc41681ff0ab1131617c83a5072e0e8c3e688e50ae2245a260c731241110762b28a3284670a9405d420783160eec489418b8176107410382a50a2e1414289850d0316164c42b418b842202ec15282070316007c28282f5002e0bdc44f90310c7201ec1198832883b062c00f82f5002e0bdc15fcde700f64292103c18b0176081c1d283a30b221f62103c18b0176009417a801705f2107410884c1040e02cc1bf42078176081c0d284c4840f02ec260818b017612bc3e8841d04221ee415f87ab040e1f0404a86ea857f062c05d87b90a0a005c20e82112062007c17a850d05f6047421780950c721bac16d87c1027e0afc0ee81f10f5d10760c580bb083a16643d9441d817616642c884e6877f0e5c1d188f0877b23b41cc8930854b1a54982418b8c3a062c05d84af0972145c0148505004a144c2868017012a1a5c8138639260a40c442b820b0dd6227c404892310fa0b1c13b88d3028e189c0fb82a50e021e0436183bd084610741df46c389721c9c2b288328c3b421405d44c5898a178c50c44c585ea0bec08e84c50869062e3478607017612bc25c8095204e1bac30e90850316226c3f7888d10ca2034560418b8c3a1a3c30384d10316201c3f387f70fd6052431382bf03ee0a9437f879b0b3a168c36187f883171a3c25c81a30e06081c43c818b0e5223a2103c2c1092a081a381c1a3097221b40c5872911891bae28b80290a260b4c13a8aee8d870bdc17c86ea8c3b0b84172886c895f12bc56242b385a20aca1dfc2f905f60efc361870308ee1872381cf6f05023d32361cf6705023d2a30ecf4f05023dda1dfc4b905f20bec7708edf1db6107423b8ee2817702ec4a285170a0a17ec1df83bb123e181c25c82f505f611cc49c868f02e61b0c3c4861d10261c0c3c346c38aca20fa1dfc2f505f610cc3f9842c82e71e641d1894081770eec05d81731236182c45f41738776181c30488b281770efc28b85050bf602ec2f482f505ee205a05dc7e5077e20741dd84b90422021423986c30d16246c37d88250b4602ec0b94825903a) (q (ReplayFast.packedGroup 6 0xf4c0e8819102460df409941238fbe1eec3df87cf0f8e048c3e5419191ea22b446f88e31186048c473413383e204cc3f887f5100a1fec0918810826704cc46788a9118e235446d82e30c161a249a94133835e141c28a81b30b3608ec15e81331172249449f8123120504ce0d08133121224ac1af88a48267051417081a109a6189434481330f2e1e3c39681910ece10f460f41238c16048a0f8c8f9123a232c3ff8915121a188c1628689028a0684533889483a319fc99d41938cea443a0c5c21b1c61056e70882171da9042610982211c3d041e43388830212041c0ad886b036a06bc0d88863103209ac2228887031621fc151884103720a340f48ec28317056c4358883088a221c13588190212041c0da85b90ac20f6c1468f7b03720b644204107820e04260ad886b10c60b041618109110d05e60d781b30541041e431810702f2221a083c107021342143f44107820e062c443886302b621ac0da81af0362219c40c826b021206e442082d9054613d41ed813903e104260da81af0362396c761813903ce367a083c8830316221c43185eb0bca056c43587a7036a06bc0d881b3020a041c145810905063ba472c8ec305b2210443381d11031063659582b482b706d40d982b30fd21464283886302b6437c44382cb031606342fd818f836a06bc2798f02831b221c0c587e910c60b2c28c81af0a0e06c409c85fb10323cc478181e31ba9062e0bc886282b70b3c42082d3110e218c0da81b305661fa428c8027035e141c00a815b10e21804090810b0bde39e20adc15b230621ea0adc2d3110e056c0bcc5e91105056e1698887036a06cc15987e9017221dc31182bd071211ac44140b982b602e20b9c6490cbe191a051c68f014505be2a790c482db079482341499ce61e440b78390828f16bc0a48147066a0c8c6f141598fda227424a88988293051c6eb83291bb1051e1988343067a3ec20a1c4990946127c5ee40bb9c623e8c0b38e88817306d40d98637057502561908e7e810b08b477540298cf61972012c33f1ec9007e34584e4802f005c39480b9012a021400f8591048e24c41de86610abe16fc04280b90eee02ec48084b90ede1e040c58614803f1ca400f8095004a16642c8884d005223c200fc09509720bd417b83970b22379c9a080950b22379c0a34017803e0bd400b82f702860afa0a3c2f505ee2eea0a1c591012902e687b8094816f0ebc21f818d21fd025605d902f0a2e141405d85f905ea0bdc286856d0dcd00a612b8095088e21b2012c0291bfa0092014c085017202dc14c8028804b02e405b8299010a0094014c1790fdd00960ac814302da021405d8025116211144494025810a05b428b8505017602dc2fc82990052009428982f505f20bec2f3849d1fae025413b820f1f2a3ddc14d8fad02ee0dfa0a1c48f010a05b4343862505c202ec25c8147040e24042668143012a238443985a30ed61d7c1204147891e12d40a4808502da0bdc17d8159028e181459d4147891e051c26685e70d0e189417087670f1e18fa0a3c09505ee0be417d81730716051c28d886e82e7123c3128173057a072a0b9c5e70d0e12e432187950f024ae20acc16d010a22dc222889e829305b404284b9029205cc4898777124622dc091c12302b20d920b9c16d010a05240b988b3088a225a0a4c755010a05b4343862505c202ec25c8207120223f447d8149028623840c7876b0b460baa0c7c75f0e861c7427284e108f606241c08440828712e44f28729028621cc3e489051c1e168486b41738eaa05b404287a302e60b0c44d41738f46181c2f386870c4a2b0c32181a50f1e1f4404a91ed0e5221e42d188e882db02dc05c881311fe02dc05c881302da37f449c416d816e24b426780b91026063c04286f90176242c170868f092205cc3ab8767012a05b444441738d1e12e40b984e0831f0be417d86210c4e1b7449640b983ee02dc04280b91272068c25c868f05c202ec485818f09ca1d643159361114d05b62d185a111ee050c4a040b9810a0b8405b81f70176242c0c78145032602e4346894122aa12ac496816d09720d7409288c083270be417d86210c4e187c49640b9810a0b8405b81f70176242c0c786f905ee0be417d80b911ee27940a18c9b111225041c58755125a1684119891e8173021417080b703ee02ec485818f0df202e44a09155095624b40c980951111064e26982e10b461dac38e81928173134c04282e1016e07dc05d890b031e1be42cf876b0e3a02e43f08711095624b40c9c78302db05b448f40b989a6021405b81f70df20b842cf876b0e5a02e40b69121123d063e37c84b905ee0be417d848f0932127c4968939232e121464d871122aa064c33c862111ee1f844a0845509a6167c1d0868d123e063c3b541f782be02dc170808501760bdc17c82fb0c4a1a1c0fb848f14e6126c251871122aa23f410387c9120a465c2428c9b0326065433c88e10a86214422a84d30ed61ba447d41f7858a02143438625016e02ec25c81f7040e40bc321874b0f2907de05d85170a0a02dc2fc8625010a1a1c16285e70c861e543c081f7012a12e41d5850505ea005c17d813f0c32186c2fa81c91d6218242ae8bd5104107de05d815f03ed02de53180b684674cac3c140b7a1ee02da103c085017608ca05bc591010a02ec25c8247016e241449889270f46) (ReplayFast.packedGroup 6 0x2d9a16ec2dd0972131c24b84bf1732123c26a8197030202c416d8b2485bb12fc25c8b9924e6138416e84b109aa136458a8b2308ba3412270d2730972131c24b84bf091b123468284d909aa2f4c22e8be8898f12fc25c8b99091e13540cb84d7163602c416e818109ae13545b38bdd098b17bc26a84d909ae40742fe813d1acd12fe25c8b9909ae127424882db05ae2c7a25ccb9909ae12e416b8b0889732e6425c84bd05ae2c4225ec2db173112e65cc84d509260b5c58544b798a60a0461744b189aa136426b8b1516360ebc58544af97520e6c4ed448d89aa136426b8bd317ba0ebc5e1447d89b611f4248849317260e7c4e2447d89ae136c23e839f1ac511f64de849d13a911ee26b84db0d662e3222cd15d0a664232224cce1199a05dc13f8c668883322423b8c8e887f324409e8c54887b34ac23b8d4e86931e141a443db89b2135c9398a831d661122164c197030234cc082800484ab006403d41f9992233fc6698d4f03f234aa0daccd304fe32420d8cd5b0516323a0d7c19918fa31541408c5c8333180c66d827f192d064626c84d708ee355a02cc05900b600320c7c01d16e104ce2908525192d03ce2338d96816f1e5c38e87950e8202da067c5870b1a0bda04ac0911b6d009e1cf83a1177d008e2978724803b284424d8b66802b04cc05a801504b21eda00ac015003a16a401183130b89008e34d801d803a008c3eb87db0f5a0f6c0da81af036215841648d908047008c05a825d1171008e08380b504ba095449d885905b20b3c49f844511a9007608385192131005605a823d003a008c0678027031e06440cc84d5020e14640da801d035e141c2878015063641f48c190f701e640cc3008095036d06661cd81988323063c0c8802683330e9447541918736223a0c7c7b7031e1f7c08384410f7e0b3c0c8418f804e1f0c87b83970fa5009e0138199087e1efc0c7843d0fbe1edc220c7bb088a1f6a21ec43d0f6110fe05a825d004d066601380b5087e097405a82570f61009e0cc8441004e02d408382cf04b2208a013c441004e02d422c825510a911662208199016a116412a884b0172214a22cc1a5020e0af422c884b05a644fc430445984aa02d2220c1990882009c08382bd0f521f4c3df81a301721f3c169913f0fbd10fe16781068333110401380b508b209643f18831016a116412c8191087e164c0cc8633114911660c88441087e009c3d487d30b261edc36287de8883041c16b8190887f041c05a87d7087e202c12a82d710b110fe013892f0fae041c05a825510b20b64167893f11421b1446a4027816a009c3eb8259106910f616c8106804f417c6fe80271d9e206c18980cc804f141c28c85fb004d04861918e44804f06d40d78e810d32009c00a910f024110760938140880314d425843f58a5a166a037c06f21f10fae24d8dc887cf02ac26183d3871206021dfcf0305063ba2065c0cb005505163128144877b1cfc6e943bb80ce1cba189c50f0a0e15b200bc01706250eae00b86308723005c5d14155802e05521c5c0171e390e2600b9164829b005c0a64383802e32e21c0c01722c1052e00b814a86e7005c8bf4367802e47721b2c01722910d7e00b91ae86bb005c85742fb802e42c217cc0170c51049e00b81268253005c094402b802e00aa17bc0170a390bd617a821322a10bd676e82171c2d0bae7008e1c85cb176c23e83d485c7141c28c85fa859b0b34235845f12310b3649984631221081e0d1820683f30f840fc42bf8c12107215ac2bd0da90aa6297930681ff03fc15442b38a4e12da042c08b010901ae0358c68854b01ac67b42a380d63032150c06b1a890a6e0358d40853301ac651429780d6333a146c06b197509de0358c8a84d701ac61e425180d63482123c06b1a7109060358d48846701ac686422d80d634f210dc017047a02d47994009806e0022103c68b0f3d07de10889c083e31a2c87941d185c646c20e7c0c30e6d041e841810683270dcc2b8417980d6338a091c03b2439041e08381790326048c40a4193831e041c0e58179016a20d41298858831f095c05a41078322041c0998595035e06c41ed8d90828b051453341338322165405a87ad04ba20d2083c1910b2a146428383db0bf604cc41e8839103617a40838139031d04ce28385190bf606d40d78193026604e44a18f49127d04ce05a81b5035e06c409c86d51b3617a427a81331179064e05a825b1141064690f80b48267073c7624123816a14640da81af0a0e06c4430885d0bf621142f48847039e3cb479882791da1041e0da81b305860b2c41182b30fc503360d781b11b2102d608380b5024636a409980cd073e064c3eb41238322041c0918da90f59048e05a8191020e06d40d881b323d6418412486750cf6065415d883510460ba440d812323ae0b643f181998d8a20f2066c0cd036206cc83088ee816b02d40c88830832706c40d990608323041c0d881b320c2041c0668da90322064c09987d7073e23ba0c9c5070a1e06bc0d8856b227106460838da9016a24bc13287d2826702d408380cd032204cc3e94191816a041c06683a9074223aa099c39d0f85033606685b504a102d66fe810723d619d405a84ee8247098c04f40b5820e36a48f581b1232606cc8308249016a064c0da81950cf60aec0cc86750b3a1464013801d091e13c422b90f70956))) (q (q (ReplayFast.packedGroup 6 0x332c0f0922e82ef027405641438a520a042e54133804e135426c84d7179204744d2411181d2482a076d2fd21f60c22056c033001604cc3098027091e1a0c0ce824f01da050c05681e9022232146148005020a1d8421a8a83190104460bb8111186905de005802707ae4bf438986d9136e34ca056c99b0c26002c019819d0d06093c07681432372336426a84db136a16f405680ab09fa32dc10983371909050e1bd899b001604cc0f4814302ee0446110811082ef067426a84db062232320a1c19d09aa136c1888c3e8223002c01383d7000a00e40b389b705161b5c1f886b524a503b60058133192e07bc0768d0906f6314c002816704424bb406b8d4a81db009c1eb92fd00821c4c36c89b70e12314c8dc8cc4815f0cfc684404b89664142019c0330a66123c26b84db21460724008804d081900ce8468027091e136426b90a3006610dc3b2853d240100ce851913b027e002c0ce84d509b6165401989b519b100ce05680dc804f044401380330a7a16640e340338066009c09f81771bb6002c0a180ae806700cc0bb80271bb602bc005819b1626050a019c04b02ee002c076803306b233ac16dc1151a29095e0f4800a809700cc02584d509ae28a20bbc0270a5e17fc28581110b224282076c19b21ba03b40a091f7004d02be019804b09aa135c05740ed81da009a0a1c1cd1ae607ac5fc40af93d22a6424a8a968067009c26a84d900660f941ec80af08ea14ec8fe8c72815f00cc1f083d907ca318409e8cfe8067009c93a803319f60fb486e8d4e812f0cfc0054033804e49d429d803323fa31ba019c02724ea489c019402789b2135c26d80af1ec60db401083cf004e025c6ad83e11a11025e1f184b0804f044405783750b3216440ce84d7004e2c245dc826301c226f2013c04b022216442cc80af09b60dd40a1819d09aa12545c78b0b012e009c0bb4097833a135461f809702ef03844df4143833a289c4fe826301c2254a088c04b022205dc515411189aa135c0a181110922125c520411189ae13540a18a3b093a28d2057c04b09aa135c057811105b6095c16e830d0286127c2c88bd8861b135426b839714690b762488497093229042c88a3c84af095c24c84d509ae136c50e849f173d0b6e057811109aa135c26d82db0932127c1cc8b9e85b702bc088804b0732095e26a84d709b6287c2488a1c8223044469d92731a960ff41f7411187c6352a057c04b02ee28ac2cc8591022202bc51389fd04c227a2057c04b02ee28ac2c8859909ae02bc24a8b091772098454b40af89aa136426d8b8f17620c1c0258177145613542cc84d7176e02bc23b825700161354585903d153206e41ed8c8e84af012c0bb8a2b09aa16445df8599161600340e68683033a135412b824f167904460258177022228aa0bbc04b09aa135c0bb925d144905de26a84d70942126c5db4111809634dc05781771876123c0ce84d50b32165c0888a251616025c4df837f01be01e48194177846e3224145828118ce0e1466641118b22044424a847b1a4504462c8804b09b6289c50d839d1a4502be02584d509ae2d745ad84951419012e24784d5032e136c0bb8181015602bc16d804b061a04445ae8b4f13320e7c6914111815e0b6c1868d370222123c5cc828b1666322216dc0af0222123c0cb8177030249d416d83e507f6349c1b78cfa85b7123c0cb817703022e644c680af01560af426a83750cae483c6918c890baa11f42248b5c815f0d4c16d8459091e065c0bb8181015602bc16e82111732136426b84db091a0f3422e8503169e266481884b8891b0d4c16d845906a2123c0cb8177030202ac26b84db091a11045c689bd09730e7c646448d891e2ccc5cc435385b61164088848f032e05dc0c08b9909aa135c5ae8bb708ee0d4c22e8b330361117626c84d7079a469c1ed44598222123c0cb817703022e641f2804b24ea2634647404b82221174025435385b60d44247819702ee06045cc9275131a110216dc2dd09aa135c1a982db093a125c5b381b915550b6e16e8b9909aa116416d8b7103722ada22cc35309220b745cc84d708b206e45cc84d705b62ac222cc2db16d50d4e1a982dd17320b6c5af81b9153d0d4e16e84d506a62d740dc8a9886a70b7426b849316b606e454b411182ee04446378459091e065c0c080ab09aa135c26d830d18ce11dc5db8b8d137a0e7c635430d82ee123c0cb83750301044622c848f032e05dc0c080af05ba084426a84d909ae136c5418eb3079a044462e8c7d0b8e14442818c63035a33b481882ef18ce06bc62a8b5916ba2d6c5a7852909260c341a9908a88b3123c0cb8177030202bc26c84d7091a31bc7598c7d07df11641f7448d96f60f8c1ec83e118fa31cc91b8c6088bb05dc22c83fd07ca0fec6ad86d31a11116663e83e307f231bc3698c6087df0fbc639435989aa136423582c988c62ec20bbcb9902ee0d64372848f05910d6616e8b9902ee084422c845d097a0d64049819d01c211f417a435997320b74108845908ba26a40bb9273091e06741ac935d06fe11f4877809d1a7e10ec687445d88ba13545ae84d508ba2e641688b7f097a2f0c26c84d51762135c5db84eb16f10d661ac8c4288bb11745cc848d07b20f8c86e86571acd12369398b9921ba353c1f786571ab51176939845d091912c61fc8cfa88bb135c26a8497098a) (ReplayFast.packedGroup 6 0x77632c852f23f617ea0b1cb7b0d0606748708533207a3f545fb909b03ba093462d8c2701ba08fc0f380d312b9020e004802d19860bc4041817722d210fc0b19169001200b46278c8f07ba04e45fc817b067a32120bdcbf918520024016819d09b6109c1b5809d191a037c6448c8701aa26b20b1c009005a45a409c816306f232120bbd169192d020e1408009005a330c0bd813d1ace09a426a84d7027205dc18684c9084e020a186c0090cb600b2178c005001200b4661826905e212dc184c00906fa00b2178d08d087e4234005834705bb04e45fc41a798be0b740d38c8322d2325216ecc5f001200b4163c4292421089e6118d09064e347a0eec5330d06067462c8c5f0a9e089c0e4824d001e07720ebc009005a4d1c2ff85d5198d074620d90dc83830cec64241bf8632301a0b6c33f1909058638a87310ced007600e84a10926283a01ac161007e00d45fb416198c200c4601404189b2136c2a6831e801b05b460b832719fd002626c84db00120734865804102c2288c006800b1a1e05bc1a1903a834f0704677827919b505860b08139008206460c88331061906460768c1682ef308c1408bfc82db0cc41918c0282c301040cd8141001205bc005804106560cbc69f40ed866205da020c13f00120734020800b001a0ccc00481cd001a0cac6074041801200ce2a790e6804f2fe41938c848013002409f80330082324402080330012045464383291919002601980410012009c0cd816102da03b4642416d806601040b08c9102c70cf45fc4161808200cc5fc8009004e107c6428097190a2fe4099c09d064e321a076c42b028101060b6800b013a135426c8191008203b419180ad194103b664f84d509b202b60f08aa2808306440b6800b026602b404e813f0082017616e8cf2808305b40058191026602b409f809d008232841938bfa8083009c1eb8009032204cc0568423081205b4005809d027e010429592fd0e261b0407681e100b903b6076832718c61b8c68840ed97ee1b8c609405d8a56009c1eb92fd0e1601040d380ed02c2058c193805d04fe2fda0b1cc6304fe332a0b0c02707ae14ac076804125fa1c4c36c81bf058e46440fc405d8e621b6c178802707ae0c9c0eb8bf7182603ac0b0816308ee0ee402e81d083f32ffc1938cde815b0d44004816d001600cc01383d7091e32ac67f852b25fa010438587130e1e1c5436c8751015a10bc0fc843d004628b40f092290c7603b40df8cbd09520a9c1638ce8815b14ac01383d71506351c6698c7304fe02b2099c00902da002c01384d709b604cc18883091a9e1db4010850106d10c264f58009004e10241848d10862334ac2048d26826706441d6813302da002c09f809d03220c246798c070672343a184c13f03220b7616e8cf9064e303a099c027091e10bc67f8d2b13d634541938132832300240b6800b004e107c1d881911956353c545809d1a2a11dc0f08308861b0cb469f430989b2135c26d8a8f060e2a820c8c16d0016027400483b109aa136426b8aa3061206446888477176a2f1a0c8c19103c2329a0c8c4d509b2135c21d8477032211ac5e44309813a0c24194836d1a450c260f08ca082db0024013831102da107c16a8341065e15cc08a8d0e85ab34fc1a2832b061905b6188852500120b540f28033004e0f5c26c84db06a6102409f816d06b233ec1848c0301d61754199920b19e60a1418b831919ba13fc00d92970bf50d6626c84db064a0cfc6038bfd0632175400d827486a70414292802707ae123c2178007150603b419d81b486231574004802716f6108c2158ceb000e0cfc19d830d85b6305a184cc8502da33220e0c281050e331a041c33d1a1100260e0808300120c1409e8139028d078e0f18ad883830024041848f004e10dc0e0813f05bb0c841968c0283c72b6c2498ae0838300cc0418027091e10d41d681b107ae352c67c8c8d194a14a4056c1e101d9020e0048033004e123c0ce84d509b2135c26d837b06da020c05681af24e210c409f80df038226c46a58c8d051631aa0e0c1b109ae13640d79271088211dc69b828b18cd06c626b84d9035e49c40d88c6e815b009c8488421015a0cb419481338272305a056c02707ae135426c84d71a96323469f8d3b1a4614a42e4843b08ee04cc5e483b70e6211ac3ba85f081070db4013800909b2135c0419091084202b469f8d3b1a4610ec23b8b60815b135c26d83291a5610f45a8408386da009c1bd80090066123c0cb8181010631546468c890d9629d46478329080e3242041c009010602b4611832d1a9502b62948083015a00220bbc329181d02b6013837b033a037c1b683d70336135426b84db0282101c05689b1065a304c23b8c0a815b34ec6078c6b194a03ac0f1920a8107009c1bd80ad091e067426c84d7027e10c4070872f003647ec1ea4009815a00cc0bb809d06f60db468f8c871942342c68780831a2a137c0f0809d1a1e135426b80090516318c8488d1108ee2aaa004cc37007214a426a84d703821b5c35f86b500124244688847716cd002661b802707ae123c26a819709b6318c0c08167154a0022041c529013a009c1bd8c370842101c0f08c631a220a2c0b3808282ef00cc01383d702ee347c6438ca119e614a416e81e101da0a2c09e8c6285bb347c2948cf3004e0f5c97e87130db20104247842d1506)) (q (ReplayFast.packedGroup 6 0x136426d8b53060e2d8a003c00724da008a003c007027a00340188305000e00d4004802d09aa1a045a18419027e009a006c031000e04fc0268041064e0032026c009005a106486e4031800e0144018809d022a002c020804d067e0032026c009005a136426d804c80a3001c004802d09b2136c643809d022a002c5fc833f190a01366c6841909fe0eca018c03118c60a2c68f40418062308c1458bf6801b00c4684828b18c1001e0208009005a066c0a08051084e00340cd8041028200240168051084e0134003800b013a301c19e8cf280a301040118009005a066c4e58140809b01040118009005a015c63989cb182e0024016842719fe013468a833f013a002a026c009005a109c00640418082013409c8c72809b01340208035006204e40d88c7d07ba0164219805080b300241bb802c809b04e40208c730062136c0d88b7b08764a14631404180ae0134020405189b213545d8846b1765013626d9285009a0ca40188d1f05162742026c03100990106020805100af00c46b3828b1921014626a84d9154501366a5828b1919010601881990046067412b861300ca0fda003c33b000d00c60118009005a4254018800b00820134003833b067e305a026c0410046002401686591986425404184250a7618042ea81bd19a501060118009005a4254018800b008200240168007084a47da020c0310016008c004802d212a0bf4675833b05b500c6011800903ba00b2011c051004601040188009005a195402b86bd050a1754026920f084a337202bc009005a0df458e404d8046002c026813f067633a2028c0310082013409f8c910046002c004802d00a210940e04051806201040418c810baa0024906802c80470104004802d0062014435e8655004501460208009005a0144212842909b60134942813f18e6318c1918c6080a30104297804d0062020c8d986bd02723172026c0410062020c004802d009a2ffc5fc8bfd050a17545fb842901ee484c5f99215000901360208031001200b4026805100ae106c2148ce919220a145bd405781060024016805700b200145bd813d19a61bbc6234059850a43746744057806243746484051809a0d1c005404d808200c40418009005a14bc0268c811596008a026c041001200b416381bd00820024016804d083610a4674828518e50136297808303ae46cc1428cd3027a3172020c031001200b40208c9719de0a1463e804d1ace04e4611833d06ee3422026c13d18f90106018804d19060a2c62f8041027a33a2020c04d0062320c1458c5f027201041ee804d00ae00c4641828b18be0024016819d09b22ffc0288cdd084e02741bc8cdf1866339406f843b01aa26ea028c04d00a1015e0418cc70062320c1458c5f01ee002401680051866484c09e8427027233a466e8051867a2ffa026c04100620a1c0268c850512315421f833d05b90136143828918aa00240168379185204e421f800507ba05ea020c031006a323c6ad828719cd00d6004802d075a2f1462781b08063020c004802d00fe00c45e28a8319b500c603f8083001200b401a8cdb19a2331c8f8853d17fa00c4005833f06ee3322018cd1b0106317401880eb05e6428c81e81c919920844007804d008230bc665816500b6017c1158cb2806b01fc68d867d032e014402b82b900b2438429990a3207a072401a8211001e004c02680412502347c63e8d5b18a633146118d0905de016c075816500bf07f4357812280b319f40cb8057057201fc004802d06ee44340058059015e308a02cc5d504e5015e028807f1a36065c04b817f00b2002c0b185d523e2015c5f9805f067e30d202fc009005a109415b40579bb606748f8809701ba06a464a809309b2136c01b81771826302c17980eb01020284357869f00ae017c0df4177992a059411180d3045625220b1c163221a308a0b1d0a3015d0166115903c80a301fc68d8009005a066c6738c5f19de0bcc07585d523e2014490a841b028101460b180971866024c67080811a36317c03f8cef23e22ffc01885d50016376c028805903d606a40ea823d04ea00847ac416380fe33bc2ea867d032e0ae413940978452427203fc163192a0a2403f8237186501fe26b84d91a3605dc9388163192a0a2467380eb0b920bcc005852100a200dc04b8cb5035601fc0d786cd0d5201640d641af801200b42ba837119c1025e0b18c950512025c66e822b219d025e0b18c950512025c0d6d10d17fd025e0b1809682ef020c663828918b9058e29981c9001e010487090a302c60a240fc8cdc82c714cc0e4800f0082438468d90a317ee31841938c628107020c13e827b04f2058c63e8c9702ee42320b1c009005a07440b1819b035a45a48f88140835b058c62a8c9102722fe404e8331190d058e004802d001632545bd8005027a30a464883790381020e134819b0106041414181630d7a33bc8f88141034f00240e8802c82c7020c13f810504d2002401681630016069c0d79095036a0cbc4e8834717f1069e04181630016014414180e9035a1a0c0ce81a723e217748519125220609346628d0909fe314c5ab807f05da00fc4018cb11a3e08fc0f4805f03a9069e0418105001200b40cd81a702c6002c1418c23067e08d46844163a4da058a0d3d0950281058e082826900120bc4016408384d2002401681a701062dec0b182f1835e) (ReplayFast.packedGroup 6 0x38d40dac52d21a106c6110821f02e606c4716836d1c6240e4038832b1c5d06c6110821f064a0cfc71780451af506b632780568213087c109810906f63d440b99111158e0cdc9208339064236f49428f5282e7072c2b7817282b7056c10a82231c1902568db808f0129067e09a800a82e705cc0cf91b906f62b1c0d683371e02085477241ad9df2085476b419f82e606b40cf81af0446385c1a28d76835f3bf41a28da0835b3c041118e1a833f05cc0d68223033e385a0d6c1731dfa067e1a0813f01f105ce0b982110a5a072c8418e690acd05ce0b98213043e46e41bd8ac71eae0cdc7a84173843e088471a8e31043e08841a283411af604fc0b94199871215fa0cbc737136905ce98b866882ab16349994105835e06b2056c1550911026e326803e80c7467488e402787561212004c6bf20a9000600085950add00061bb837b23ea026c8c1813f0a6204540008061033200648db9073250a018c0b9801b00120bd40cf8196801347d404d9183171226d42c885c3027e000405681050a62009c2b691fb0bf6152c004419f9712460c0d789730b22170c0b091fb223a039c2fd819e835f1cec1cd8b00832f065c0d6d343130106ae294803d24d504562a781148337088406b8039230a00e4863417783562682056c13f0136066c8fa9183250a0004031817300c201940cc82fd015a05dc09c837b0cd905de2ae8073035a26cc4e48177134d06b64da816d072e262c12985950e7502b60cd832923ea460c942800100c605cc0328531027239bc89280ad1cc105ce8fa853102e615b4203854b08a9069e538839714ed066e000806500c64a1409c819a833f3c6480082811f11066e0cd90a31cc5066e73891f503c2460c09f817315463aa20ccd0430a92093a0cbc97f12f62604183845f1fbd06461cb8b3882fb0a2c744417b95b60e5c56a4161806209d2089c11307321502089cb5507462d4a004c00100c6018494291f502e610c400484830615043e25783a51371040e316815c81cf4b9c954403781d6059c01b81610d72044a04dc07700030ddc8fa804902fa10540c890e1022a143c39780d107ae0dec1b680e1017a03041b380e701363c6c70b80011cc5026e870819903220ddc0bd91f502fa1054203804921521cbc08a850f06f603841b3810301ce030405e836d0a964a148ce80d107ae043c4d081ab1c32026c790410f85d6026c7948e6705063bca04dc00106523992000c167006e043c35d86b10002026c1088217010246dc76d417d822a0ddc8fa872f0a1e06641bd80e1017a0d7c09f843082f70ddc0c881150a1e066494290e11e2601248fa872f034e0dec8548e1502f604fc0be417b9e1e10542038e611e22059c26f8a1120ca05ea0c8c3770ade164409f804923ea1cbc08a856f033645540cf89a10a9e43b428781a7033243842a580d1250a46742188191017a036c1b381cb03521d141e485950356065c1aa801d15c106ae235846316c5066e287819a833f0ddc0cf41a98d3600fa0cfd1f52152067a0d3c11d07cd067e0cc81150a964a148fa813f027246742188139027e43842b790650b2a067455181b922390676370828b04fe3e420cdc35f014e45c20ccc1150a6215bc28585910bf5065e80a8f211ee239445838f4103c23c820c8c0e106f2029c218802d005505f609c843082f739fc1948e80825f14c418a8049025d05de1838b4d0e320d2a0b9d04f022905b6572839b074a2a42017c02f2435058e6dd934080eb1a3c0d2807512f90536060800a826705f41df8e5c825f3104724412382460e8c1cc896b18822a42091cab312da0e5c6208a92822b14c42b640fd8bce128c0b9406d80da01a400540ed8852484a06ac0d501da3ad41fc8e9481db0f841f18e9a81ab2bf475f40af8c5e0b4c32e40a18b561a6c06080a100ba1712050d11303960276156809118fd01be33f8555039e0c6a002c00500dd025600280948133001436f4097800a2eaa049c005025d020e002901a80ff00147b4405f800a053202ec0052091016e002829e80b300142eb4057800a3e2a02ac005222d0146002901e807f00149024031800a1762016c00501f9009e00290d480470014860400d800a1a12005c005033d002600285d72515001e002806f0635001626d8023000e00240029285001a002c016832118c50026184800700160034011800909b62c749428321186d001e006803f0016008c00384d909ae136c190833524c634540d38d1f07fe4144923871319961b0493892351a21002e013800b1a7d00b609c802280170034191803100160cec006c009005a0ddc006404da4420152025c165044a0262006c023001a04fc67f400d8046001c26c84db24c633cc006846b134100d622f8bb2804f04fc011c023004e00d402c8c84806b008c0138bf9006a04cc005403585fa05b2013c035009a012c09e82fd000e002401684d509b20cfc193847500160f5c20d8405013a089c688802718c5012e02c8cf90096002c04e805c809b013402b830917e6001c02884870e261b641108aa880af00d409e8bf680a3002401683ff07d2308c5e28c1280970d146014035806a012c16a800a809702740c88d14806b00d4025800b0682303a026c0591805012e04e80ed180d010626086b8806b0d1c1988343001600c604e8d0e804f03ac0254023a4da2e62006c00709aa)))) (q (q (q (ReplayFast.packedGroup 6 0x4fc1088007036e0dd41be877b23720dec3bf80070b820284090838d02da097c1298ad7131d0216042906080ab001c2e085c301420184108837b063a439c0a381a90b22010c1588054817b024495040a1800e018410880a10137112c329809a8143028484380a1000e03940228caf0002084429693332562018405e800e81530f1422740a1800e02842b7409b8136112a050c211014246e4003821102e2018417381b721ce0dec18991fb063a06a484c8caf015202ac053859106fa049c16f82b10ef60aac00580db034e04a412981c9165d04a60e38128834f069c12981c9165a04820d3c1a703931bd40e3c13d028d069e0d38120825304a453b409b813642820dbc53320dd0646347868717cd052e29780570bf504a673f81b7064e362a090d2a504264bd202cc05700b210ca07dca430942124c51b40959e120c84788400f838e048419082f4800f0184108800f012a010c00392af00a9029606d8043029602940d74007801e4b540078095008a036c1088007025205c41c991b906f6419c7b680d101f504a61088172821305c42e240fb824609841298191168102560078045000e0844833809501f502f68db809d017a002a07dc0fb038e0cac17a408d8b02042200bc043011a005c094802d08a1071e0e482130442388a0e2c057235106f628a85070b3505ce0b8914c801f08440b8914d001d0016002831e8243073c10982211c410426157820881f7042410982211c51025e1b08736801f003c0038990801f03941bd8237000e003c4c8402580da0762007c00f000e08440ad8b77042614246b58af4801f001c383821323720092003c007008a025c10881c502e2022c125807b0e5e39f4021813f0241001e1088097038e1a5c03091110c9a03ec00785b302e64a8c0038665037905ce1088097038e1a5c030864d01f6003c6e38172838f071c04b911120c201c410881d7219e08dc012821703a1075e04b9061222201c40b9c17306f606f60de8221042e04240e483331b39071e04b821103a907160b8912681f7092c126806903b9003e0e381c509fe03ec00781df049507567348acf2081022e00c808a83a307446bf833f15f103f60028318813307140e3800f013103160299034812f018407e864d0ca608441698c7f003203140b8800d012e093a07ec0fd0b56453207ec21100c2027473484fb01f603f41688c7f0b1203140dcd2cd001503f60f5896703ee084435185e909f614d407d80b300c2027416f8985055e03f40ea81b91e5607a417380511da103f610886a300c20af48c1869d109e003407e84690c0a1f520eac5e900c20af40eb81d5094211ac1e541eb842203042e78245229a084406085cf00c202740058e692599077601181de83af25ac1318ab283ab068c0d0896a83a338dc71f83331af9073e98d8ed68393385410b8ed883830fec06a41bf81aa0ffc7eb41bd9af2084c08492d11aed022e007808a836b122c30782f6833b182457541998dc206741338f24824306640da8221024238dc1978e3e82430cec09041b5836a3c141978f0a836b0cec1918f14836338246ba833f1c0506be093800a8333390c1108f231e120c947884173a22201c438382130049045e2c4824a822b15ec17b41099dca085c70d4031801a0aec018861080c3084489d8060804b36fc08480251b81042619283271b8903e639b8108819325544d589d7040e277a059c53909f5026627f81de812f155c0ef408b80360e2a030c09702e6084404c80f901164a6c059811700c20922045c1150116170c174408b822a14b404c8097011605cc10880c904964d5c15489fa819303e4296919306f613ec0de80c921ee42ec4da92a4822b025c1bd808b02b5026608a8065012e05cc108817123f20264059c043020e02cc1b28198813347e4021838b020e084404c9126822b072c0da811482b74c040ad8da3068a3c2a0adc337067236aa08ac09706f605cc1ba9039021301c485240f9818206f204bc173210e03e404b8223011605cc70b815b1c2604546bb81af065a042470a41af8116025c111817301f2056c70981151aee385c19681c31c29045600081152325056e04580970446385c0ad83391aed056e04580970446385c07c817302de464c94283211c2903e604580970446386c0b98e17066e0cac1a283411c2638546bb80f90a6e0c0c2378204812f022c0d7852d02e6025c8c9815b0af6041c1088efd037e368419c8343065a06c477c80f91df626d42cd83772176153434a800f05f248dc32e41bfa50a000477d83211df106be0458f0102e6025c8c98efd035e0cdc19583411df23bec07c85370606019c2378318812f022c04b81b502de36840d8c08b02e63bf419c832d1df23bec084c36d20723f2a04bc08b1e02022c77e81af066e0cac1a08ef91df603e429b830308de45ea045c1cb02e6084404b80c1037a06d40b9821f021206c4122837b0116041c1088b0d00860e2c04cc127013106c60b99087012d05f60be8fa6812f04242bd821f02e608440d8837b012e464c08b8b0d0a5a166c0b8824f019243dc85d89b51f3e37341938f98822f022c2b491ad029e0df408b81bd82e2093a08bc0430436045c0c14097836a08440d881090ad2022c0b98243043e0dec0838b0d008646b40938096836305cc0d891930442087c7189089136906c6110821f0362) (ReplayFast.packedGroup 6 0xe8c0644103874e040a12bc391233900c64ce89a3129a00c44cb41ff83fe0ea412b425b83ce07846d3416982d205ac702407f8c96193c03f41ff83fe2aec4f78dad1571095e0ff894712de36b44b841a39b5a2bac30489e6821f0a0c142810f0346255c4a3894f12aa111412d895122b2252a087c4e9021e095c4aa410f9f0a128416581f112de44fc087902913a612b44e1425792ae095c4a34285850a2682141c97113c225644ef825705050a164af899f04ae0a12093c12702510a164a68283133903d60c6825f01e9092610d824882fb05f41608a8c849b09345f4425984ca0962141c1a309d1073e0e78a808503392c0698df284b3282c12c89ee830b1a3c30c4095830a42dc04a427fa22201c40c88e6d049105fe0ca817e84bf429c8d442238446097c13f833b068e376213fc25f1f860cf46fa427d9bc20d147ec40699ba607646c38069072909ee1d283a312d909e6261919484eb05dc7ff40cb825e1a2c3488bea818f031c0654267a00e3f1419f8df684c702fc1af40298cea00a2107c20f128d00d601a846908b62f42130c5a10b3e2992011c023050e0a1498f425f86860cd41a08dde841b289c1d3895282cb363c12f820d067e3af40b28e54836305a40b581b084bf37447cd833f1f5504ae8df8aba825304a454c400d82561144339800c84af15840bd400d8cf219fc006420f92e20b144b1417d94820b0c50b4109806a0422011c02302f9040e5098b75058a2d2a011c20f1e3e0a24731401983b6008c31781db03b2009401180190036040a12ad2b71b2a3ee41998fd884a7128c4f640838256020a026c253009a368a129c32106723692127c96b128e25c40188962849b126c5ed42458cb644b211fc563164d08f61bb906a846f029c06e423584c625ba043c5a9000a021c8c042298256413c0ef4227807e0bda111c5a5044637ec19b8ddc84470d1419c8fd08443153c27c421f8d120faa10bd02d089a113c2ab92cc842b0e0c1c642139f1a3adc13f8f2083a314440e8420f850e29fa0bec17d1df904ce15a8132809714a4025420d841a38f40b48e02841b05ac0b28e9884172c841cb8b0281ab001c06a417582ea002a096c4ff1e7d035605a881504b6216202ac05501aa0ff409642099d0a07bc0f48e56840f078479c4205800e37e202bd22500ad032606489de83ff257c53c83a914ed07f60fe8a7912be097452f41fd83fa09641328b3083fb267c12d898883f33e8c72581651d5507de2a891ba83d7444485a86fc83bb0d9c07041d7878e009a01cc08100710746281859a836f06fc0db41cf84ba2982064c95501920b144d541c98392096c13289948393277c12c8b48838f27bc55d8ab300622a1a0e0c9f1156a2af43828a88837f06fc12d8265132506fe5a3825913b906de2f08ab8818301948f780c11e6d03ee26e80fa80970a1402541b58946100a0a2c2c3028902de24b80b680eb0e9403a4191834e0bea097c68d032100060978000816708ac05940af8d2e02ba079c68f01e5033e0da80ce813b08bc04e41b5800a00520d3cda9002905ee34691c882ab0e8c1a6414d8d0e132a0a5c01104a902360468f18825b0f940e08fcc821f37440f98faa82130b245e040ff8256043a07ad065086902a67458eff04fe3de2050d0570331027e34385e90c2d026e53b8ab7059627b204ac091041d01567eb81bf1f92035201ac46508d600d2007c055086d00162ca8004801b06d400640058b22003c0039145000a2972031cad314ad0016003800f0396292452d8a4b088a293416889e30bd21a6c5698a5722aa479423989d902124d1c09e813f14a24a7c002928c80630b14103400f8062003c031854f01ea44d404a4063806240f400790ed006229ec003852d0b82170c07291fb06261404873831d007e072c0509099053a005c0968ae9052500c6007906d0062374c007866e8063003c89d8d90801f16440074017a23a018c33c81b4801f005c09a807900ee077c0ec85092226003c0a64017800e027c2bb80a90a020c4c8fd907321da01dc003813f0272005c85d869b0396052c04d812d0332419413980ff21c6028453481a9006104b656d817b157e26840ff8ad081430aac139409b80f2001c096911d01420d9c04d40178626030c2b88caf22522bcc89e8673002d02a6003809f02aa04fc76980071e8644740d380450151069e003813f1e8644748a285ad15c504b6096846508d22c8a0c9c32b1bd5024e6e78fa9068a3e82002d1550a9a024c002415382a60e02031c45700c501361968f04807300e402641638046076a096cb0f08d62c2a01bc3e5006d04a68e589e8824f127c24e89f28243015c2fc4005a26e41e4002410d82c604840868fb506563f42090cdb506521b3a087c083209e0bda054c60f0ab5028609680a8813704fc5348717005a4b5c1c04095829a43d2049c193062d01860308000811f025419483351e0902369568f0680c3442c097405d88de477a02ac2e50865003e048820d0416054c2d5838a800f084403080070136015402e8007042240f417a85c30b8214b40508061011a47ec18e934d25ce164484c800f1c560ddc1b685e909de0e34087408da1b6418202ec00700c2084404e808d00ba023c7758084811b08440308007011a02162e1803f21cd015600385c300c20154873854b0a9e0214049405580aa)) (q (ReplayFast.packedGroup 6 0x5d408380a4805300a405580088053002489b92ee801300142b780290012010609f802c805301040148107003a4bdc071814100b6098a025c1651491010609b80050ade00242379135008100a60048005004600a408f81190272038c06a8366805300140048023003a012c09f80db048a00a40cf404b80ba44d40258a1501c5012e0048005026e15bc020c057214900b6022810c80574954963823e805300140de8028803b03948868009000a008c015801d01ca00142b7813f0012420c09680e1225229ac086402b85ce007400290872252015200ec0e5027e001406a907d003900a603982de803b039409c8009027e10cc83280050ade01e40ee912900e218d477a811304e9002600480ab001248fc97740098012047c08c813901c60d9c002906d018616dc05a850f017e04f421384ed082a034418d8a690ade033440f882b104e0b3409183b48013002409f91d88013037c1bb8041086201e403b813507ae001406890a300c200b408384ed00ce41940998ef5134200240bb83c506ce0e0438b807d0112024400e804b0052409c01581130136032c4fb404b88d6063a00ecfab1d7a3c9c80c804b1ca90026054801d001100b603090a3008210c403c83d7000a00b431d84bb015e0b648258009031a0f041e287a5014201c40ac836707021c5c044923e8013066477a90171d723c8c7c7814301d200243bc402d80c2428c0208431026a0f5c00284ed20ca00b41e087a5014203f4038806e814301c477a8ebd1e4e3d1c7c990190a5207840884071808a0282037c18f003a11ac7a18a7c805b10c483284ed00f201dc1eb800500de0b7c108802d00e23bd40bb8eb91e463e3c7a181ba805b43142a9802d018101be2768431000a01bc167818d0152066400381e280df02e4033c3c90f160e02020c41f084a10ac033806f00ce0104212842b00ee01e405582e307a5029e8e1810e80e7055c0a94067808214ec2fd8793083e1094209842b167e428c002853b025a159c2fd85d10a321c942f182fd00ce01cc03b8079015a029c0bb8aa301ba1cac075856315bd037607e8bd708c62f4c2f98bc8814f02a407e80a7031e177c2b291c4814f064407d40678a7617ec28c8a1500ce0372020d085008101be0558f5a80cf013c053841c8083019c85180050ade03bc037841f097617dc212841308560f5c0ca80a9030e010439580eb008a29a2075caa30ac6062a020c56f1dea05dc75e900f1e4e3e4c21c80eb008241520c3c0050856109420f90a300ce17dc0ca80a90976477c1668186815315bc1098ef52025019e20f84130856019c2158413083e12ec077806f000a109481385f7032a0634054418b979e118c5f24187883e10ac50a8301031502a685180a90ade3bd45088b671d72059c8e6836f1ca503be21284130c5a40fc0cb848480df107c25d85f7084a104c21583d7000a409c2b790cf01de061c0ca8213031a019e49b8a6923be019c1b6806e830f001477a89a11d7a403c793901301d6415423086b90e6206549048f9281df00141eb842b0826107c2fb856f030e3bd44d0846b204e433c75c900b1e4603ac82a86b90e6206547c780ef06da3fda0c3c42b0826107c2fb9027219e037c09a8077032a02a40c3893714d2183c930907500de065e1b7923e832b111c13940a9a186195c054418788d6061a0c8c3a30abe0d3c30d40df942a037a0c6c0072239037e1bd80de831708dc20e4187977a12542d3417f94ba128452b417da0ee368c0f08db082d3385c727828b1c0905965268a5d1496111452d4127824e094c55b415b9bee034c72741558b2a008a095c6870c7d03d607a8280809b0134952411583660452047c015000a2162046c08f0119043e5928b1b0936280a07ec0fd147e29142498a388207198c991898107422c0207ec24d094212545f1409b813607e207ac0d901ae3612065c0cb0316089410c8e248197385c76e821d1df903261bb8022817701943974069a07201a2058c0c707061cda04dc1690175025e73a8f450ee63cf2011c56f004501c60cc82091545008e0118071027e0432016c1d9048600b41b9409584060922015c02b018e025a038c0450045015e83a80fc804709c4011405580ae4262011c56f004608bc8528055044608e40db82d905ce02540fe85e900e2426484a81c500ae0e1c1bf4095839229bc55d825d12e1008e2b79089004501c6133827d066e0ce46ff4055a22201c2018c19104de0922011c031016200c48eb8675210a01541118b0d004608ec0fe907b02fe061c8498371032e04aa011c031210a01541118b0d045615ec04a815b212607f409e802280ab088c8528031021e08c48eb8675027a05fc3204031961a032c08785990446115c174813d0ce219d404d89b50062097c0c682b920ca065439b837106ea03d402a820d0362059204dc1fd036e2c3404d825f025500c60648103006104be0698d928257099c143828902b641ec7498ead067e364a04dc1fd0136072416182cb04b22542087d111214a01c613f807109fe4b62065c1550b3208ac85282231ba6115c6c8865103fe06dc23581fd0196043c0e781a50c12068c0958a32813704bc04d820f08d605f20aac2010b3208c411581f50446115c58690a5060a40b40fb8d91136a083c0e3809b038238e40d280d302a905f68ea81c70abe05ea064c17d074a) (ReplayFast.packedGroup 6 0xfe404487130e1e18f436c875102f2129c0b3806b24d226dc13b40018af2133c266808d07ea0dc4000829b010a001c15983f90e161c3c398875118f6129c1238167090201ac2058b08811b18ec044808b86e20a6a044c4cf099a0acc1fc8dae80ff01ec1208155042209ac1b6825100fe021e151802f8102147c822802e80ff14dc26784cd06060ddc1eb851f05361c8c353875118f6129c1238167082a01aa03ec51f0e3e26ba03dc24100f6133c266837506fa0dec1468251054a0a6c1ad83f90e461c543a8870b094a41440e9863d00d609dc934817880f7001c8dc823109a6133c1ba903915fe15a41be912e80f3002400a821b040606ba03bc657020e003a039c699095613ba032c41f22a5008613d896b074e2aca008c01100420252023c04900390116005807700ca0114039807d1fb216c483380470012409c03c801300b2092433a85dd05d101e60fe81bf0bd20722022c06500e6428c376804500f601e203bc06500e6011403b86ed064601e203ec06523e2011403980790dda01ee194913880f3081c78a407383d207bc032804500e601de886806480e73b2419786ec80cb01946c8913b05fa0552032cd9100ca07cc0f390a31e6901966c8806503d2428c6d840659b22428c6ef406181ee03b2018c2010061016e2f686090309015e063838e80ab01a44da404b8a16012a026c58f00a9012e28181d6808300244ad400b801616442ca800700ae012a005c5910b2a002a016c041005900fe38d820a806b0dec0114033a146008a002ceaf000a018474d40059d5e00cc01f8d990a6200142b3854d065a3a82019c05b001200cc6cc8eaf06da3a94760804d1cd614940cd80331b3201347358ec103ca02ec73b403380ca3b02002c005006a36640f381f31cee00cc7604005806a366400280070b2a256c06c8eae80cb0d14757403580ca01cc01a8e0b1d3600fc760804d1cd61494757819b06da3a92039c03506f63a6a032c03f1d8201340f78e6a80c30ce419b8d99007e3b0202dc37b1c15013601f8ec1008a3a84192804d1d350166045805a809b14fc892403f80c23a6c01aceaf008a0c8475040299b0200a4726401b839e2582007c53500e601fa000c595006a04e400d8005006a004c2c380850b2200042e185c10a5a005402c80cf0a9a03fc0e2800e8037001401a8013207a161c2c880010b861704296801521b647ec18e812101fe42f400d808d000e04e40a48747012d00d6000877f028d006e8f2801a800300d411e8000806b16548674001800a00043bf837b007e43a417e852d0aba013486d829306da25a44b5896f138e05b4347803512c90136002877f0a5a00542808256807f001429680150b0e1dfc12b8595031900760048df0802f0194021805a80030eec000400b801600140b8869b003a005c0098160802f002c34d8171003a07148a681cb027e04e4022869b2276001c2dc808f000a05c4296816f23ca052c2b68501002e06a40cc8eeb0496039a00ec077001644ec34d8171007e088400e8171063a013200ec00b00ee44ec0b8803f0442007429680070b72023c002910b23f60ddc1b6877b042a041201fc00b039614b434d8171013a01e42c482af007e15b203cc06d1f5d01de0b9800b801225cc00581d480c7069498c400b801225cc7348171000e15ec05983f50016011404591bb00c6015c0ef86ed2272115c83e810280c705c48628116801715ec1fa80b3001225cc0b8800b022e364402b400b83a239a408a85370af60fd4059800912e605c4121800b00ae42d407c400b92e6090c51892cd00c6422404e800a80c725cc00381f70205015e0b880570d3607140038a5b00c6001c02b869b2056292403b807908ae41f203cc00700ae1a6c8158063149201dc03d807920f901ee247877a80f3001c52e8a490bd21a1c02b869b205601bc0a687950f0204042388a5280ef001c0378a5d059617a4002895b0342295c0bf81f1073e0f2c06c80d7149e115c2308d89010e477c5294063800e015c34d902b00de29745248a5b25aa018a02bc057001207544b94057801239a40038a5912b625cc02b9193149e167c03b908914ae069498c8a5a80ef001c4b98a5d1cd202cc2bd83f503a2045429b853500ae464c2e782a7040a001c5358291027209542f48a5a80af25cc1218057055a06e202bc00714b2256c8448a570752069452d802b00ae4c62039c6930a5e192c2c285c1035a089a038c009008e37c2026c17d003a0ce41908545009901be503807313fa01c4501806f140a1a6423490f723ca13bc5048471091e12ac2f389ff1402181c31180b7025501ce0389183140501c64fc89e30012252415f8a0680df0024943406780ce1a44777406795661a3455a405d824e04a202dc00900f500d62318607060e0d2200dc0350211004e009801b00f5015e33592d280ab14dc011404180820d140c940419fe60cb46ff402d9bee401c1998fe480530ccc7204009800a15bc0148009026a01540048029027248fc0c08377008200a69a28009801200142b7401d84b60a3a004c02900f2007400486ab005900a6072837b0446007609f8271027e039484e80050ade44d48368025000e04dc0728457001200146c88a5b14a2278c52c8a4914961a342f686090c321e1c3af80f314ae11c43bd805706f24292004c029026a002400e805581b6))) (q (q (ReplayFast.packedGroup 6 0x2abc10f800e804b409c55e801f156a00246fe800b12de27c455c81a10d1226840128a9d028a11b45444025803e460c55a401f804a007c0158abd13e200bc54485951572003c32289a0805f4564536800912de09740058ab88057409c012ca5b00162ae40048234803f00040058009036e268416b800b1572421455e915915121894161800912de09e455e8a9d1e2e42b200ed183153a27c403990f723ca2abc55e845708e22a9c88a83af0e921ce40da89a0801f00244b7400d80d20112002c00b0012005409e84ed0272003c011804d0dca0dec8b98bf106da04742c5856f001a1e7400c8aa3000a43a4167824e8033011402a8a30800b00845518005012640041438f18801f39a48509267027a04e473481d10012005427682230dca0dec29b8bf106da014c08e81190b3613ec058800f000e00fc0538a3101ea3dac78d8e4b15f6400a008c001002200240d38013009a00642d5835d004601241b683770d5609240188079009608bc13c815c8033000402c804902a9001677a856f1ffd000e18a838c800300942dc8007000a0024351800314ae11ac00180070002293400c8003000e00244ad800514ae069401285b90d4608141d4819d149500662238a5c8003009400480070006256c0028a570b721a8c000866700c5000600c82e1004a0024003800312b6001452b8e0f0eae16e41d486a30d1a00042dd817a8033000c00380250b72002435186091495000e0048005000e009413289810b721a8c2b0897301aa25d400c89870bd20074037802b0c361e1c3be875f0de625dc0038609088a25e481582d108a6053c1349021052a000c0c48183091e007a015c007004a09940048005130216e423586a2803b001c0128265001200644c389750b721a8c0028ad313010066003802504ca00244ba85b90d4600144c0844712f211e44bb4005804a001413290890d3a16e40b880070ade00ac02280090d4625dc04c902d003225ec1cc801d12fe11c410b82290106479c3d2841108fe01b200ec60908c6049439e8307003900168c1800721ee297452d8a490bd237f40378041034229442fe810b000a2a5452a8f54804b001c012800b14b100960178007004a002c5938add05a62ca45768609001200f4992856f0056011404f81cd205a1df437991d3162e11c43d28229230600ea01ec007004a002c0178b2715ba0b4403782d315a62ca2017c007001642245908b2715da0afc0048982804b002c003802500de42145938af716522b742228aec804b002c004800712e61a8c57b8983004a2c8401e846b005d00f60f5830500e900960af8024805f001c4c181a10d462c84081868f09d21d6c37b87810d46001c1028aed014607a48f44025a11243dc16f4019803240b401781ea803300948428018805f01a4169802f222200960ed80250562058a017c583017a0abc028402781921dea00ec1ed03e63c5200bc03d03561b5c35f86d10e620a2c22183c309364132007c363004d000e098805e80031d9c00780010005003e00b800f045a0a8400e833f05490076027802e802f0074151400f8006003c00e8017183a00062a691230001003e19d800e803b00bc021801d0007000c1194017867a003e03d82a48007000c00b82a5064608b2001c01700020a94001852f064a0a82001c0090002000c1238409002e0a9400a83250542003c91140178006000429d802f1ab2104c1234003802e08b40178003009f013c03280008007000c1524017802e0f641ef806b00ee01f40304017800601c439986a5002d01ee1bd802e80ef1ccc3528003002f00bc1bd807b193a00bc1988017180101c6001800120e201ac8b982a480070c8c116800307d20c9c0384061805e000414b8061053501c6151813b00d5000e001870b0d421cc4193807b20e201c2001c4cf09a201dc1dc83b7000613dc17f407180e20c9403d800100fe341c90c813b18ad01fe19382a280ef0c9439986a500f6000414c9219054101c60178c15002e32a201dcdfd202100be000807100d60b1c038806b005e000426784d100ee00ec0bc926900fe09dc12381d30e161cc41db85c7213100ee03b829b005e01c4035826b0076000426784cd02d6129c3a987510d6e1c3c5f681d3051a07ec13b407f882e174c2004077853600bc1f0824707da08b4038806b0002174c1e88233064e01fa038c0010102091c2e98071081e4832038c0850542000429a8081048e09ac01784cf099a0a6c1fd8167094e1d4438781d304ee01dc0389223081208b2042c081048e00bc13584cf099a148c042829b07f6059c1ab89ae810b2e14000408184d600bc1f490710e6a1c843a784cf099a147c1288371217e0a6a017c2a506da0a941358251000245cc0358001000e00bc8fb8086805f00041eb8425005e0a6a03ec5cd01e209b2038c33d06460a8c038823280f7134c268830e805f020426984cf0e9a0222000c08500d6000403d807d000e00bc03fc13b054501ee03d826a80fb000403f807b048209ac152822d0a4e0fcc03e400180020942042c07f000201ec04282408113133c26690be810b09ac12882a50a4e0ffc03e407f800201ec120853704d6094403f8377053501fe26784cd0a3e1c8c353875100fe01ac1fe90be80ff47f420a83d718f6091a000c07f00f60904135800106da0a92000c0010542022c26784cd0566) (ReplayFast.packedGroup 4 0x3c0068b1900120014000804d006a008c2cc80c906da031479d8011000e0174203801302b64b0c00a80191c0a005c723401981a637b46f780371b2500569618169051604ba009c94712d612844b84007800e03d478d90031fea392c80280388023107c2fe400f806644ea006c00b0add000e000804d001205542ca836d136a008403480450386000a002c00b003a41f4004800102aa0db41bb856f000a428c00680150032012402380130176015c0228011001e007c378801b04c21d7200cd1df00322a8c0078b05003d00364da800d0041007e0128a9b005627bc6fe8ab3003e2ab4248800912da0694007878d08ce1d6c3c08a7900b62a0200fc02b13de054401784b5003d00be01589ef210a2aec15e8025153600ac4f78dfd15661274004896d034a0b445438a790c4a17bc2329198805700ac004896d0342009454d8ab3093e29e4017800f00ce1e342f6875b0f024a54540402f956600942328a9a804b460c559800f08d6460c559801d157600940078dad14f10096000802513dd00ae000908905b20b3c306401f803e060a012c01f05ae072c06482d71bd1007e08d811d00020b5c0e586ab0045005e1f18016803b1664000400f803e2ad40078dfd13e1003e00f8ab502be003c00e8ab8801f007c55a90f7157a009452d877b0956)) (q (ReplayFast.packedGroup 1 0x2c00080230006003400780350176001402680c501920db41de85991462001c79d801300ba00a40168015080e006200bc017027e001200bc0030016) (ReplayFast.packedGroup 0 0x800b004e002c0008023000a166400880170012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27621 : (runProg 6 (evenMask 217) (s27621,get4 s27621 0) p27621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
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
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h96 h100 h102 h104 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4168,(R Z7826 u104 104),(R u1 Z4 1)⟩,⟨Z1051,Z5083,Z1051,Z1051⟩,⟨Z2158,Z5991,Z2158,Z2158⟩,⟨(R Z3016 u90 90),Z6884,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z201 1),Z4360,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1297,(R (R Z5244 u84 84) u91 91),Z1297,Z1297⟩,⟨Z2338,Z6184,Z2338,Z2338⟩,⟨(R u127 Z3258 127),(R Z7100 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4660,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 Z1756 102),Z5393,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2526 113),Z6556,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3593,Z7245,Z3593,Z3593⟩⟩,⟨⟨(R Z719 u80 80),Z4795,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1978,Z5694,Z1978,Z1978⟩,⟨(R u113 Z2744 113),(R Z6724 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3860,Z7596,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4204 u84 84) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1088 24),Z5169,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2177,Z6027,Z2177,Z2177⟩,⟨Z3124,Z6936,Z3124,Z3124⟩⟩,⟨⟨(R Z272 u38 38),(R Z4410 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1469,(R Z5298 u84 84),Z1469,Z1469⟩,⟨Z2364,Z6260,Z2364,Z2364⟩,⟨Z3318,Z7144,Z3318,Z3318⟩⟩,⟨⟨(R Z510 u90 90),Z4694,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u36 Z1819 36),Z5412,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2543 49),(R Z6603 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3665,Z7283,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4824 u90 90) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2040,(R Z5830 u124 124),Z2040,Z2040⟩,⟨(R u63 Z2815 63),Z6753,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3883,(R Z7713 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,Z5189,Z1155,Z1155⟩,⟨Z2214,Z6079,Z2214,Z2214⟩,⟨(R Z3199 u54 54),(R Z7002 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4468 u91 91),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1506,(R Z5314 u91 91),Z1506,Z1506⟩,⟨(R u102 Z2391 102),Z6339,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3420,Z7171,Z3420,Z3420⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4728,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u36 Z1835 36),Z5503,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2594,(R Z6639 u104 104),Z2594,Z2594⟩,⟨Z3719,Z7388,Z3719,Z3719⟩⟩,⟨⟨Z888,Z4886,Z888,Z888⟩,⟨Z2110,(R Z5848 u124 124),Z2110,Z2110⟩,⟨(R u118 Z2886 118),Z6784,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z4004,(R Z7750 u104 104),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4310,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1195 24),(R (R Z5209 u84 84) u91 91),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2248,Z6132,Z2248,Z2248⟩,⟨(R u63 Z3233 63),Z7044,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4624,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5339 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2475,Z6504,Z2475,Z2475⟩,⟨Z3519,Z7197,Z3519,Z3519⟩⟩,⟨⟨Z678,(R (R Z4771 u84 84) u91 91),Z678,Z678⟩,⟨(R u102 Z1901 102),(R Z5572 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2665,Z6679,Z2665,Z2665⟩,⟨Z3763,(R Z7454 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u24 Z971 24),(R Z4903 u124 124),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2141,Z5867,Z2141,Z2141⟩,⟨Z2961,Z6847,Z2961,Z2961⟩,⟨Z4048,(R Z7778 u104 104),Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4176,Z7833,(R u1 Z12 1)⟩,⟨Z1071,Z5087,Z1071,Z1071⟩,⟨Z2165,Z5999,Z2165,Z2165⟩,⟨(R u63 Z3025 63),Z6898,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4368,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,(R (R Z5256 u84 84) u124 124),Z1307,Z1307⟩,⟨Z2344,Z6204,Z2344,Z2344⟩,⟨(R u63 Z3266 63),(R Z7121 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z476,Z4670,Z476,Z476⟩,⟨(R u36 Z1773 36),Z5398,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2530 113),Z6568,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3620,Z7252,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z727 15),(R Z4799 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2016,Z5704,Z2016,Z2016⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6730,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3864,(R Z7613 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4228 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5176 u124 124),Z1108,Z1108⟩,⟨Z2181,Z6036,Z2181,Z2181⟩,⟨(R u127 Z3151 127),Z6943,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4422 u91 91),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1479,(R Z5302 u84 84),Z1479,Z1479⟩,⟨(R Z2373 u38 38),Z6275,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3325,(R Z7153 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4704 u124 124),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u36 Z1823 36),Z5416,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2550 49),Z6611,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3683,Z7289,Z3683,Z3683⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4843,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2050,Z5834,Z2050,Z2050⟩,⟨(R u127 Z2840 127),Z6759,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3978,Z7724,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4264 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5194 u84 84) u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2229,Z6087,Z2229,Z2229⟩,⟨(R Z3203 u54 54),(R Z7017 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z343 79),Z4488,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1518,Z5323,Z1518,Z1518⟩,⟨Z2397,Z6412,Z2397,Z2397⟩,⟨Z3460,Z7179,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z634 15),Z4752,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1839 36),Z5507,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2621 113),(R Z6651 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3737,Z7394,Z3737,Z3737⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4890,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2116,Z5853,Z2116,Z2116⟩,⟨(R u49 Z2920 49),Z6817,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z4024,Z7755,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4320 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z5218 u84 84),Z1235,Z1235⟩,⟨(R u36 Z2256 36),(R Z6143 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3239 63),Z7050,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4632,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z5346 u91 91),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨Z2479,Z6516,Z2479,Z2479⟩,⟨Z3545,Z7216,Z3545,Z3545⟩⟩,⟨⟨Z690,(R Z4778 u84 84),Z690,Z690⟩,⟨Z1923,(R Z5578 u90 90),Z1923,Z1923⟩,⟨(R (R Z2695 u84 84) u124 124),Z6691,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3773,(R Z7469 u104 104),Z3773,Z3773⟩⟩,⟨⟨(R u24 Z977 24),(R Z5066 u84 84),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2145,(R Z5871 u124 124),Z2145,Z2145⟩,⟨Z2978,Z6853,Z2978,Z2978⟩,⟨Z4130,Z7786,Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4186,Z7839,(R u65 Z20 65)⟩,⟨Z1076,(R Z5111 u90 90),Z1076,Z1076⟩,⟨Z2169,Z6007,Z2169,Z2169⟩,⟨(R (R Z3068 u91 91) u124 124),Z6906,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4392 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1362 u28 28),(R Z5288 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2349,Z6216,Z2349,Z2349⟩,⟨(R u63 Z3272 63),Z7129,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4678,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1808,Z5402,Z1808,Z1808⟩,⟨(R u113 Z2534 113),Z6580,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3639,Z7260,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z741 15),Z4810,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2027 u104 104),(R Z5821 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6738,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3874,Z7626,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4238 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 Z1112 118),Z5180,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2185,Z6059,Z2185,Z2185⟩,⟨(R u127 Z3162 127),(R Z6985 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4444 u91 91),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1483,(R Z5306 u84 84),Z1483,Z1483⟩,⟨Z2381,Z6292,Z2381,Z2381⟩,⟨Z3375,Z7158,Z3375,Z3375⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4712,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u36 Z1827 36),(R Z5428 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2570 113),Z6619,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3697,Z7352,Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4878,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2087,Z5839,Z2087,Z2087⟩,⟨(R u127 Z2849 127),Z6769,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3986,(R Z7734 u104 104),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4288,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1181 u95 95),(R Z5201 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2238,Z6099,Z2238,Z2238⟩,⟨Z3215,Z7027,Z3215,Z3215⟩⟩,⟨⟨Z353,Z4496,Z353,Z353⟩,⟨(R u96 Z1529 96),(R (R Z5327 u90 90) u91 91),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6428,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,Z7187,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z648 79),Z4756,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R Z5561 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2632 113),Z6659,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3746,Z7434,Z3746,Z3746⟩⟩,⟨⟨Z925,Z4895,Z925,Z925⟩,⟨Z2133,(R Z5858 u124 124),Z2133,Z2133⟩,⟨(R u113 Z2943 113),Z6835,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4032,Z7760,Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4342,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5227 u84 84) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u76 Z2275 76),Z6151,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3248 127),(R Z7061 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4640,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5351 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2505 u80 80) u104 104),Z6535,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3566,Z7222,Z3566,Z3566⟩⟩,⟨⟨Z703,(R Z4783 u84 84),Z703,Z703⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5583 u90 90),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6707,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3829,Z7479,Z3829,Z3829⟩⟩,⟨⟨Z986,(R (R Z5071 u84 84) u124 124),Z986,Z986⟩,⟨Z2149,Z5955,Z2149,Z2149⟩,⟨Z2986,(R Z6864 u104 104),Z2986,Z2986⟩,⟨(R Z4138 u91 91),Z7791,(R Z4138 u91 91),(R Z4138 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4194 u84 84),Z7850,(R u65 Z24 65)⟩,⟨Z1081,Z5137,Z1081,Z1081⟩,⟨Z2173,Z6015,Z2173,Z2173⟩,⟨(R Z3094 u28 28),Z6912,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z268,(R Z4402 u90 90),Z268,Z268⟩,⟨Z1447,(R Z5294 u84 84),Z1447,Z1447⟩,⟨Z2355,Z6244,Z2355,Z2355⟩,⟨(R u127 Z3298 127),Z7133,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4686 u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1813 u100 100),(R Z5406 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2538 113),Z6591,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3652,(R Z7273 u104 104),Z3652,Z3652⟩⟩,⟨⟨(R u79 Z751 79),(R Z4819 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z2036 36),Z5825,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6747,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3879,(R Z7690 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4246 u84 84) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 Z1122 118),(R Z5185 u124 124),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2189,Z6071,Z2189,Z2189⟩,⟨Z3175,(R Z6994 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z309 15),(R Z4458 u91 91),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1497 u95 95),(R (R Z5310 u84 84) u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u102 Z2385 102),Z6316,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3412,Z7164,Z3412,Z3412⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4720,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u36 Z1831 36),Z5485,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6631 u104 104),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3710,Z7367,Z3710,Z3710⟩⟩,⟨⟨Z875,Z4882,Z875,Z875⟩,⟨Z2105,Z5844,Z2105,Z2105⟩,⟨Z2859,Z6776,Z2859,Z2859⟩,⟨(R Z3996 u90 90),Z7740,(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4302,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1188 24),(R Z5205 u84 84),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2243,Z6108,Z2243,Z2243⟩,⟨Z3222,Z7038,Z3222,Z3222⟩⟩,⟨⟨(R u24 Z372 24),(R Z4508 u124 124),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u96 Z1541 96),(R Z5335 u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6440,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3496,Z7193,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z659 79),Z4767,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1896 u38 38),(R Z5566 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2636 113),Z6671,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3759,Z7444,Z3759,Z3759⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z4899 u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2137,Z5863,Z2137,Z2137⟩,⟨(R u113 Z2953 113),(R Z6841 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4040,Z7767,Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4352,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1293,(R (R Z5232 u84 84) u90 90),Z1293,Z1293⟩,⟨Z2318,Z6160,Z2318,Z2318⟩,⟨(R u127 Z3253 127),Z7081,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4650,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5361 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6544 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3578,Z7238,Z3578,Z3578⟩⟩,⟨⟨Z715,Z4787,Z715,Z715⟩,⟨(R u102 Z1968 102),(R Z5634 u91 91),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6716,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3848,Z7583,Z3848,Z3848⟩⟩,⟨⟨Z1031,(R Z5075 u91 91),Z1031,Z1031⟩,⟨Z2153,Z5964,Z2153,Z2153⟩,⟨(R Z3012 u124 124),Z6873,(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨Z4160,(R Z7820 u104 104),Z4160,Z4160⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4169,(R Z7827 u104 104),(R u1 Z5 1)⟩,⟨Z1052,Z5084,Z1052,Z1052⟩,⟨Z2159,Z5992,Z2159,Z2159⟩,⟨(R (R Z3017 u90 90) u124 124),Z6891,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4362 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1298,(R Z5252 u84 84),Z1298,Z1298⟩,⟨Z2340,Z6192,Z2340,Z2340⟩,⟨(R u127 Z3260 127),Z7102,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4662,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1762 u100 100),Z5394,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2527 113),Z6559,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3595,Z7247,Z3595,Z3595⟩⟩,⟨⟨(R Z720 u80 80),Z4796,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1989,(R Z5700 u124 124),Z1989,Z1989⟩,⟨(R u113 Z2745 113),Z6726,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3861,Z7601,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4206 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1090 24),Z5173,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2178,Z6028,Z2178,Z2178⟩,⟨(R u63 Z3127 63),Z6937,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4412 u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1470,(R Z5299 u84 84),Z1470,Z1470⟩,⟨Z2367,(R Z6267 u104 104),Z2367,Z2367⟩,⟨Z3319,Z7146,Z3319,Z3319⟩⟩,⟨⟨Z512,Z4696,Z512,Z512⟩,⟨(R u36 Z1820 36),(R Z5413 u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2544 49),(R Z6604 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3666,Z7284,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z762 15),(R Z4825 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z2047 36),Z5831,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2826 63),Z6754,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3885,(R Z7714 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4256,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,Z5191,Z1167,Z1167⟩,⟨Z2217,Z6080,Z2217,Z2217⟩,⟨Z3200,Z7004,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z335 79),Z4482,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1507,Z5315,Z1507,Z1507⟩,⟨(R u102 Z2392 102),Z6340,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3451,Z7175,Z3451,Z3451⟩⟩,⟨⟨Z618,(R Z4730 u124 124),Z618,Z618⟩,⟨(R u36 Z1836 36),(R Z5504 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2597 49),(R Z6640 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3722,Z7389,Z3722,Z3722⟩⟩,⟨⟨Z889,(R Z4887 u124 124),Z889,Z889⟩,⟨Z2112,Z5849,Z2112,Z2112⟩,⟨(R u118 Z2896 118),(R Z6786 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z4018,(R Z7751 u104 104),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4314 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1198 24),(R Z5210 u84 84),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u36 Z2250 36),Z6136,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3235 63),(R Z7046 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4626,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5340 u91 91),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2476,(R Z6507 u104 104),Z2476,Z2476⟩,⟨Z3521,Z7198,Z3521,Z3521⟩⟩,⟨⟨Z684,(R Z4772 u84 84),Z684,Z684⟩,⟨(R u102 Z1905 102),(R Z5573 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u36 Z2666 36),Z6680,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3764,Z7456,Z3764,Z3764⟩⟩,⟨⟨Z973,(R Z5057 u84 84),Z973,Z973⟩,⟨Z2142,(R Z5868 u124 124),Z2142,Z2142⟩,⟨Z2965,(R Z6849 u104 104),Z2965,Z2965⟩,⟨(R Z4122 u84 84),(R Z7779 u104 104),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4178,Z7834,(R u1 Z15 1)⟩,⟨Z1072,Z5099,Z1072,Z1072⟩,⟨Z2166,Z6000,Z2166,Z2166⟩,⟨(R u63 Z3037 63),Z6900,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4372 u90 90) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1308,(R Z5285 u84 84),Z1308,Z1308⟩,⟨Z2345,(R Z6207 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3267 63),Z7123,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z478,Z4672,Z478,Z478⟩,⟨(R u36 Z1774 36),Z5399,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2531 113),Z6572,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3632,Z7254,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z728 15),Z4805,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2022,Z5817,Z2022,Z2022⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6731,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3866,(R Z7617 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4230 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u118 Z1109 118),Z5177,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2182,Z6040,Z2182,Z2182⟩,⟨(R u127 Z3152 127),Z6945,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4424 u91 91),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1480,(R Z5303 u84 84),Z1480,Z1480⟩,⟨(R u102 Z2376 102),Z6276,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3326,(R Z7154 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4706,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u36 Z1824 36),(R Z5417 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2551 49),Z6612,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3684,Z7291,Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4846,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2054 u38 38),(R Z5835 u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2841 127),Z6761,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3980,Z7727,Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4266,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5195 u84 84) u91 91),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2230,Z6088,Z2230,Z2230⟩,⟨(R u118 Z3208 118),(R Z7018 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4490,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1519,Z5324,Z1519,Z1519⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3462,(R Z7181 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z645 79),Z4753,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1842 36),(R Z5529 u90 90),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u113 Z2622 113),(R Z6652 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3739,Z7415,Z3739,Z3739⟩⟩,⟨⟨(R Z915 u90 90),Z4891,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2121,(R Z5855 u124 124),Z2121,Z2121⟩,⟨(R u49 Z2921 49),Z6829,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z4026,Z7756,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,(R Z5219 u84 84),Z1236,Z1236⟩,⟨(R u36 Z2259 36),(R Z6144 u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3241 63),Z7052,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4634,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1659,(R Z5348 u91 91),Z1659,Z1659⟩,⟨(R Z2501 u104 104),Z6520,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3553,Z7217,Z3553,Z3553⟩⟩,⟨⟨Z691,(R Z4780 u84 84),Z691,Z691⟩,⟨(R u102 Z1955 102),(R Z5580 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6692,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3774,(R Z7470 u104 104),Z3774,Z3774⟩⟩,⟨⟨Z980,(R Z5067 u84 84),Z980,Z980⟩,⟨Z2146,(R Z5872 u124 124),Z2146,Z2146⟩,⟨Z2980,Z6855,Z2980,Z2980⟩,⟨Z4132,Z7787,Z4132,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,Z7843,(R u65 Z21 65)⟩,⟨(R u24 Z1077 24),(R Z5112 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2170,Z6008,Z2170,Z2170⟩,⟨Z3085,Z6907,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z239 65),(R Z4396 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1363 u28 28),(R Z5289 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2351,Z6220,Z2351,Z2351⟩,⟨(R u127 Z3292 127),(R Z7130 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z484,Z4680,Z484,Z484⟩,⟨Z1809,Z5403,Z1809,Z1809⟩,⟨(R u113 Z2535 113),Z6583,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3641,Z7261,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z747 79),(R Z4811 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2028 u104 104),Z5822,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 Z2794 118),(R Z6741 u104 104),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3875,Z7627,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R Z5181 u124 124),Z1119,Z1119⟩,⟨Z2186,Z6060,Z2186,Z2186⟩,⟨(R u127 Z3163 127),Z6987,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z294,(R Z4448 u91 91),Z294,Z294⟩,⟨(R Z1494 u95 95),(R Z5307 u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u102 Z2382 102),Z6300,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3376,Z7159,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z595 76),(R Z4714 u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u36 Z1828 36),(R (R Z5429 u90 90) u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2571 113),Z6620,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3699,Z7356,Z3699,Z3699⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4879,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2095,(R Z5841 u124 124),Z2095,Z2095⟩,⟨(R u127 Z2850 127),Z6770,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3988,Z7735,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4294,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1183 24),(R Z5202 u84 84),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2240,Z6100,Z2240,Z2240⟩,⟨(R u118 Z3218 118),Z7028,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u24 Z365 24),Z4500,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u96 Z1530 96),(R Z5328 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6432,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3491,Z7189,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z656 79),Z4761,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,(R Z5562 u90 90),Z1885,Z1885⟩,⟨(R u113 Z2633 113),Z6660,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3749,Z7435,Z3749,Z3749⟩⟩,⟨⟨Z926,(R Z4896 u124 124),Z926,Z926⟩,⟨Z2134,Z5859,Z2134,Z2134⟩,⟨(R u113 Z2946 113),Z6836,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4034,Z7762,Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z141,Z4344,Z141,Z141⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R Z5228 u84 84) u90 90),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R u76 Z2281 76),Z6152,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 Z3249 127),Z7062,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4644 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5356,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),Z6536,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3572,Z7223,Z3572,Z3572⟩⟩,⟨⟨Z704,Z4784,Z704,Z704⟩,⟨(R u102 Z1959 102),(R (R Z5584 u90 90) u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2700,Z6708,Z2700,Z2700⟩,⟨Z3830,Z7480,Z3830,Z3830⟩⟩,⟨⟨(R u24 Z989 24),(R Z5072 u84 84),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2150,Z5956,Z2150,Z2150⟩,⟨Z2989,(R Z6865 u104 104),Z2989,Z2989⟩,⟨(R Z4140 u91 91),Z7795,(R Z4140 u91 91),(R Z4140 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4198 u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z5165,Z1082,Z1082⟩,⟨Z2174,Z6016,Z2174,Z2174⟩,⟨(R Z3095 u28 28),Z6914,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4404 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1452,(R Z5295 u84 84),Z1452,Z1452⟩,⟨Z2358,Z6252,Z2358,Z2358⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7136,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4688 u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1814 u100 100),Z5408,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2539 113),Z6592,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3656,(R Z7274 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z753 79),(R Z4820 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z2037 36),(R Z5826 u124 124),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u118 Z2801 118),Z6748,(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3880,Z7693,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4248 u84 84) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1123 u88 88),Z5186,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2191,Z6072,Z2191,Z2191⟩,⟨Z3177,Z6996,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z320 15),(R Z4460 u91 91),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1499 u95 95),(R Z5311 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2386,(R Z6323 u104 104),Z2386,Z2386⟩,⟨Z3415,Z7166,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z606 76),(R Z4722 u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u36 Z1832 36),(R Z5486 u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2575 113),(R Z6632 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3713,(R Z7380 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z885,Z4883,Z885,Z885⟩,⟨Z2107,(R Z5845 u124 124),Z2107,Z2107⟩,⟨(R u24 Z2866 24),Z6778,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨(R Z3998 u91 91),Z7743,(R Z3998 u91 91),(R Z3998 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4304,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1189 24),(R (R Z5206 u84 84) u124 124),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u36 Z2244 36),Z6112,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u118 Z3223 118),Z7040,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z380,Z4510,Z380,Z380⟩,⟨(R u96 Z1542 96),(R Z5336 u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6448,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3498,Z7194,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z660 79),(R Z4768 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,(R Z5567 u90 90),Z1897,Z1897⟩,⟨Z2645,Z6672,Z2645,Z2645⟩,⟨Z3760,(R Z7446 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R (R Z965 u84 84) u91 91),Z4900,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2138,(R Z5864 u124 124),Z2138,Z2138⟩,⟨(R u113 Z2955 113),Z6842,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4042 u124 124),Z7771,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4354,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1294,(R (R (R Z5233 u84 84) u90 90) u124 124),Z1294,Z1294⟩,⟨Z2319,Z6167,Z2319,Z2319⟩,⟨(R u127 Z3254 127),Z7096,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4652,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6548,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3579,Z7239,Z3579,Z3579⟩⟩,⟨⟨Z716,Z4791,Z716,Z716⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z5639 u91 91),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6720,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3854,Z7585,Z3854,Z3854⟩⟩,⟨⟨Z1032,Z5076,Z1032,Z1032⟩,⟨Z2154,Z5968,Z2154,Z2154⟩,⟨(R (R Z3013 u90 90) u124 124),Z6875,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨Z4162,(R Z7822 u104 104),Z4162,Z4162⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4170,(R Z7829 u104 104),(R u1 Z6 1)⟩,⟨Z1057,Z5085,Z1057,Z1057⟩,⟨Z2163,Z5995,Z2163,Z2163⟩,⟨Z3018,(R Z6894 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z213 1),(R Z4364 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1305,(R Z5254 u84 84),Z1305,Z1305⟩,⟨Z2342,Z6196,Z2342,Z2342⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7104,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z459,Z4664,Z459,Z459⟩,⟨Z1765,(R Z5395 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2528 113),Z6560,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3596,Z7248,Z3596,Z3596⟩⟩,⟨⟨(R Z721 u80 80),(R Z4797 u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z2002,Z5701,Z2002,Z2002⟩,⟨(R u118 Z2781 118),Z6727,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3862,Z7604,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4208 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,Z5174,Z1093,Z1093⟩,⟨Z2179,Z6031,Z2179,Z2179⟩,⟨(R u63 Z3128 63),(R Z6939 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z275,(R Z4418 u90 90),Z275,Z275⟩,⟨Z1471,(R Z5300 u84 84),Z1471,Z1471⟩,⟨(R Z2369 u38 38),(R Z6268 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3320,Z7151,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),Z4698,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1821 36),Z5414,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2545 49),Z6607,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3670,Z7286,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z767 15),(R Z4832 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z2048 36),Z5832,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2834 127),Z6755,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3886,(R Z7715 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4258 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1168,(R Z5192 u124 124),Z1168,Z1168⟩,⟨Z2223,Z6083,Z2223,Z2223⟩,⟨(R Z3201 u54 54),Z7006,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z340 79),Z4484,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1510,Z5320,Z1510,Z1510⟩,⟨Z2393,Z6348,Z2393,Z2393⟩,⟨Z3452,Z7177,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z621 15),(R Z4732 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1837 36),Z5505,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2598 49),(R Z6643 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3733,Z7391,Z3733,Z3733⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4888,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2113,Z5851,Z2113,Z2113⟩,⟨(R (R Z2910 u88 88) u104 104),Z6790,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z4020,(R Z7753 u104 104),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4316 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1201 24),(R Z5214 u84 84),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u36 Z2253 36),Z6139,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3237 63),Z7048,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4628,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5344 u91 91),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2477,(R Z6508 u104 104),Z2477,Z2477⟩,⟨Z3525,Z7199,Z3525,Z3525⟩⟩,⟨⟨Z688,(R Z4776 u84 84),Z688,Z688⟩,⟨(R u102 Z1906 102),(R Z5574 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u36 Z2667 36),Z6687,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3765,Z7458,Z3765,Z3765⟩⟩,⟨⟨Z974,(R Z5058 u84 84),Z974,Z974⟩,⟨Z2143,(R Z5869 u124 124),Z2143,Z2143⟩,⟨Z2969,Z6850,Z2969,Z2969⟩,⟨(R Z4124 u84 84),(R Z7781 u104 104),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4180,Z7836,(R u1 Z18 1)⟩,⟨Z1074,(R Z5108 u90 90),Z1074,Z1074⟩,⟨Z2167,(R Z6003 u104 104),Z2167,Z2167⟩,⟨(R u127 Z3056 127),Z6902,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4376 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1310 u28 28),(R Z5286 u84 84),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2347,(R Z6208 u104 104),Z2347,Z2347⟩,⟨(R u63 Z3269 63),Z7127,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4674,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1782,Z5400,Z1782,Z1782⟩,⟨(R u113 Z2532 113),(R Z6575 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3635,Z7256,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z731 15),Z4807,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2024 u104 104),Z5818,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6735,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3868,Z7623,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z35,(R Z4232 u84 84),Z35,Z35⟩,⟨Z1110,Z5178,Z1110,Z1110⟩,⟨Z2183,Z6043,Z2183,Z2183⟩,⟨(R u127 Z3153 127),Z6982,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4438 u91 91),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1481,(R Z5304 u84 84),Z1481,Z1481⟩,⟨(R u102 Z2379 102),Z6280,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3327,(R Z7155 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),Z4708,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1825 36),(R Z5423 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6615,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3686,Z7331,Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4876,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,(R Z5837 u124 124),Z2083,Z2083⟩,⟨(R u127 Z2846 127),Z6763,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨(R Z3982 u84 84),Z7729,(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4284,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5196 u84 84),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2236,Z6091,Z2236,Z2236⟩,⟨(R u118 Z3212 118),(R Z7019 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4492,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1520,(R Z5325 u124 124),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6420,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,Z7183,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z646 79),(R Z4754 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1843 36),(R (R Z5530 u90 90) u124 124),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2623 113),Z6655,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3742,Z7417,Z3742,Z3742⟩⟩,⟨⟨Z917,(R Z4892 u124 124),Z917,Z917⟩,⟨Z2130,Z5856,Z2130,Z2130⟩,⟨(R u49 Z2932 49),(R Z6832 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4028,Z7758,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4324,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1260,(R (R Z5220 u84 84) u124 124),Z1260,Z1260⟩,⟨Z2269,Z6147,Z2269,Z2269⟩,⟨(R u63 Z3242 63),Z7058,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4636,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5349 u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6524,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3563,Z7218,Z3563,Z3563⟩⟩,⟨⟨Z694,(R Z4781 u84 84),Z694,Z694⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5581 u90 90),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6699,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3823,(R Z7471 u104 104),Z3823,Z3823⟩⟩,⟨⟨(R u24 Z982 24),(R Z5069 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2147,Z5910,Z2147,Z2147⟩,⟨Z2981,(R Z6856 u104 104),Z2981,Z2981⟩,⟨(R Z4134 u90 90),Z7788,(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4190 u84 84),Z7845,(R u65 Z22 65)⟩,⟨(R u24 Z1078 24),(R (R Z5113 u90 90) u124 124),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2171,Z6011,Z2171,Z2171⟩,⟨Z3092,Z6908,Z3092,Z3092⟩⟩,⟨⟨Z247,(R Z4398 u90 90),Z247,Z247⟩,⟨(R Z1364 u28 28),(R (R Z5290 u84 84) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2352,Z6224,Z2352,Z2352⟩,⟨(R u127 Z3293 127),Z7131,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4682,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1810,Z5404,Z1810,Z1810⟩,⟨(R u113 Z2536 113),Z6584,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3642,Z7262,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z748 79),Z4812,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6742,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,⟨Z3876,Z7629,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4242 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u118 Z1120 118),Z5183,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2187,Z6064,Z2187,Z2187⟩,⟨(R u127 Z3164 127),Z6989,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z300,(R Z4452 u91 91),Z300,Z300⟩,⟨(R Z1495 u95 95),(R (R Z5308 u84 84) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u102 Z2383 102),Z6308,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3378,Z7162,Z3378,Z3378⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4716 u124 124),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u36 Z1829 36),(R Z5439 u91 91),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6627,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3701,Z7359,Z3701,Z3701⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4880,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2096,Z5842,Z2096,Z2096⟩,⟨(R u127 Z2852 127),(R Z6772 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3992,Z7736,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4298,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1185 24),(R Z5203 u84 84),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2241,Z6104,Z2241,Z2241⟩,⟨(R u118 Z3220 118),Z7031,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z366,Z4502,Z366,Z366⟩,⟨Z1536,(R Z5332 u90 90),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6436,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3493,Z7191,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z657 79),Z4765,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1891,(R Z5563 u90 90),Z1891,Z1891⟩,⟨(R u113 Z2634 113),Z6663,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3756,(R Z7437 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z940,Z4897,Z940,Z940⟩,⟨Z2135,(R Z5860 u124 124),Z2135,Z2135⟩,⟨(R u113 Z2947 113),Z6838,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4036,Z7763,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4348,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R Z5229 u84 84) u90 90),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6156,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u127 Z3250 127),Z7063,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4646,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5359,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z6540,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3574,Z7224,Z3574,Z3574⟩⟩,⟨⟨Z705,(R Z4785 u90 90),Z705,Z705⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5585 u90 90),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u49 Z2719 49),Z6713,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3842,Z7482,Z3842,Z3842⟩⟩,⟨⟨Z1023,Z5073,Z1023,Z1023⟩,⟨Z2151,Z5959,Z2151,Z2151⟩,⟨Z2990,(R Z6866 u104 104),Z2990,Z2990⟩,⟨Z4142,(R Z7799 u104 104),Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4200 u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1084,Z5167,Z1084,Z1084⟩,⟨Z2175,Z6019,Z2175,Z2175⟩,⟨(R Z3096 u28 28),Z6916,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4406 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1465,(R (R Z5296 u84 84) u124 124),Z1465,Z1465⟩,⟨Z2360,Z6255,Z2360,Z2360⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7139,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4690,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1815 u100 100),Z5409,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2540 113),Z6599,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3658,(R Z7275 u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z755 79),(R Z4822 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2038,Z5827,Z2038,Z2038⟩,⟨Z2806,Z6749,Z2806,Z2806⟩,⟨Z3881,Z7694,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4250 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z5187,Z1129,Z1129⟩,⟨Z2209,(R Z6075 u104 104),Z2209,Z2209⟩,⟨Z3196,Z6997,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4462 u91 91) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1500,(R (R Z5312 u84 84) u124 124),Z1500,Z1500⟩,⟨(R u102 Z2388 102),Z6332,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3417,Z7167,Z3417,Z3417⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4724 u124 124),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u36 Z1833 36),Z5490,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2576 113),(R Z6635 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3716,Z7383,Z3716,Z3716⟩⟩,⟨⟨Z886,Z4884,Z886,Z886⟩,⟨Z2108,Z5846,Z2108,Z2108⟩,⟨(R u24 Z2878 24),Z6782,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨(R Z4000 u91 91),Z7747,(R Z4000 u91 91),(R Z4000 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4306 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1192 24),(R Z5207 u84 84),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2245,Z6120,Z2245,Z2245⟩,⟨Z3226,Z7042,Z3226,Z3226⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4512,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1546,(R Z5337 u90 90),Z1546,Z1546⟩,⟨Z2454,Z6496,Z2454,Z2454⟩,⟨Z3500,(R Z7195 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z669,(R Z4769 u84 84),Z669,Z669⟩,⟨(R u102 Z1899 102),(R Z5568 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2647,Z6675,Z2647,Z2647⟩,⟨Z3761,Z7448,Z3761,Z3761⟩⟩,⟨⟨(R Z966 u84 84),(R Z4901 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2139,Z5865,Z2139,Z2139⟩,⟨(R u113 Z2956 113),Z6843,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4044 u124 124),(R Z7776 u104 104),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨Z194,Z4356,Z194,Z194⟩,⟨Z1295,(R (R Z5234 u84 84) u90 90),Z1295,Z1295⟩,⟨Z2327,Z6168,Z2327,Z2327⟩,⟨(R u127 Z3255 127),Z7097,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4656,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1712,Z5390,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6551,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,(R Z7241 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z717,Z4792,Z717,Z717⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5647 u91 91),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u113 Z2739 113),Z6721,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3858,Z7587,Z3858,Z3858⟩⟩,⟨⟨Z1046,Z5081,Z1046,Z1046⟩,⟨Z2155,Z5980,Z2155,Z2155⟩,⟨(R (R Z3014 u90 90) u124 124),Z6878,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,⟨Z4164,(R Z7823 u104 104),Z4164,Z4164⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4172,(R Z7831 u104 104),(R u1 Z7 1)⟩,⟨Z1063,(R Z5086 u124 124),Z1063,Z1063⟩,⟨Z2164,Z5996,Z2164,Z2164⟩,⟨(R u63 Z3024 63),Z6896,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4366,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1306,(R Z5255 u84 84),Z1306,Z1306⟩,⟨Z2343,Z6200,Z2343,Z2343⟩,⟨(R u63 Z3265 63),Z7106,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z465,(R Z4668 u124 124),Z465,Z465⟩,⟨(R u36 Z1770 36),Z5397,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2529 113),Z6567,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3613,(R Z7250 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z723 u80 80),Z4798,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z2015,Z5702,Z2015,Z2015⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6728,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3863,Z7608,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4222 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5175,Z1107,Z1107⟩,⟨Z2180,Z6032,Z2180,Z2180⟩,⟨(R u63 Z3140 63),Z6941,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4420 u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1478,(R (R Z5301 u84 84) u124 124),Z1478,Z1478⟩,⟨(R Z2370 u38 38),Z6272,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3324,(R Z7152 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4700,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u36 Z1822 36),(R Z5415 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2549 49),Z6608,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3680,Z7287,Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4834 u91 91),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z2049 36),(R Z5833 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2837 127),(R Z6757 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3915,(R Z7717 u104 104),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4262 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1171,(R Z5193 u84 84),Z1171,Z1171⟩,⟨Z2224,Z6084,Z2224,Z2224⟩,⟨(R Z3202 u54 54),(R Z7016 u104 104),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z341 79),Z4486,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1517,Z5321,Z1517,Z1517⟩,⟨(R u102 Z2394 102),Z6408,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3458,Z7178,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z622 15),(R Z4751 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1838 36),(R Z5506 u124 124),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2610 49),(R Z6644 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3735,Z7392,Z3735,Z3735⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4889,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2115,(R Z5852 u124 124),Z2115,Z2115⟩,⟨Z2912,Z6792,Z2912,Z2912⟩,⟨Z4022,Z7754,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4318 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z5216 u84 84),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2254,Z6140,Z2254,Z2254⟩,⟨(R u63 Z3238 63),Z7049,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z406,Z4630,Z406,Z406⟩,⟨(R u96 (R u92 Z1645 92) 96),(R Z5345 u91 91),(R u96 (R u92 Z1645 92) 96),(R u96 (R u92 Z1645 92) 96)⟩,⟨Z2478,Z6512,Z2478,Z2478⟩,⟨Z3536,Z7201,Z3536,Z3536⟩⟩,⟨⟨Z689,(R Z4777 u84 84),Z689,Z689⟩,⟨Z1911,(R Z5577 u90 90),Z1911,Z1911⟩,⟨(R (R Z2694 u100 100) u124 124),Z6688,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3771,Z7467,Z3771,Z3771⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z5060 u84 84) u91 91),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2144,Z5870,Z2144,Z2144⟩,⟨Z2977,Z6851,Z2977,Z2977⟩,⟨Z4128,Z7782,Z4128,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4184 u124 124),Z7837,(R u65 Z19 65)⟩,⟨Z1075,(R Z5110 u90 90),Z1075,Z1075⟩,⟨Z2168,(R Z6004 u104 104),Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z6904,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4390 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1311 u28 28),(R Z5287 u84 84),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2348,Z6212,Z2348,Z2348⟩,⟨(R u63 Z3270 63),Z7128,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4676,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1791,(R Z5401 u124 124),Z1791,Z1791⟩,⟨(R u113 Z2533 113),(R Z6576 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3637,(R Z7258 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z735 15),Z4809,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2025 u104 104),Z5819,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 Z2792 118),Z6737,(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3873,Z7624,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4236 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1111 118),Z5179,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2184,Z6052,Z2184,Z2184⟩,⟨(R u127 Z3154 127),Z6983,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4440 u91 91),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1482,(R (R Z5305 u84 84) u124 124),Z1482,Z1482⟩,⟨Z2380,Z6284,Z2380,Z2380⟩,⟨Z3372,(R Z7157 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),Z4710,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1826 36),(R Z5427 u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2569 113),Z6616,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3690,Z7350,Z3690,Z3690⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4877,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2084,Z5838,Z2084,Z2084⟩,⟨(R u127 Z2847 127),Z6768,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨(R Z3984 u84 84),Z7731,(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4286,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5200 u84 84),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2237,Z6092,Z2237,Z2237⟩,⟨(R u118 Z3214 118),(R Z7021 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z349,Z4494,Z349,Z349⟩,⟨(R u96 Z1528 96),Z5326,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6423 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,Z7185,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z647 79),(R Z4755 u91 91),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1844 36),(R Z5559 u90 90),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u113 Z2624 113),Z6656,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3745,Z7419,Z3745,Z3745⟩⟩,⟨⟨Z922,Z4894,Z922,Z922⟩,⟨Z2131,Z5857,Z2131,Z2131⟩,⟨(R u113 Z2940 113),Z6834,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z4030,Z7759,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4340,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,(R Z5221 u84 84),Z1280,Z1280⟩,⟨(R u76 Z2272 76),Z6148,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u63 Z3247 63),Z7059,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4638,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5350 u91 91) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6532,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3564,(R Z7220 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z695,(R (R Z4782 u84 84) u124 124),Z695,Z695⟩,⟨(R u102 Z1957 102),(R (R Z5582 u90 90) u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6700,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3828,Z7478,Z3828,Z3828⟩⟩,⟨⟨(R u24 Z983 24),(R Z5070 u84 84),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2148,Z5942,Z2148,Z2148⟩,⟨Z2984,(R Z6863 u104 104),Z2984,Z2984⟩,⟨(R Z4136 u90 90),Z7790,(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4192 u84 84),Z7847,(R u65 Z23 65)⟩,⟨(R u24 Z1079 24),Z5134,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2172,Z6012,Z2172,Z2172⟩,⟨(R Z3093 u28 28),(R Z6910 u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z261,(R Z4400 u90 90),Z261,Z261⟩,⟨(R Z1366 u28 28),(R Z5293 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2354,Z6232,Z2354,Z2354⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7132,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4684,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1812 u100 100),Z5405,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2537 113),Z6588,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3644,Z7264,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z750 79),(R Z4814 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z2035 36),Z5824,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6744,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3878,Z7631,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4244 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u118 Z1121 118),Z5184,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2188,Z6068,Z2188,Z2188⟩,⟨(R u127 Z3166 127),Z6992,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4456 u91 91),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1496 u95 95),(R Z5309 u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2384,Z6312,Z2384,Z2384⟩,⟨Z3380,Z7163,Z3380,Z3380⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4718,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u36 Z1830 36),Z5450,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6628,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3703,Z7361,Z3703,Z3703⟩⟩,⟨⟨Z864,(R Z4881 u124 124),Z864,Z864⟩,⟨Z2104,Z5843,Z2104,Z2104⟩,⟨Z2855,Z6774,Z2855,Z2855⟩,⟨(R Z3994 u90 90),Z7738,(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4300,Z88,Z88⟩,⟨(R u24 Z1186 24),(R Z5204 u84 84),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2242,Z6107,Z2242,Z2242⟩,⟨(R u118 Z3221 118),Z7037,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u24 Z369 24),Z4504,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u96 Z1540 96),(R Z5333 u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6439,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3495,Z7192,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z658 79),(R Z4766 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u38 38),(R (R Z5564 u90 90) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2635 113),Z6664,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3758,Z7441,Z3758,Z3758⟩⟩,⟨⟨Z941,Z4898,Z941,Z941⟩,⟨Z2136,(R Z5862 u124 124),Z2136,Z2136⟩,⟨(R u113 Z2952 113),Z6839,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4038,Z7765,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4350,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1286 u90 90),(R (R Z5231 u84 84) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,Z6159,Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z7067,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4648,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5360,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6543 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3575,Z7226,Z3575,Z3575⟩⟩,⟨⟨Z714,(R Z4786 u91 91),Z714,Z714⟩,⟨(R u118 (R u102 Z1967 102) 118),(R (R Z5586 u90 90) u124 124),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6714,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3847,Z7485,Z3847,Z3847⟩⟩,⟨⟨Z1025,(R Z5074 u90 90),Z1025,Z1025⟩,⟨Z2152,Z5960,Z2152,Z2152⟩,⟨Z2997,(R Z6868 u104 104),Z2997,Z2997⟩,⟨Z4144,Z7809,Z4144,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4202 u84 84) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1087 24),Z5168,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2176,Z6020,Z2176,Z2176⟩,⟨(R Z3097 u28 28),Z6935,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4408 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1468,(R Z5297 u84 84),Z1468,Z1468⟩,⟨Z2361,Z6256,Z2361,Z2361⟩,⟨Z3317,Z7140,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z500 76),Z4692,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1817,Z5411,Z1817,Z1817⟩,⟨Z2541,Z6600,Z2541,Z2541⟩,⟨Z3661,(R Z7277 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4823 u90 90),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2039,Z5828,Z2039,Z2039⟩,⟨(R u63 Z2814 63),Z6751,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3882,(R Z7698 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4252 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1130 24),(R Z5188 u124 124),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2212,(R Z6076 u104 104),Z2212,Z2212⟩,⟨(R Z3198 u54 54),Z6998,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4464 u91 91) u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1505,(R Z5313 u90 90),Z1505,Z1505⟩,⟨(R u102 Z2389 102),Z6336,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3418,Z7169,Z3418,Z3418⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4726,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u36 Z1834 36),Z5495,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2577 113),(R Z6636 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3718,Z7387,Z3718,Z3718⟩⟩,⟨⟨Z887,Z4885,Z887,Z887⟩,⟨Z2109,Z5847,Z2109,Z2109⟩,⟨(R Z2880 u54 54),Z6783,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z4002,(R Z7749 u104 104),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4308 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1194 24),(R (R Z5208 u84 84) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u36 Z2247 36),Z6128,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3232 63),Z7043,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4622,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1551 u90 90),(R (R Z5338 u90 90) u124 124),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2465,Z6500,Z2465,Z2465⟩,⟨Z3517,Z7196,Z3517,Z3517⟩⟩,⟨⟨Z671,(R (R Z4770 u84 84) u90 90),Z671,Z671⟩,⟨(R u102 Z1900 102),(R Z5571 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u36 Z2664 36),Z6676,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3762,Z7450,Z3762,Z3762⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z4902,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2140,(R Z5866 u124 124),Z2140,Z2140⟩,⟨(R u113 Z2958 113),Z6845,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4046,(R Z7777 u104 104),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4358,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1296,(R (R Z5243 u84 84) u91 91),Z1296,Z1296⟩,⟨Z2328,Z6172,Z2328,Z2328⟩,⟨(R u127 Z3257 127),Z7098,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4658,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1737 u38 38),Z5392,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2525 113),Z6552,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3591,Z7243,Z3591,Z3591⟩⟩,⟨⟨(R Z718 u80 80),Z4793,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5689,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2743 113),Z6722,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3859,Z7592,Z3859,Z3859⟩⟩,⟨⟨Z1048,Z5082,Z1048,Z1048⟩,⟨Z2156,Z5988,Z2156,Z2156⟩,⟨(R (R Z3015 u90 90) u124 124),Z6882,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,⟨Z4166,(R Z7824 u104 104),Z4166,Z4166⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27621 ok27621)
