import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s29295 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 352291) (lf 7084387489496965791790) (lf 352291) (lf 352291)) (node (lf 14832672909) (lf 1062972117538930708) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 801717703512834060) (lf 7584210991) (lf 7584210991))) (node (node (lf 109960827576454) (lf 3228021) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452267) (lf 9298167921729048674362) (lf 16040452267) (lf 16040452267)) (node (lf 5839151175) (lf 1004423675531460664) (lf 5839151175) (lf 5839151175)) (node (lf 2023543) (lf 8707664924895688933396) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 9297933711458680799248) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1008923970718318676) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 1044946171204460618) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 6789203553321033809962) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944730714125) (lf 7896107269240841109532) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 860268902083624972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 9002776794681489833992) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 9002956965054864048184) (lf 3440913) (lf 3440913)))) (node (node (node (lf 873778601320824964) (lf 3162451) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 126455515504774) (lf 1008901980485746734) (lf 126455515504774) (lf 126455515504774)) (node (lf 15101190345) (lf 990883183862710310) (lf 15101190345) (lf 15101190345)) (node (lf 1657395039200723052) (lf 909804095509331980) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 131954281660560) (lf 981890277923520576) (lf 131954281660560) (lf 131954281660560)) (node (lf 991319) (lf 122609640030268) (lf 991319) (lf 991319)) (node (lf 70926621122665) (lf 1044916484390223892) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161191059) (lf 8265042144118633463824) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026797) (lf 8855446079352376918102) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 1062970465587028060) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 8117450191423830261802) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 8855446047466539712540) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466154191170060422) (lf 882810539720867852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 891787497708158984) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359007) (lf 990902974870536252) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 102816082665643) (lf 9298023804341949300790) (lf 102816082665643) (lf 102816082665643)) (node (lf 63227757748243) (lf 990896932791222314) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679251) (lf 9002956940865608237068) (lf 7852679251) (lf 7852679251))) (node (node (lf 11611021453) (lf 1008913531800387648) (lf 11611021453) (lf 11611021453)) (node (lf 1515699) (lf 8265069196502723313736) (lf 1515699) (lf 1515699)) (node (lf 121510733439179) (lf 909834883244310596) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968632) (lf 8707773011286746021908) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838659603) (lf 6715389547731715719196) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 860264503768612872) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 6567671468958578475016) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 1098976173398392882) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 7600923344060025405484) (lf 1319063) (lf 1319063)) (node (lf 15638012103) (lf 1098983321835044876) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 8117513223126915891208) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 8560280149878373056580) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 8265006138411358617658) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045651) (lf 1044940128856637490) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 6789167512429386874900) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 1117010368419266646) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 9298167929425630068808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1004413780866187334) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 9002812839971183280166) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450144256008) (lf 9150404801462079504412) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 17248559289) (lf 882780300131205128) (lf 17248559289) (lf 17248559289)) (node (lf 1941733) (lf 8117233999950018412552) (lf 1941733) (lf 1941733)) (node (lf 17248952513) (lf 9003074055346641010738) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 1116987273641623596) (lf 2214830097) (lf 2214830097)) (node (lf 15772278987) (lf 882786897200971796) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091627) (lf 7748299120674179547148) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178813) (lf 9003074085033454960744) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 90119) (lf 3260743) (lf 90119) (lf 90119)) (node (lf 15302230148) (lf 864786791604420654) (lf 15302230148) (lf 15302230148)) (node (lf 1695823) (lf 1004396186532397094) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 8117369110137863028748) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 7896107289032050409536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 1062950674377728056) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 7305739396888977145876) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 9150404794865009737744) (lf 1319057) (lf 1319057)) (node (lf 1531963) (lf 1008926169741606996) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1098989367538212938) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606975724) (lf 7748434245155675324458) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537050976269) (lf 9298059818845317169180) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 747674510333100044) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 8707664918298619166728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490067) (lf 8707908139066776682552) (lf 3490067) (lf 3490067)))) (node (node (node (lf 4630585349) (lf 3227993) (lf 4630585349) (lf 4630585349)) (node (lf 7046897703) (lf 8265105211006091182126) (lf 7046897703) (lf 7046897703)) (node (lf 15101190289) (lf 1098983323579875366) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 1098955282677465100) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957888523) (lf 1116999920441557020) (lf 24740957888523) (lf 24740957888523)) (node (lf 63225878437907) (lf 1135012667535818816) (lf 63225878437907) (lf 63225878437907)) (node (lf 991317) (lf 127558314950716) (lf 991317) (lf 991317)) (node (lf 8658034793) (lf 7453367392674450538516) (lf 8658034793) (lf 8658034793))) (node (node (lf 7748434236364146507923) (lf 8265069165716397735952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 8855446081551400173658) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 1062977068226936936) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 9002920928561263624234) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084564) (lf 9298275991627431346204) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259987013) (lf 1004411577950584844) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 1044909887320457224) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522847) (lf 1062970465587003452) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 129205167038635) (lf 1008906378532257846) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361377491) (lf 1062954526829281322) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 8707908114877520871436) (lf 8255332403) (lf 8255332403))) (node (node (lf 11611119757) (lf 963880284506996808) (lf 11611119757) (lf 11611119757)) (node (lf 16443138197) (lf 963880277192114248) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139035) (lf 990899676537126980) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 9002956945263654748180) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 774704903452196892) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 666607518017028104) (lf 1564859) (lf 1564859)) (node (lf 1089999768121016514) (lf 8117197971152999383048) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658034785) (lf 8560172053591711318066) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 9150449846254446313516) (lf 1269911) (lf 1269911)) (node (lf 13490495625) (lf 860280997248581652) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 8707854069482969071624) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 9003056050843736145988) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1140924423) (lf 3309933) (lf 1140924423) (lf 1140924423)) (node (lf 11611234445) (lf 8265042167208377647162) (lf 11611234445) (lf 11611234445)) (node (lf 64327135158293) (lf 1098983324385181746) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681428) (lf 7453250299084138692628) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1187857) (lf 1117015865977405536) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 963883575726997582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 1044943978019749958) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558077) (lf 9002839861568947552294) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6107389979) (lf 837755298235498524) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 909801897895477256) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 6272640657369000624136) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 990893079265771576) (lf 3219847) (lf 3219847))) (node (node (lf 532513) (lf 9298140892434703007788) (lf 532513) (lf 532513)) (node (lf 1663173) (lf 909808494965243924) (lf 1663173) (lf 1663173)) (node (lf 16175177957) (lf 9002677717688710758412) (lf 16175177957) (lf 16175177957)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 900815588623450158) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339913230) (lf 1004403883113906214) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 828739301277106188) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (node (lf 12953444497) (lf 9150485886046581620800) (lf 12953444497) (lf 12953444497)) (node (lf 1108007568553853078) (lf 1099000916973879352) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130743) (lf 8560117993903508357140) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 837748701165731856) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 1117015860944044116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 1044950575089516626) (lf 1826911) (lf 1826911)) (node (lf 1153060609204256988) (lf 8560118005998136262698) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85835946946058649289785356) (lf 981870486714220572) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 1004396184787566604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258185) (lf 7305739390291907379208) (lf 7047258185) (lf 7047258185)) (node (lf 3293461) (lf 909834881834975292) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 162734700691464) (lf 7379535399074901999670) (lf 162734700691464) (lf 162734700691464)) (node (lf 1974497) (lf 860288695306485802) (lf 1974497) (lf 1974497)) (node (lf 16175177961) (lf 8117450174931155845132) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887652997286160605194) (lf 1008913530592428078) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11289920815357025861650) (lf 9298140903429819285568) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 991305) (lf 129757338239036) (lf 991305) (lf 991305)) (node (lf 141303956283625) (lf 8707745989688981749780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046450943836164) (lf 1116971880478834704) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 9150666047623862812768) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 1099005860212703327) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 8560118010396182773810) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 9150404810258172526636) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 1004418175020449804) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 7453367386077380771848) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 1099008059235991612) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064430763) (lf 8855446061760190873654) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1089988771729391762) (lf 860288695843356722) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 6567788569145960087572) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 1117005970372755534) (lf 3154255887) (lf 3154255887)) (node (lf 2007189) (lf 1117002666804412488) (lf 2007189) (lf 2007189)) (node (lf 9224371956933029675210) (lf 1044957722250641476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 8707908119275567382548) (lf 16980599019) (lf 16980599019))) (node (node (lf 1543675913) (lf 9297933718055750565916) (lf 1543675913) (lf 1543675913)) (node (lf 35738222010401) (lf 860285394489851912) (lf 35738222010401) (lf 35738222010401)) (node (lf 7852630117) (lf 6272559592575707807752) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 8117477217419641045042) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 8855337969871575646252) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 801722103908155412) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 9003074032256896827400) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 8707854105766852788298) (lf 3359031) (lf 3359031)))) (node (node (node (lf 139273) (lf 3441009) (lf 139273) (lf 139273)) (node (lf 15906218125) (lf 1008908577555513402) (lf 15906218125) (lf 15906218125)) (node (lf 7852433477) (lf 882810542673657912) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028083) (lf 9002776801278559600660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784716) (lf 6862891436130552741904) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023607) (lf 1135020364117213262) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861204) (lf 1062972120894373958) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68726792364093) (lf 1098969576328626214) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 7379562406379015110684) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 1004423672310235144) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 8707610875103090622472) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 7305793459875714990136) (lf 3326211) (lf 3326211))) (node (node (lf 6510092321) (lf 9150666019036560490540) (lf 6510092321) (lf 6510092321)) (node (lf 14832722117) (lf 1004418175557320724) (lf 14832722117) (lf 14832722117)) (node (lf 139104127590573) (lf 8560036924712169029644) (lf 139104127590573) (lf 139104127590573)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 8265069182209072152622) (lf 127005338427527) (lf 127005338427527)) (node (lf 1695945) (lf 1004410480183771174) (lf 1695945) (lf 1695945)) (node (lf 70926084186217) (lf 8560117989505461846028) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 16174653585) (lf 8265069192104676802624) (lf 16174653585) (lf 16174653585)) (node (lf 6510272585) (lf 108864469516348) (lf 6510272585) (lf 6510272585)) (node (lf 16577781943) (lf 891794094777925652) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 8265006115321614434320) (lf 5570453523) (lf 5570453523)) (node (lf 855786745484361882) (lf 1135043453861691476) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 1099000918718709842) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 909820588183748650) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230805) (lf 1134992876326518812) (lf 121506572230805) (lf 121506572230805)) (node (lf 118210990497927) (lf 1004403881369075724) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121032777) (lf 8560117987306438590472) (lf 8121032777) (lf 8121032777)) (node (lf 3391773) (lf 1098986069003108412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3244381) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 7379562420672666271798) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101141137) (lf 1004410480452206634) (lf 15101141137) (lf 15101141137)) (node (lf 1974505) (lf 8560181039900245147660) (lf 1974505) (lf 1974505))) (node (node (lf 10537246859) (lf 900827140743299136) (lf 10537246859) (lf 10537246859)) (node (lf 12550824083) (lf 9298239982621621616704) (lf 12550824083) (lf 12550824083)) (node (lf 67626072694859) (lf 891820491177246788) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360888) (lf 8707754996888236507156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 8855446040869469945872) (lf 1237015) (lf 1237015)) (node (lf 11658900734477227884572) (lf 105012756471820) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925349) (lf 1099008066416705644) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 909824986230259762) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 8264979109117012951084) (lf 188431) (lf 188431)) (node (lf 7047028745) (lf 1044912086343999500) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 9002920942854914785348) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 9298239977124063477814) (lf 1417261) (lf 1417261)) (node (lf 5704933445) (lf 891817741525762098) (lf 5704933445) (lf 5704933445)) (node (lf 16577880243) (lf 7748380189865518874644) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 123158389325908) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 8265123239698251857992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1098986074036666436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 8560054953404329705510) (lf 16846315707) (lf 16846315707))) (node (node (lf 466965) (lf 6863008536317934354460) (lf 466965) (lf 466965)) (node (lf 96718788228421268288241696) (lf 74771019038728) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 8707854092572713254962) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826959) (lf 8265069181109560524844) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 105013293056020) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429734148749317144620) (lf 6789068428839538032652) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391803) (lf 9003002015344788996178) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79174032212100) (lf 3539313) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594852366) (lf 8265105217603160948794) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 1004413779926663224) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 7453286327881157722132) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956873) (lf 8264843985735028801552) (lf 9731956873) (lf 9731956873)) (node (lf 532537) (lf 9150593980134220103758) (lf 532537) (lf 532537)) (node (lf 12839492374438441811996) (lf 1004418179181199434) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245805) (lf 9002956955159259398182) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 9150449837458353291292) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910847266882) (lf 1062954524547579912) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257831) (lf 765686707470549000) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 8560172056890246201400) (lf 3293453) (lf 3293453))) (node (node (lf 12953329809) (lf 7084369475098456277038) (lf 12953329809) (lf 12953329809)) (node (lf 1941725) (lf 1044916484390510612) (lf 1941725) (lf 1941725)) (node (lf 1957999) (lf 8560054939110678544396) (lf 1957999) (lf 1957999)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 417827) (lf 7379535394676855488558) (lf 417827) (lf 417827)) (node (lf 15906414733) (lf 1098983322371915796) (lf 15906414733) (lf 15906414733)) (node (lf 7449731119) (lf 7231925394598193938444) (lf 7449731119) (lf 7449731119))) (node (node (lf 109960827576452) (lf 3277173) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745419407) (lf 9298276008120105762874) (lf 11745419407) (lf 11745419407)) (node (lf 5839052823) (lf 1044940129259290680) (lf 5839052823) (lf 5839052823)) (node (lf 8121147479) (lf 9002812830075578630164) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187981) (lf 783705505637187600) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 1080981565829988436) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 1044957722653294666) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653533) (lf 801734196187250730) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237069845) (lf 8265042150715703230492) (lf 51129237069845) (lf 51129237069845)) (node (lf 15369576645) (lf 666609717040283660) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 6789203534629336137736) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 8560280143281303289912) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (node (lf 126456052375686) (lf 1080959575597416494) (lf 126456052375686) (lf 126456052375686)) (node (lf 16174932169) (lf 1004423674323501094) (lf 16174932169) (lf 16174932169)) (node (lf 1657395039200723048) (lf 990868890009960460) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7453250302387237781643) (lf 878307490117713936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281644176) (lf 1008911876090396736) (lf 131954281644176) (lf 131954281644176)) (node (lf 6510256201) (lf 120952655151164) (lf 6510256201) (lf 6510256201)) (node (lf 8121131113) (lf 1062930883168141332) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161207443) (lf 8855337954478412857360) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 9150593984532266614870) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 1062972122370768988) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 8707746001783609655338) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 9150593952646429409308) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 882782499154460684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 909801896486076424) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408159) (lf 1062960569982206012) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 96218878664843) (lf 8265042165009354391606) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020456222141603906) (lf 990885382885965866) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 8560280119092047478796) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049477) (lf 1080971125838446656) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416606357) (lf 8855365006862502707272) (lf 12416606357) (lf 12416606357)) (node (lf 138003542139091) (lf 1004413780731969604) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 9002920916466635718676) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 6862963500321660567580) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 630578720997998600) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 6789032397843495747592) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 7453367409167124955186) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 864785692092792876) (lf 1319055) (lf 1319055)) (node (lf 13490512009) (lf 1098955282677751820) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 8560235080896750436360) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 8707854102468317904964) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417387) (lf 9150449853951027707962) (lf 1417387) (lf 1417387)) (node (lf 51132995624981) (lf 1044957721042681906) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 765693304540315668) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 1008926176385433690) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 9150666034429723279432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 1004418178912763974) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 828753594928267302) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 9297978754052024352796) (lf 3959660571) (lf 3959660571)) (node (lf 17248559265) (lf 891817738707189768) (lf 17248559265) (lf 17248559265)) (node (lf 16443547845) (lf 8559955857719852957704) (lf 16443547845) (lf 16443547845)) (node (lf 17248821441) (lf 882806686598266936) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346525) (lf 8265105209906579554348) (lf 4362346525) (lf 4362346525)) (node (lf 15772377291) (lf 1004410478975811604) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 8117234002149041668108) (lf 16175177963) (lf 16175177963)) (lf 3277117)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 7896071250339426730030) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 860285396503117862) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 8560090967907697573900) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 12953444525) (lf 8043681241621995257920) (lf 12953444525) (lf 12953444525)) (node (lf 1108007568553951430) (lf 1062972119954849848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130803) (lf 7453313349478921994260) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 9297978747454954586128) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 1117012562409111636) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 1099000918181838922) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 9002812842170206535722) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237020685) (lf 927827290783072284) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 1004393985764278284) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584161895) (lf 9002812823478508863496) (lf 7584161895) (lf 7584161895)) (node (lf 3178773) (lf 9003056044246666379320) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 7046750217) (lf 9150593962542034059310) (lf 7046750217) (lf 7046750217)) (node (lf 1843401) (lf 1098969576328912934) (lf 1843401) (lf 1843401)) (node (lf 16175194345) (lf 7305793435686459179020) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957921293) (lf 1135001672419213347) (lf 24740957921293) (lf 24740957921293)) (node (lf 11289668611578869858322) (lf 8265105220901695832128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120967241) (lf 129749620351036) (lf 8120967241) (lf 8120967241)) (node (lf 8121032761) (lf 7748515297854340235284) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 963849490866536464) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 9150593986731289870426) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 1062977062656868447) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 9003001993354556440618) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084556) (lf 783720898799976492) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 40136939708425) (lf 909804096918732812) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 1062924286098374664) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424553) (lf 1098999263142838332) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 102816082649227) (lf 1116992771199762486) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 1062972119015325738) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 9003056020057410568204) (lf 7718199347) (lf 7718199347))) (node (node (lf 6346382602072256233604) (lf 1008916280780783688) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515669) (lf 981894675970031688) (lf 1515669) (lf 1515669)) (node (lf 138003407855819) (lf 1004423676336767044) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 8560280123490093989908) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642887) (lf 8264916049926136627228) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 1004384089891045384) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 8559919828922833928200) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 8707746006181656166450) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 9298023798844391161900) (lf 1269903) (lf 1269903)) (node (lf 128106595131529) (lf 765693306889125908) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 9003001974662858768392) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277107) (lf 9003074065242245660740) (lf 3277107) (lf 3277107)))) (node (node (node (lf 73735) (lf 3342701) (lf 73735) (lf 73735)) (node (lf 15906218155) (lf 8855337977568157040698) (lf 15906218155) (lf 15906218155)) (node (lf 6241820741) (lf 1099000916571226162) (lf 6241820741) (lf 6241820741)) (node (lf 13724918087124272316500) (lf 8117333085738890510356) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9346855575561) (lf 1135030264486920288) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 981897974504915022) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 1044943972181205062) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 882796790993616934) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 8264979100320919928860) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 1004413776705437704) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 6789149491433807593480) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 1044936275599523896) (lf 3285391) (lf 3285391))) (node (node (lf 794657) (lf 8855446056262632734764) (lf 794657) (lf 794657)) (node (lf 1810635) (lf 1004413777510744084) (lf 1810635) (lf 1810635)) (node (lf 16980517101) (lf 6789149493632830849036) (lf 16980517101) (lf 16980517101)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 56628540137479) (lf 8265042160611307880494) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893198023) (lf 105014501015590) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 7231952416195958210572) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (node (lf 16174817455) (lf 9298059838636526469184) (lf 16174817455) (lf 16174817455)) (node (lf 9076798001593970114710) (lf 107764957872188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 8707691946493453205524) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422740499) (lf 9297996761853464100880) (lf 3422740499) (lf 3422740499)) (node (lf 102816351084699) (lf 1135030259721961556) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1044957723190165586) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 8707691958588081111082) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 1008892084881096732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 860285394758287372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 7453313342881852227592) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 990899676335603772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 8264979114614571089974) (lf 1400875) (lf 1400875)) (node (lf 1843345) (lf 105014769451050) (lf 1843345) (lf 1843345)) (node (lf 1974509) (lf 8560172032700990390284) (lf 1974509) (lf 1974509))) (node (node (lf 9887652997285959254020) (lf 1116999921649516590) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550856883) (lf 8855446067257749012544) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449786155080) (lf 134148203733052) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905641238713) (lf 9002893894868871446548) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312403) (lf 1134986279256752144) (lf 10537312403) (lf 10537312403)) (node (lf 68723570745373) (lf 9298240000213807661152) (lf 68723570745373) (lf 68723570745373)) (node (lf 942115) (lf 1099005867393450088) (lf 942115) (lf 942115)) (node (lf 2023647) (lf 8707691962986127622194) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 9297978762848117375020) (lf 778273) (lf 778273)) (node (lf 7047028805) (lf 990868890211549196) (lf 7047028805) (lf 7047028805)) (node (lf 7315742795) (lf 7748515291257270468616) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 8560181070686570725444) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981860438154) (lf 9150593966940080570422) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1089990970752647314) (lf 105015306321970) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 6789149498030877360148) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 117660831105108) (lf 5301739535) (lf 5301739535)) (node (lf 134152768077972) (lf 1135017065582329928) (lf 134152768077972) (lf 134152768077972)) (node (lf 8191345281055680184474) (lf 1062957277017636932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 9003056024455457079316) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214764553) (lf 6862972507520915324956) (lf 2214764553) (lf 2214764553)) (node (lf 70922862567481) (lf 828737102455177224) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315693637) (lf 6567707497755597504520) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 8707773027779420438578) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564823) (lf 9150485875051465343020) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 860288693830090772) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 6124985642184786214924) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 9003002010946742485066) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899086345) (lf 3457393) (lf 4899086345) (lf 4899086345)) (node (lf 1433647) (lf 1080966172667183162) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 882806688410271800) (lf 5704818709) (lf 5704818709)) (node (lf 16712114419) (lf 801722101559345172) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224996691971784712) (lf 7084252365015470014480) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 466999) (lf 8265123242996786741326) (lf 466999) (lf 466999)) (node (lf 12839366271999406669852) (lf 1098987168514957382) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419772) (lf 7748515307749944885286) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 864776895999770652) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1044940126038065160) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 9002758780282980319240) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 7453367412465659838520) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 9298239971626505338924) (lf 10805813393) (lf 10805813393)) (node (lf 1810629) (lf 990873288258060308) (lf 1810629) (lf 1810629)) (node (lf 15906676909) (lf 9002758782482003574796) (lf 15906676909) (lf 15906676909)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 9150512897748741242926) (lf 127005875298439) (lf 127005875298439)) (node (lf 1843407) (lf 1004411579695415334) (lf 1843407) (lf 1843407)) (node (lf 13577380161132323242088) (lf 8707691942095406694412) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 105564794618000) (lf 9150512907644345892928) (lf 105564794618000) (lf 105564794618000)) (node (lf 8120967255) (lf 111057050353724) (lf 8120967255) (lf 8120967255)) (node (lf 16577650871) (lf 909808493555843092) (lf 16577650871) (lf 16577650871))) (node (node (lf 82814444134824463330082835) (lf 9150449830861283524624) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1126004372998078634) (lf 8265123247394833252438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843423) (lf 1044956072647655516) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 990885382684377130) (lf 909407) (lf 909407))) (node (node (lf 121506572230797) (lf 8265105201110486532124) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 105012756185100) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205487820872) (lf 8707691939896383438856) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473693) (lf 909835981346619452) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155205) (lf 3277149) (lf 1155205) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 864791189650931766) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069697294480) (lf 891817740988891178) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1990771) (lf 8560199054298754662412) (lf 1990771) (lf 1990771))) (node (node (lf 11610988683) (lf 927848738507571264) (lf 11610988683) (lf 11610988683)) (node (lf 16308986035) (lf 9298276011418640646208) (lf 16308986035) (lf 16308986035)) (node (lf 50033349713947) (lf 891820484734795844) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315284664) (lf 9002902902068126203924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 188435) (lf 9150593946049359642640) (lf 188435) (lf 188435)) (node (lf 11658900736126696652828) (lf 122606687084582) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1990885) (lf 5460866824533992112136) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 990889780730888242) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778255) (lf 8855274919476792344620) (lf 778255) (lf 778255)) (node (lf 13490512069) (lf 1044957718492545036) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 9002893888271801679880) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 8117513256112264724548) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898317) (lf 9298276005921082507318) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852433491) (lf 1004411580500721714) (lf 7852433491) (lf 7852433491)) (node (lf 16846315731) (lf 8707610881700160389140) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 136347495596067) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 8855419050058031251528) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1098986069003329604) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 6789203551122010554406) (lf 16846250203) (lf 16846250203))) (node (node (lf 270345) (lf 7084369465202851627036) (lf 270345) (lf 270345)) (node (lf 11806492703664705601568) (lf 105012487749640) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 7305577260705321746440) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 9003001997752602951730) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 963864884029325356) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 81370236289044) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314407980) (lf 666609714691473420) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440955) (lf 9003056058540317540434) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900799099506311300) (lf 3506547) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 8265123232001670463546) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 945860937456959544) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114405) (lf 7748434233061047418900) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187983) (lf 9297861653864642740240) (lf 1187983) (lf 1187983)) (node (lf 8120705081) (lf 9298167932724164952142) (lf 8120705081) (lf 8120705081)) (node (lf 15101305051) (lf 990902975072010314) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245789) (lf 9003001991155533185062) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 9298023790048298139676) (lf 14698373275) (lf 14698373275)) (node (lf 11953868501719538221060) (lf 1062924286098661384) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911047) (lf 7231889363602151653384) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 8707746009480191049784) (lf 3326221) (lf 3326221))) (node (node (lf 15101075617) (lf 819750795330633774) (lf 15101075617) (lf 15101075617)) (node (lf 1810573) (lf 1044957719029415956) (lf 1810573) (lf 1810573)) (node (lf 7584211051) (lf 8707628891700623392780) (lf 7584211051) (lf 7584211051)) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 1417349) (lf 837765193840148526) (lf 1417349) (lf 1417349)) (node (lf 15906611341) (lf 1099000914557960212) (lf 15906611341) (lf 15906611341)) (node (lf 16175194347) (lf 7453286323483111211020) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 7600959383852160712768) (lf 16040452263) (lf 16040452263)) (node (lf 65426781003799) (lf 1044957721445335096) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147447) (lf 828743699323617300) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 8264925050528321617936) (lf 10805715081) (lf 10805715081)) (node (lf 16711688377) (lf 1117010363385823316) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 1062960569982378058) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 7231925411090868355114) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888187405) (lf 8855337961075482624028) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 1004384090159480844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 801715504489578504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 8707854095871248138296) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3178841) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 1116988373153251374) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893181585) (lf 1044940128051331110) (lf 13893181585) (lf 13893181585)) (node (lf 1657395039200706664) (lf 1044912086343712780) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1155085) (lf 878307490923020316) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1080969471202066496) (lf 1466419) (lf 1466419)) (node (lf 794709) (lf 122610311200828) (lf 794709) (lf 794709)) (node (lf 66528306077753) (lf 1098959680723976212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 9150485859658302554128) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 9298167937122211463254) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 1098999263142862940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 9002893906963499352106) (lf 2105567) (lf 2105567))) (node (node (lf 720662262378037388) (lf 9298167905236374257692) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1646665) (lf 1004410478438940684) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 945830694041911304) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 1098989367538040892) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 129204361732267) (lf 9150485880549023481910) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438002440724053245970) (lf 1004423674591936554) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 8707854071681992327180) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246853) (lf 1135014321366990912) (lf 10537246853) (lf 10537246853)) (node (lf 1466517) (lf 9150512912042392404040) (lf 1466517) (lf 1466517)) (node (lf 121510733439131) (lf 945863686705791044) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 8117513229723985657876) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 7084324429206577840156) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 1004379691844468744) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 630578718649188360) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 7748515314347014651954) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 8265006130714777223212) (lf 1564833) (lf 1564833)) (node (lf 128106595147913) (lf 1099000914021089292) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250187) (lf 9002956938666584981512) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 9003002007648207601732) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 9298023806540972556346) (lf 11611234445) (lf 11611234445)) (node (lf 64327135158341) (lf 1062954527366152242) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 7231889370199221420052) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 1117012567442522202) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 9298239987019668127816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 990900776048754758) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 7231952430489609371686) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 7084387479601361141788) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 891787499385962504) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007269) (lf 8707529810309797806088) (lf 2007269) (lf 2007269)) (node (lf 3162371) (lf 891813885987225656) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 8855401020266358947884) (lf 6509830173) (lf 6509830173)) (node (lf 14698504331) (lf 891794096455729172) (lf 14698504331) (lf 14698504331)) (node (lf 16980484331) (lf 8559955859918876213260) (lf 16980484331) (lf 16980484331)) (lf 3326269)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691372583) (lf 8265006131814288850990) (lf 3691372583) (lf 3691372583)) (node (lf 43435743043599) (lf 1004400584578973734) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 8707664920497642422284) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 11745468561) (lf 8265042170506912530496) (lf 11745468561) (lf 11745468561)) (node (lf 999917328870719638) (lf 1098983324787834936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130791) (lf 7748461254658811691028) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 7084387473004291375120) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 1135026961187029076) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353181) (lf 990907373118521426) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606910172) (lf 828755793951522858) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569877) (lf 8265069172313467502620) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 860280996711710732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 828737102253850632) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227925) (lf 9003074058645175894072) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 7046897673) (lf 9150666020136072118318) (lf 7046897673) (lf 7046897673)) (node (lf 1974473) (lf 1099000915765919782) (lf 1974473) (lf 1974473)) (node (lf 1974511) (lf 7453367388276404027404) (lf 1974511) (lf 1974511))) (node (node (lf 9887580933094851559428) (lf 1135001672419401772) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920815357227327522) (lf 9298122889031309770816) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 794697) (lf 129755190755388) (lf 794697) (lf 794697)) (node (lf 136905775554793) (lf 8117450179329202356244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946329107) (lf 1008885487811330064) (lf 1946329107) (lf 1946329107)) (node (lf 35738221912093) (lf 9298167939321234718810) (lf 35738221912093) (lf 35738221912093)) (node (lf 942181) (lf 1062977070374420584) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 9003074050948594499626) (lf 2056415) (lf 2056415))) (node (node (lf 990878240020267148) (lf 7084369473998944649260) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047028807) (lf 1004413776973873164) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465800) (lf 1098953083654209544) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506473) (lf 1062977062656868412) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 129205167055019) (lf 1135007169977679926) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970954113218) (lf 1098983323848310826) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 111830139851395719213236274) (lf 9003074034455920082956) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1140973579) (lf 1117002671837872200) (lf 1140973579) (lf 1140973579)) (node (lf 2007225) (lf 1008916274136907848) (lf 2007225) (lf 2007225)) (node (lf 120410684874907) (lf 1044942878508122180) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 8707854076080038838292) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 8855211860285916020764) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 1004393985495842824) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 9002641686692668473352) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 9002893911361545863218) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 900814489111822380) (lf 1564827) (lf 1564827)) (node (lf 15638012041) (lf 1004396185324437524) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 8707854103567829532742) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1140924421) (lf 3285391) (lf 1140924421) (lf 1140924421)) (node (lf 1417357) (lf 9298059835337991585850) (lf 1417357) (lf 1417357)) (node (lf 7852499029) (lf 105015708975160) (lf 7852499029) (lf 7852499029)) (node (lf 13724936101522781798484) (lf 8560054943508725055508) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 18143082815497) (lf 1117024662070427760) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362543159) (lf 1008919572671791182) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057693) (lf 1044957722384859206) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 990883183661121574) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 9150422815860589019164) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 1004418174752014344) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 747672308961034248) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 1062950674377441336) (lf 3293443) (lf 3293443))) (node (node (lf 4362346513) (lf 9150593961442522431532) (lf 4362346513) (lf 4362346513)) (node (lf 1941707) (lf 945860935041040404) (lf 1941707) (lf 1941707)) (node (lf 139104396091565) (lf 747674507984289804) (lf 139104396091565) (lf 139104396091565)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 9150485876150976970798) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714439) (lf 122606687060006) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 7748461250260765179916) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 3416479) (lf 5033517067) (lf 5033517067)) (node (lf 12953428113) (lf 927847081992372288) (lf 12953428113) (lf 12953428113)) (node (lf 6510272597) (lf 107758515421244) (lf 6510272597) (lf 6510272597)) (node (lf 16577880247) (lf 9002839851673342902292) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570224147) (lf 7379562399781945344016) (lf 5570224147) (lf 5570224147)) (node (lf 138001260109995) (lf 1117024657037197396) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 1062964973599031378) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 9002839863767970807850) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 1080949679992766492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 1004400582834143244) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121098345) (lf 7748461248061741924360) (lf 8121098345) (lf 8121098345)) (node (lf 3424537) (lf 1044942872669356092) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122437) (lf 3539291) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 9150422830154240180278) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974417) (lf 882810541734133802) (lf 1974417) (lf 1974417)) (node (lf 17248952553) (lf 8707745985290935238668) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887652997286160605188) (lf 107214598209590) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12282388627) (lf 9150593972437638709312) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 134148203995196) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 7453376399873705295892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 8265105194513416765456) (lf 10537312389) (lf 10537312389)) (node (lf 11658630518499585654812) (lf 9298276029010826690656) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 106994141370981130044981282) (lf 1099008064269221996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 9002839868166017318962) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 7084387488397454164012) (lf 221199) (lf 221199)) (node (lf 4899512329) (lf 1004423672578670604) (lf 4899512329) (lf 4899512329)) (node (lf 7315742763) (lf 8117450172732132589576) (lf 7315742763) (lf 7315742763)) (node (lf 3260715) (lf 8117477227315245695044) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204810) (lf 9298167919530025418806) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8929206034056095482002) (lf 882810542271004722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 747678906030800916) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 123151745450019) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 8265105225299742343240) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1062957271447494724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 9003074038853966594068) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825377289) (lf 7084333436405832597532) (lf 3825377289) (lf 3825377289)) (node (lf 70922862567457) (lf 860288693024784392) (lf 70922862567457) (lf 70922862567457)) (node (lf 7852564549) (lf 6789068426640514777096) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 8707809056576439468082) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 9298059827641410191404) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 1004403881905946644) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930605) (lf 6272559594774731063308) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 9003056054142271029322) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899086345) (lf 3482023) (lf 4899086345) (lf 4899086345)) (node (lf 25841409253391) (lf 1116994970223018042) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433429) (lf 1004410481391730744) (lf 7852433429) (lf 7852433429)) (node (lf 16980549875) (lf 7231925398996240449556) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971768328) (lf 7379400270195359711248) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8120639543) (lf 8855419053356566134862) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441861148) (lf 1099000917913403462) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658288700) (lf 9002893904764476096550) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 8265006121918684200988) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 1044909887320743944) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 6567806576947399835656) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 7748515317645549535288) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 9298276000423524368428) (lf 12953329821) (lf 12953329821)) (node (lf 1941701) (lf 1004423673115541524) (lf 1941701) (lf 1941701)) (node (lf 16980484269) (lf 6789167508031340363788) (lf 16980484269) (lf 16980484269)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 100067236438150) (lf 963865983540953134) (lf 100067236438150) (lf 100067236438150)) (node (lf 1974479) (lf 1004413778718703654) (lf 1974479) (lf 1974479)) (node (lf 13577380161132323242088) (lf 9002839847275296391180) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 131954281660588) (lf 9298086860234290741312) (lf 131954281660588) (lf 131954281660588)) (node (lf 794711) (lf 122609103093820) (lf 794711) (lf 794711)) (node (lf 2039929) (lf 945837291111677972) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 9298023783451228373008) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 9150566962934502342742) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 1044956066809110620) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 1044928579018129450) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 8265123215508996046876) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 76972189777932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 9002839845076273135624) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 1044943972181000252) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1220741) (lf 3293533) (lf 1220741) (lf 1220741)) (node (lf 90068884532266470469812234) (lf 8265006136212335362102) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 909832139498405930) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 8707773006888699510796) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293082253) (lf 107215269298240) (lf 95118293082253) (lf 95118293082253)) (node (lf 133602945163411) (lf 927851480038883400) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 1004411581708681284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 8117477200926966628372) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 450583) (lf 9298167898639304491024) (lf 450583) (lf 450583)) (node (lf 1564735) (lf 107764958093380) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 6124949611188743929864) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 1044932977064640562) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 9150422824656682041388) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128106595147973) (lf 1062954524816015372) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 8560181037701221892104) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 8560235113882099269700) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723179) (lf 7379562422871689527354) (lf 59927477723179) (lf 59927477723179)) (node (lf 5704933397) (lf 990896933328093234) (lf 5704933397) (lf 5704933397)) (node (lf 16846315699) (lf 9002758786880050085908) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 136352529055828) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 8855446071655795523656) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 1099000917779185732) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 801731997163995174) (lf 16846250171) (lf 16846250171))) (node (node (lf 466977) (lf 819740899725983772) (lf 466977) (lf 466977)) (node (lf 11806492703664705568800) (lf 74773166522376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908965) (lf 7453151213295266594824) (lf 1908965) (lf 1908965)) (node (lf 17249018081) (lf 8707908135768241799218) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 1008900880974118956) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 122605479100436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590572) (lf 7231790286609372577804) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 9003056064037875679324) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900799099506311300) (lf 3539315) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 9298140900131284402234) (lf 11745452199) (lf 11745452199)) (node (lf 64327135043605) (lf 1004418177973239864) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 8117369114535909539860) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940489) (lf 7379472327789397770256) (lf 9731940489) (lf 9731940489)) (node (lf 991289) (lf 9298276019115222040654) (lf 991289) (lf 991289)) (node (lf 139103322218715) (lf 1004423676739420234) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 8707908129171172032550) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 7600959364060951412764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 1098983321566609416) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 8117333079141820743688) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 9002893914660080746552) (lf 3375377) (lf 3375377))) (node (node (lf 1008911880453062800) (lf 8264961095818015064110) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1941645) (lf 1062954525352886292) (lf 1941645) (lf 1941645)) (node (lf 7584211047) (lf 9002776796880513089548) (lf 7584211047) (lf 7584211047)) (lf 3260741))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 1876141) (lf 9297996778346138517550) (lf 1876141) (lf 1876141)) (node (lf 1062970471896088716) (lf 860280998456541222) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194343) (lf 7748434228663000907788) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 3342709) (lf 1006739467) (lf 1006739467)) (node (lf 16040452239) (lf 900825484228100160) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164807) (lf 1062954527768805432) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 7231952420594004721684) (lf 7986896983) (lf 7986896983))) (node (node (lf 1187977) (lf 9150368766067990708240) (lf 1187977) (lf 1187977)) (node (lf 136352328261814) (lf 1135024762163740756) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980386013) (lf 1062972121162809418) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 7453286339975785627690) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129505521685) (lf 9150485866255372320796) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630279) (lf 860278797688422412) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7231925392399170682888) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 9003002001051137835064) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 1409359877) (lf 1409359877)) (node (lf 3825524745) (lf 1135002771931168814) (lf 3825524745) (lf 3825524745)) (node (lf 16175079631) (lf 1062954526560845862) (lf 16175079631) (lf 16175079631)) (node (lf 132507192107241) (lf 1062926485121630220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944059559947) (lf 963877533110681628) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878470707) (lf 1116998268757901376) (lf 63225878470707) (lf 63225878470707)) (node (lf 696393) (lf 127556167467068) (lf 696393) (lf 696393)) (node (lf 8121131065) (lf 7305793440084505690132) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161436819) (lf 9298059812248247402512) (lf 14161436819) (lf 14161436819)) (node (lf 33539064438813) (lf 9150666042126304673878) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101304993) (lf 1099000919389798492) (lf 15101304993) (lf 15101304993)) (node (lf 2105535) (lf 8707773023381373927466) (lf 2105535) (lf 2105535))) (node (node (lf 8117288054694580748428) (lf 9150666010240467468316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4899528773) (lf 891789698409218060) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465828) (lf 990866690986704904) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490079) (lf 1044956066809086012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 102815948431499) (lf 963870381587464246) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020455122562727954) (lf 1044940128319766570) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 9003001976861882023948) (lf 7986896947) (lf 7986896947))) (node (node (lf 11610988677) (lf 109964249694280) (lf 11610988677) (lf 11610988677)) (node (lf 2007219) (lf 9298086864632337252424) (lf 2007219) (lf 2007219)) (node (lf 138003542139083) (lf 1004418178778546244) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 8560235087493820203028) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 7379472334386467536924) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 860268901815189512) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 7231754255613330292744) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 8117450195821876772914) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 8855301941074556616748) (lf 1826977) (lf 1826977)) (node (lf 15638012101) (lf 860278798225293332) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 8560280116893024223240) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 8707908145663846449220) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1140924423) (lf 3260781) (lf 1140924423) (lf 1140924423)) (node (lf 15906218155) (lf 7600959380553625829434) (lf 15906218155) (lf 15906218155)) (node (lf 46734814781461) (lf 1062972119552196658) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681444) (lf 7305676346494193844244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 1080987068958376032) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 9298276015816687157320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1004423676470984774) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 8707691956389057855526) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959644179) (lf 7379535384781250838556) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 1004411577682149384) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 9002677715489687502856) (lf 1876165) (lf 1876165)) (node (lf 3187075) (lf 909828284765143096) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 8265123224305089069100) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 1004411578487455764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639725) (lf 8707529812508821061644) (lf 139104127639725) (lf 139104127639725)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 9298023799943902789678) (lf 6912598055) (lf 6912598055)) (node (lf 12322920488879339945998) (lf 860288695038050342) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 9002812825677532119052) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 16174669997) (lf 8855337980866691924032) (lf 16174669997) (lf 16174669997)) (node (lf 1108007568553951382) (lf 1098979471933562936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130775) (lf 8117396136133673811988) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 7379535378184181071888) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 1080987063388209236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 1004423677276291154) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1139548161054703836) (lf 7231952432688632627242) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51131384569869) (lf 963856087936303132) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 765688908842614796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 7231952413996934955016) (lf 8121032807) (lf 8121032807)) (node (lf 3277077) (lf 891820483057057852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 1333122668064718856) (lf 7084387493895012302902) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1646737) (lf 860285396771553322) (lf 1646737) (lf 1646737)) (node (lf 16175177961) (lf 7748515293456293724172) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887652990688889487364) (lf 837765192699297838) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11289920813158002606098) (lf 8265123235300205346880) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 991329) (lf 129749620613180) (lf 991329) (lf 991329)) (node (lf 136905775456441) (lf 8560172037099036901396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704491029) (lf 1080943082922999824) (lf 5704491029) (lf 5704491029)) (node (lf 68723839311917) (lf 9298276025712291807322) (lf 68723839311917) (lf 68723839311917)) (node (lf 876647) (lf 1099005865245966440) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 828760191998033970) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489035404) (lf 8855256905078282829868) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4899528713) (lf 945860934504169484) (lf 4899528713) (lf 4899528713)) (node (lf 1117024664621449416) (lf 7305793433487435923464) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522857) (lf 1099005860212703292) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 837765199746654346) (lf 8265105215404137693238) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981902380672499858) (lf 1099000916034355242) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 6272640663966070390804) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 1008919579315667022) (lf 1140973575) (lf 1140973575)) (node (lf 16443187349) (lf 1080973869248577608) (lf 16443187349) (lf 16443187349)) (node (lf 138003407790235) (lf 1044942872669577284) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 9003001981259928535060) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 9150359765465805717532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 860280996443275272) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 6124985639985762959368) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 9002902918560800620594) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 8265042159511796252716) (lf 1826971) (lf 1826971)) (node (lf 1044945627757707400) (lf 860285395295158292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 9003056017858387312648) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326259) (lf 9003074066341757288518) (lf 3326259) (lf 3326259)))) (node (node (node (lf 73733) (lf 3375473) (lf 73733) (lf 73733)) (node (lf 1941677) (lf 963872580610719802) (lf 1941677) (lf 1941677)) (node (lf 6241820693) (lf 122607895019576) (lf 6241820693) (lf 6241820693)) (node (lf 13724936103172250566740) (lf 8707628896098669903892) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1224988445433233416) (lf 1135043458626453624) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362543159) (lf 1080977167783460942) (lf 4362543159) (lf 4362543159)) (node (lf 68725718556701) (lf 1062958370959122502) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 1044926379994873894) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 9297996768450533867548) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 990866691188293640) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 7231871349203642138632) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 1098979471933276216) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 9298167914032467279916) (lf 6509830161) (lf 6509830161)) (node (lf 1663117) (lf 945837291984273428) (lf 1663117) (lf 1663117)) (node (lf 16980484325) (lf 7231871351402665394188) (lf 16980484325) (lf 16980484325)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 927837186387722286) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 882810541465698342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 8117396131735627300876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 16174817453) (lf 8043708263219759530048) (lf 16174817453) (lf 16174817453)) (node (lf 712789) (lf 122608700391484) (lf 712789) (lf 712789)) (node (lf 16577781975) (lf 882786895388966932) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 864770298930003984) (lf 3422773267) (lf 3422773267)) (node (lf 138001260044443) (lf 1135039055815114836) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 1062972121699680338) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 882798990016872490) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 1116978477548601372) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 860288693293219852) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161865) (lf 8117396129536604045320) (lf 7584161865) (lf 7584161865)) (node (lf 3375389) (lf 1062957271447273532) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3178845) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 9297996782744185028662) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079625) (lf 882798991828877354) (lf 16175079625) (lf 16175079625)) (node (lf 17248952553) (lf 9002893890470824935436) (lf 17248952553) (lf 17248952553))) (node (node (lf 95118293049483) (lf 1116999922186387510) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 9298167925027583557696) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 134155384815676) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 8560181044298291658772) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85771907383428) (lf 8265123208911926280208) (lf 85771907383428) (lf 85771907383428)) (node (lf 11658900736126696767532) (lf 9298276037806919712880) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1892581) (lf 1099008059235991647) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 882803388063383602) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 7379535393577343860780) (lf 778267) (lf 778267)) (node (lf 57729259970569) (lf 1044940126306500620) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 8560172030501967134728) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 8707773037675025088580) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3260771) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422538) (lf 9150666024534118629430) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241820755) (lf 1004410480989077554) (lf 6241820755) (lf 6241820755)) (node (lf 16577880275) (lf 7231871355800711905300) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 123151745450051) (lf 5301723143) (lf 5301723143)) (node (lf 31339772796967) (lf 9150548940839411433544) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1062972120760156228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 6789167522324991524902) (lf 16846315739) (lf 16846315739))) (node (node (lf 172041) (lf 783712102706954268) (lf 172041) (lf 172041)) (node (lf 11806208975238779568160) (lf 1004403881100640264) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 666607515668217864) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 8560280139982768406578) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564815) (lf 927836086876094508) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 81368088805396) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 6567707499954620760076) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 9003074068540780544074) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598025) (lf 3506545) (lf 598025) (lf 598025)) (node (lf 61026049810471) (lf 1135009369000935482) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045637) (lf 1004411580903374904) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 7305712375291212873748) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956877) (lf 702640712344371216) (lf 9731956877) (lf 9731956877)) (node (lf 8120639543) (lf 8855446074954330406990) (lf 8120639543) (lf 8120639543)) (node (lf 12839492372788973043740) (lf 945866978798223434) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672121417788) (lf 9002920926362240368678) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 8855301932278463594524) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1044957718224109576) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 6789167505832317108232) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 8117450199120411656248) (lf 3260685) (lf 3260685))) (node (node (lf 15100813469) (lf 6863008546213539004462) (lf 15100813469) (lf 15100813469)) (node (lf 1613965) (lf 1044940126843371540) (lf 1613965) (lf 1613965)) (node (lf 9298240007368016167084) (lf 7231889365801174908940) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 126456052433063) (lf 981880382318870574) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695889) (lf 1004418176765280294) (lf 1695889) (lf 1695889)) (node (lf 1657386792662171752) (lf 882782497342455820) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 131953073684624) (lf 963875879145603136) (lf 131953073684624) (lf 131953073684624)) (node (lf 712777) (lf 115455096930364) (lf 712777) (lf 712777)) (node (lf 66528440393833) (lf 990873288056471572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 900799095949033488) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 9298140915524447191126) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827031) (lf 1044957723861254236) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 1098971775351881770) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 9298140883638609985564) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 122604942229516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 882780298319200264) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522845) (lf 1098987168514752572) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 9150449851752004452406) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618214931) (lf 1004418177033715754) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255348851) (lf 9002920912068589207564) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537279629) (lf 981891934036115520) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376620322962) (lf 8043708267617806041160) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357895706) (lf 909834889686761540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 8560199058696801173524) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 712727) (lf 9298275985030361579536) (lf 712727) (lf 712727)) (node (lf 532543) (lf 127558314950719) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 6272523563778688778248) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 1062947375842558002) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 7379562415175108132908) (lf 1319067) (lf 1319067)) (node (lf 110514274869385) (lf 1062926485121916940) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 9002920909869565952008) (lf 15906726059) (lf 15906726059)) (node (lf 3440943) (lf 9002956971651933814852) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 864793388674187322) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 1004423675128807474) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 6567806583544469602324) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 1008923977362178134) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 9150593976835685220424) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 909835982755938374) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 7231925408891845099558) (lf 16846119099) (lf 16846119099))) (node (node (lf 466953) (lf 8264961085922410414108) (lf 466953) (lf 466953)) (node (lf 12953526433) (lf 882810539452432392) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 7748299118475156291592) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 9003056040948131495986) (lf 17249018049) (lf 17249018049))) (node (node (lf 270365) (lf 1080958476085788716) (lf 270365) (lf 270365)) (node (lf 14698537163) (lf 882810540257738772) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314358828) (lf 7453151215494289850380) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522875) (lf 9003074078436385194076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109960357789828) (lf 3178869) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745452175) (lf 9150593969139103825978) (lf 11745452175) (lf 11745452175)) (node (lf 1761367) (lf 990893079467360312) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 8560090972305744085012) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731940489) (lf 774698306382430224) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 981902372551442516) (lf 12953526455) (lf 12953526455)) (node (lf 123709890977949) (lf 1044946177043005514) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719085) (lf 9003056034351061729318) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 900805693018800156) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 1098953083654496264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 8560054936911655288840) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 8707809059874974351416) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 9297978763947629002798) (lf 319523) (lf 319523)) (node (lf 15906611397) (lf 1062930883168428052) (lf 15906611397) (lf 15906611397)) (node (lf 7584211023) (lf 6789203536828359393292) (lf 7584211023) (lf 7584211023)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p29295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc461a08310897b145425e44118a3210421ebc36b07ad0f6e1b583da87ab0dac1ea444786da111a7f2c4731fc9439e1a490e6870b0dbc1c24365868e0d92862c349218943561ba90d4a1eb07bc84450578ea2415a851c5b7214541fe32f907ea0570d9c815504b80ae412a828c36920a1406e1a4901a85130d3414444178a42105a268c51d09a10f9e1b983e685c70d2c17142e786960b9a174c34b05d111361ba844c86370d2418d431986920c6222ac37508a9113e1ba844e87430dc41d044938a3e124a248c51f0921123e28f848e85c30d2c17042e586960b921d1c37107450e7e1b8839e87370dc41cd439d86e20e72229c37508a5122e28f848a891b147c24645298a3614a226cc51d09b1135628e84d489a7147426944d78a3a135a86dc37121e943362b090daa0630dd486650278a3e409a445c34b20611e564458794a20f3fbc1118579079d1e8e3d181bc9de73bcc72e84731de94416017837ea20704c484b837e8f57222c3d547d391161f4a880c241063143fe0b781a4a1fb19ac87dc37f1df31ffc4424e599cb23be204dc27f0136094a87cc791110943de02a8061079d43d603085830745038e07280e300410dfe1b3837ea1e7005429e8208a1e3116c23a84711d5528e617c82f3147111461ba84509de711d42388e569cb343c472c847d1de543c623484651cad43be01a90cf0a6e0822876c5792016003c11150eb83c60c8c874c16303253ef623e84691f791e7e3fa879ea1cf1b5418d4385806e0e12303c27d04c6088400b824e8c0b181c3028548a1c736a46a581891ac535268718d49031a063c69d4d499ac206246a450e58af2169a871cd571a8a062c6d350e18ac209bc10450958ace42524bcceb308ba3efa228c65f08a1253e4de897912da0c844a750df82da02dc0d250dd8a3e1a5c1cb84909df3397477c84671de911460938450924b01c44924a63879e104c1d149bd94c6272419189bca1b700ec1388208a1b301c449d431d86920c7286bc03500aa01e23dcc7e70f7128fe17c82f3147d435609084528037005400d8078a1a700cc09b90d1803201e2125c2bf0042092c0bb831ea19f015411150cd8a3a147c22650cb8b0215f439d50c984820c6a157c203055d298e193832d14c5431e1ba812108a1431636a831ca18716d4100825d208d0d963ac8364a1830dd422850bf806601fa80bc579043d1eee80b87baa17b034413d431f86920c7a85dc5c90142095211cc201011608e285cc60f0c1615221bdc36706f542de100808b0479427e12f909ea16b12c456a50b38942127424f8adea163057c0ab8dd8a15f0edc2a7837ea15b40543b950ab9aee055c73050a98e521c7c35f50a78e821bd2852c02d2141428e1008095047942862a98380a13f154c2da83670402022c016823d0f620e023ffc8410ffd1e464208790a13b18dc315873aa1370bf4335509986ce062c8159053212f20043c9c7e70f25425602082089b8337046e584651b69424e29f85410dc13fbe2c18feea1230d1c3b181fb06c9423e3ac870ca11b18041a280d104f1422e3a28358a113144c3a68524a023154480850878f8e1e2a842d06b0ea61cea841c6af0d6a1cea840c09504751f1e44687c6a0ff049c22a5057867e415a83ec02906f90af60108ff1057a0b9283dc55d20f309a482d5077867e1d3482c906320eb1fa4839c89d0f7541c64228799912a1e6282ac68520a941be311906da02e206a835c6d10d9e1522834c5c10c25419e1a38364a0cb180431150638c02083413d50618a2607c482b85250fe2212e426884aa0bf157482ec26d20b700ec104505986860bb482bc1f106b941561a1820d0c0209ec0dc82d8835f14741a486df0e7506b60d681bf035d411e29a90470bb9414e23e810f026141462b8804f07211b0607f83cd00f91af636087210d79413e37585dca09b1d9c3fb504b8a7a14dc1e1839ea09314d4823c863111a2142822c6eb08f619b2821c5b30bb141060bf8130a07f16d412f85d8a07b00d481dc10700f140e607f8078a06f0df481ac5dd20671fec432c88910c940b6376866c8f6340b43d8476b8ed6220c33650318d360534172502f820e01f2407c80f205b22343fb502b8aaa00bc23e8380a05311a40888130a04f1a6c0a6848ea04b1bd40798893112a1dfa3c7c86d0f1d408e407888d0ee5408635686b10e75177e0c580b48107026406540818106003c04042db8af20b6c2edc05d044514ae2ef852b0bb5407e2d985dca03b3a941668e84a0371b7418d411f813209f4129411d823e04740ed47118a42184420b470f8e1e1c7c388485f84ba217a405c84110153ff67fe87b0a0331c74311889b202f22744374803911a203a3b3c7671005403600280032019405644687b090bf001400085b50475208e3b588228ed31da442f5013824204da808c6ed0bb9403e00e8136a01b0c2c32182b08f971dac3e548058ed22012805c55d041140261b78384a00f0f042d450058ede1eda801c36f078e0e12800c5dd1fff203c7fec88d10c53fee3a08622902f18e42d4476f8ede205a7fcc7c90f6722243d94ff781ea3fd6424878390ea1e0a7f9c147029600827f8c149028a00827f7c06104450d6e19f835a9fdb07040e481aa9fd7153435286649fd3070c0e581aa9fcf1c9c38f816f06393f9622c846b1d893f8e1b3847306f5) (ReplayFast.packedGroup 6 0x47ce8b980b2a3e3022c05951ef861616d485b51ed8132093a8f2c3b10ada01241c843cb879647928f5c6430cd547a6083829aa3cf18e414e51e58ab60e128f1c34d068e041c31c82a0a3c30d2c1a680550439477e1a086c910ad1f463e887e8a2831d3c0f69140a3bb1fcc38e465d8896124a32cc65d0cb1476e36486f68f4b03643d240dd817e07cc0d540db81b6037401051d98eba473a8ebd12d06b947560b191d38d920c3a8e8c74309be14928e7c1f70a51462e0f7918a8fb71f4c3ed51cd9fe2008415a82e4a39717fc31051c99b36055c74951c789ce139458951c585ee04f434282d8a387470c7c486a71fc1470e35186ab1f1942d625084a9160142ce85990b5164547064f684b1139d46f625691bca23f165488f51bf829a124a8dec49d095e2b5a091c1250246076a8ddc3c9006e01fa8dcc4ad236f1294568517d869205bc0ed516f82de0c7a8b1c17107c6135a366c5bf04a505a636681688b5f15541bc87fd0ff6216c43286650a6218f431f85dd10ae45f22d6c5ad0a6e16ba8afc60101a21e5c3cd90730f0621cc8af4ff583c21d34275916e81e3458c7fa80f0a36b090418f51b383ca458a8d8c6c70ded46a68d48192a34f0534248510981a6034450d508d8e864422269c37506e6134a11ac235211a469c18851af82de06a28d6c3e502f2135a8c1c5ff0efa1e1440d887723051a263d0881e8287050c344907ca22f445c07951ab897e06528d4c79d0fb9469e3ec87bc8f3f1e7c0c951a5808e15bc84c51a38072020a8d0c4bf0de91dbe208840f0ada1dbc1ed519f815e46763bd8800a3371db43db51998dba092418f5197806642840105195a14201e28c9c53904a546460f3918f80e203ca8c6c79d0fe1462e06980f0a313015401051878aba16aa8acc16322b11eee30090630f7618828c2c16b02da00828acc32b22b1460e20883ad0c4546060b881aaa2ff194c863517d90de18828bdc7ab046145e62cb8075221d45de39087290e1945d62ee91738ef621aa8b8c0c90bea06b4168870ea2df458487a516d8d261cea3d2c603081d196632c873a84f3180c13c476f8ede1e928b5c02d016545a6068860120c144f6198913ca2cf141c29451658e620a228b1c4ed0e8614928b0c84910e61e0c421907301a218048afd065111e08ac079515d8bea1b543ab85070e19456e0b191598d920c428abc5bf04a145562b19008a2a71d141ad91518dee21b43f5514f82560582864c1f121914536839877ca29709142e551499fe20b9a8a3c0d9082141c62769070a28b1b7c26c507183ca02ac87a9071109206d43c180f0a25717fc895514381a245061ad912d01e11e7e3cc87a2897f1e7c44c416982d212fa884d1090a4944fe2bc8220a27b1d141ad513b8bfe103a89cc07501e544de2c183a0a0e30794838513587be44ce0bd86df09ad1c4e09781928c4b1cc4248461f8c4a1c4c30f513183c644be3a7835aa25b1e143f85071a1ea41c40ca50c98ea24322895c0d3081d44a64398622a24f0de477c866ea24b1fcc43c512385f20d5a890c597223f17fc311511d8a4a446e4258876a2334164079511790361df288ac1070101444e2cb9064a223180c13d47af8f5e21e2887c0f3221b4164311510b8d8e12f2884c6f710da2112880d0f51fea03ca864c35b0fe2212c29250bd8ffe1e92857c7b90f4d4286028805303b542663b687a4a117014c17050818aae169a7fbcff721e941f60de8858a0c303c431090598f0e21e282ac0310196414e00b8078a09f155487e50458aae439281bc39509213f8e06980f294c71bd42a886f6947f0dcc53142bd86960af24bcc367206d0bd617a9054914343c44bc45df8056177a44fc551208922762a8904e91370cfc830489586924402449c029215d223e1a290bc911b0d34864488985fa28fa441c33f211521f61b390a090f70d9c83e4875805e4262426c5b7210121063a89058906700bc82946c180621b02155c20305550d7619f835c84f30d1413c423d840208f211fc201047d08ee100823a87bb0dac1ee45258a2614921c5c36907150e461b4839085b30d0c16c427b868a09ea1ecc36b07b10ac610182b0855b080c1564359867e0d621abc33f06ad0df61b3837c8feb00bc7f1437986ce0de21c0c367070111161b68444871b0da41c6438f86d20e3a1c9c3690725110e1b68442897f145425f440f8a32103a3d0c7f50f411fce3fa87f28fbf1fd43ef47d58fea1f523e2c7f50f891ebe3fa87ae8f0f1fd43c341bd909a06f208dc84d02351e76426879c903b213440e47e7909a20ca3c2c84d0f0900363f3800c8fcb1f9c3f2477b8fce1dea3e7c7e70f9d1db6420876c907b210441e477990821de2439c87510e51f0643a87c090db225444947d9912a1f6242bc89d10ad1dc644e8770905b2274416481b913a206a3ebc89d0fad1f4644e87d090b721b4441483b90da20ea415c86d10551f8e43687e29073222441c48139112204a3bac8890ee9209e44788268f5322343d44765911a1d92410c88d10411c76450871c90b3227c38e485791361c72326c87d0c99215643d864c8a6b215c29a485390aa14d2428c8530a691ea642885348f4f216c29a47a590b214d20dec7a703791e863d481bc8f131e940de47718f4206f208dc789023500363b8800c8edb1db400647658eca0032187c341061d)) (q (ReplayFast.packedGroup 6 0x417c6974b51858e33625a3c7ff20552ce62da85d894d70e0481985d894d316d42ee832b214526d623486412059084612b81ff06920d2c1a389ad136a084411b87a894cf1a943354a3180ae01ea4a1c2651285280e23383808f1f0d341a382a08ed316d444e4299896e0f6a138c5b50b66311c9068cfe84af405c3c782991672095c5db91e1004a2dca12bc78f23c20a6459c8257004e00945c082cb045a2e5a12bc29916721da41bb82710f1e2d040158b472422095c1688b510b6a2df4321920b04b22d6c1858bc68b5f159c82e427185321e3c8f082710b5e0fd43b4c769005200945d0476996be00b45a045af977a00945bc427187ee1e3c8f082a700522de4138920a854f433466942998b5e1e3c905829904da095e1a4834d0f1e0d2c10f853f043a005c12b8c35241609bc1a4834d0f1e0d2c10f853f043a005c12b8c33171a4844617820323f630ec1b49017188e09642b4872f0e4e07140e68c490a960fcc1f48c410e1a06ac61e818f0de216cc4b78963054e411a14cc78f23c247ec14c876914062d7c1d88cb894071e3c1d2834d0696087c29b821d001e4022420d1ef0f6e1de48f8429984021e3c9058259069a0d2c10f8569043a010c007921123f61da459c90e114d6185414c8431085a10746298841061632b464c8b9b0a9616d41b4808b0bb22f3c431484186920d2c1a68347121e29745188a0314d2299c301888f20ea2102629c72f0e4e07140e68c5294d71e3c908872f0e4e07140e6834d068e0a84074842f083e10cc5358ce918a731545c98c5318ca0fcc38681ab18ba063c378898899d308041a6878f0696087c2b4821d008647ec1858cad19322e6c2a585b506d2022c9078773179f1d9415487a894d70d241a5834d068e29745188a0314d229ac53380d920ed2ce63c7826d24151da63c7920b202e333490c878f2422405c630920b04b20d341a5821d001e43846948ca723de1edc3bc83f323e2063c68d45afa02e1e3c8fd837723c216bc6748b730756485c905887b23da484412c826f04da1fdc6238c611a52329c5db901523dd16be3c791e123f60d241a5834d068e153c90d837d10021dec10e821f001e005c29b853f04ae482c870905d04b21da430a82a101d2488c9078bbd0c2e18645a0822d0f1e482c1a6834b043e14dc82e837d10021dec12c83470c2a0a84074920f1736087400790e1177a2f3c34e8b9716721e3c9058259067a0b2c1668b81178211f437685aea447153c1be88010ef62e345a78c33016a08b40c48c3105962f223b4c78f241609641a6834b043a003c8708349043e14fc00b82570a9e47ec8f0921b06fa1fec4328769169e3124619822d0a5630c437682cd18991da61a6878f0696087c2b491fb23c2486c2a7837d0ff21da42cd869d05fa2f3e3c7920b04b20d341a5821f0a6e417410e800f21c248441be87f7202a488c9128bcf0596314463691ef190d2f3e5fe8bd923de2f3a912cb8105962e5a911c2010f1e482c12c834d06960874021921106fa20043bd83672446043c006808b172e0d2c1a38306a4472e4c629818923e1488632990c0a43f0c2c61a4cbf8116023461a920d197d48762db90af2145482e1a5834d2415486e1d483b716c5482e905834b069a08740078208a43309b45db51ed84c60d241a5834d04a247b41275217a42e33342aa8d2f059a485c66685551a5e47846418b7305a205545fb5217a3c2153c2a68cd916be0b441668bdf02aa31c290ac1190ec9484e42d866aa4230d241a5834d043a006415f8541043d483e04580aea41b0d241a685c90142095a905c537043d48262da87a8a02f405c3c7520786960d1c44452058b6e0f62901c4af163547f62a691fca403111441188089657127459551ff8a3203640de51fd8c86305a8fdc34b069a160c0308224a02f0d2c1a69016a3db14fc00b8224a31b46340c9515789022c12614c56d0715309e04a85b707b5309604680b294ef0c8c1988a76870b158c1e48384982f1a8c23a866a9827194c33f4c0f86920d2c605c1270cbe0afa603c63105392f1e0008003047a3fe41584b8790de188a38ec7c50e391e3e8fd878e9363159410449598dda27d24a2c0fd0535250e1a4834d23d92506128824f0a720044104478f970e1e3c6078959069207140e6834b068e304c60389b105a22f1c0d281891282250c4a282f1064a253c33c8950936325645c38c13180e1e3c60781c5039a0d2c1a389b1178e06940c4894105da25124d8cc2912b22e1c603878f181e1c9c39a803d1816309435c86a51361302e4ac900a980f098412d8c0693630d2c1a389c905de26c23c7c959059a0b041658c131852302c5e391fb170e1e3c84a8c168f1f0624321810f06ce11f4419878b0f1e1f1c3fe82b1214a0c2c603cc2722ae301a8fdc959069a0d1c8fcc1030535455e1a4834d22ad2566103905d12b147de321810f05e60abc3e3887f213525668fb8bc7170e081439783490e4e07140e690e104c6309c60981a5180e06248fc8959181e0b341608c290e12302c376830b12dd47e66098c270e5e0d24393834712ca0c2c60582c718521c24376897a92b30bb4609872f06921c9c1a5895906160c946058963058e1c228fbc2050e5e0d24393834b068e0b4416582c51852303c6058c1321c2098c6138709180e1bb41858a3705da29928fac2f31481) (ReplayFast.packedGroup 6 0x346e28f83bb22ae3382344c689081d334628f85210ade15b460c90db197932a68188cc697f714745854b81814a00f48708406893712dc584849b15fd236e28f8521185a436c67a43d393220f4c011802d004a332c21fcb710ace2fea1e9cd272062343c320804b1a06153467e808d06d61c9428f87330a3a0f4c69185b30d6e116c3518b051616236c21f84810f4e334400643d387a60fd466543d39a3640c468786411a06153467e808d06d611941c087f710421ea41e98b811a250f4e8188d0f06d6147c2908ca907a62ba268dc2031a270b1462f4d038a3e14842b7856d19db308c86d8ce699a33214673499185a22642654c43f0eca32142408ce6990b010c28f852121b60e7461183c3008e2dc25bbc5bf0bed26465e480a5038e073c28e8bf517d6069c5f884b716ee115c4c84b7796ee2fd25ddc6f117b92dde0c78bdc967f47c48ce887c809732a45bb8cd100962f24689872d0e4a071c0e7851d07e60fdc1fa8d1f177606ac696870d244a2cfa631cc630a36147c413c8271609318e28d851f105d2cfe0258bc91a26115c5bb8cd10a3e147457f84b7167d2fee1e4900896ef012c5bb91e105a22fea5bbc04b059a075439281c70e6632145bb82e520ce28ee17982f914752dde163804a871f013c2b8838e9657146c28f8b1d9592127456640d78c8243e4814404b81ae012c1fb8cd0904f127458840d7809633444138bbb01ae2c745958b3f87d2340a595cb2b07e6347a595c08d245e33b41b4803706de147c28e84b71a2641fc8188c6317f6080c087802b031604c43c5878d0eca1dd402180ad01d201e206bc0d71a06012c1f48cd081af2ddc06b8d1f163a055c25b921881af012c06b48279a66209c23a8bfa906b204c1ec48279a6640c422d8d12809734cc918804b005e2fec6998555242e0de43fe885b104e3214353866b0c860b14631404b8a36147c025882f895e42d2025cd33009619042aa83810fbf484c3fe404ba45a34cc2aa83810ffa216c3fb87c710022cfc28f85110a3a344c1ba907f18c648ac32187930aaa0d9c419810f0cda19ac0ef81651a360ac415784e7097a0cac09e882f106a1f4c3ef87a1238a012c8ad4b1d8e4a146c28f87330a3a1adc9018b2b1639480e28d851f0a3a1284901522d8a3e14749168afea46b14e412a5233808e1d92918c47d08ca486690c8bfaa45f147c290922e8ed71dac3fe5217a42e0e9c676522f80ae0efc1ce522d8a36147458487250e661adc24d8b0aa45740c45fd476984be1da2914c54508a9489e28d851d13322c342708b12a44b1bc40c78999087a267a2e4c51d0a42028605085c907cd488e371850ea437005c0655219a062344a90bc51f0a420e941da839d00ae2dda06bc3f319a1035606a80d70ec9484677c8380a26f147c28e9136a41b147c28e852107360e7429f801707cd43e687c866c84f3036413c520b87fa1c328fdc1e52237446c29251ed8a3e147426f84e915fd2c7e28f851d160e137458f4827805e0b2c5fd47f9904e1fe28f0c47d08ce34cc5e48d12a37f41dc1ae51298e9a43d488dd11b0c4541de89487ee968b2d145dd50318a3e14748df4bc98ca640c25a2cb9f20ee153c5a28bc9173146fe090844e97930b2c16682c1170a2f145ca802f08fa190c087837f0fee20043fe87c70f262f2289bc37520fd2d161168b45216f00d487050879752436c5c550778a3e14841d283b707522d145d4907580ae0e72285c7570a16473a816c999202f137c4c850018dbe05ec18f4d358b6629ae2a98a6a9a37192436482b09a2b018489b4d118eb61afa67fd0870561305e2a68c1699d322143364cb98612095214cc08d053132361588ff9187931ee298844698cb15dc1cf4c5d84fa1b32629c40907b1312604680ae87b302341ec4c418ada0ec4024838e87b316cc1ec49b5936a06244428791205130f62da825f216d30be36a8708981f0e9c1be4c078e521c845fec67d0e112fb634d91be979f02342d9900107b1091e123817706312f2642d8bc7856220cc195866c9683478c5a04bafa27a1dc43f44b818232192c2234b5180160ac25a3c5b50bb929f653e8a8109c225ba52fc85b10cd26ce15887cf0f4d023e3a5835c809707fc047804b0019253e29c89458a8a19fa4a1c32b14bd0a9e3b2878a84230a9c1628b51181e0b044a2821118e22f4c63d894f18d908464a282c1054e0b1c1628b51181e095c0ff8211174233145ef8c9312860db432089b5186a21fc2da87a90ade417c666421184ae07fc1b3821117da2e045ec864108ca250c3768bc90cda16d443f87a920be15bc5fb421186ce1c9c2e6872f0e120d2c39a89bd168e19045e3894320be1ae46238ca704ba1bb44da826d175e21fc4fa821105e226ca5e3cb9b129f253c4da4baf86960d341a38a0f05de27fa5a3cd1120be2eba4dec22904ad253e5a38884928b0b0416382c5069a0d1c6018bc1191a09b40aa894516f90a9e16382a71782433469a42a7858a2d4460783490e4e1cd41a38663054e253c5fe8bbd1a2a00bc23e81110c820b046438cad20be09b435c89bd1a51253e16290cd129e0b045cb494f838a07345cd81a504de0bac33183490e4e1cd41a38bc7176e1ae4352894e978f0d341a38c06937b1a944de866b21f204c2153c2a717412d465a8854d0aaa333482f8ba096a32d442a782c71782))) (q (q (ReplayFast.packedGroup 6 0x436c6714b0b8a3e14845b390db16992ac6095811e9507147c2908c7721b6304253ec51f0a42421a4a8c09904a5100e28f852120e9047e08f83fb023e00145c282cb0805199635186648807012c0ea87250e662e6420182e717160b4435c8bc50d4a0b445e290311762116c52582d712a1100e5cc804b0e4a147c399852121b62ea416886b90805299e0f78ff688070b445e286a520622ec428f83f3174a11948ab43d38402152c904411f8e5a1c941e9870d08060f4c08f82d114ce34e45858d2694cf299c37586ef1961299e69189f58dda329208fc40307a6001402587250e66299c16882cb0d7229f45da8d231a4e320435289f51506417429c811f188a09746524a839902075439982e71846296c16b8d1294fb1c9439982d105961ae4025851b14fa2a0c8188ab1165e34b459a84dd16312cbe25b804b165e0fbc6854b2f8d4a118458c4ab198fa0fbc25b8c789507071c165872520ce0b4428e8b2f156240c469682fb192211845864a7d8a36071c0e7851d178a2e640d586a5166a2cbc27089a894cf1cb428d81c7039e14741368263176a0c7c5c881ab173e29f41858951858a2e523efcd07096e345a201cbf507a630045338c050dd61cb43928707000a2e1401d840317ea30040028b85038e073c0d48bdd0fbe09745e6810301051f7e28d851d0fbe2542533c005170a00ec2b28209080700141368b8487a700141e990cd17090f4e2b0803d07a609ac10443d387a62a0c5a281cf0e5a0c7c02587250e660b4416282cb0d721c2c2018b91173e2f145ca8a6717312d162018bb49507073c396831f00961c943998c391996325c16882c50596337435c870b18ae31d4533c6ef06161a9454143d3a19a2d12002c00507da0f4a4f4c25b1323063c05943d3800a012c5338b6b13d217245e6854b07e22f8c016899107a60df24f4c04b14ce2dac00285c9179a2fd44f485b504be152c01689911775313e375846d16312eee5dd8978987f139c5fdc4ed16112dae533800507d62daa1e9c5b504be022c01683d296d70fa4025854b0b922dac5fd8c4518720d9c8188c3f08be42943fe885b189e19046254c4f8b920b446274c4b8dd619925fdc3e9009640c45fd8c4b05a23372625c04b07d240c45fd8c6f0a96312c63382d11a32192c1628c6a98df012c2b7856d05a2236a633c02d06ce16d412f820110a61ea482387750fee47c427790a498970b446934bfb8b6a08042a58bfb06ce2f9c6818d0f08ca190485e90a497f716d412f82010a96331c6688bfb19952dae1f48b6a97f70db43758641208d2dae02586a316d52f9e1b384770ed240cc8524b6b80961aac5b582cb19012dae02585c905a2152c66e8c4f005a0ecc12f85b512f22c2e3788cb694cf012c6008a670a9a0b4469c4a67800a172460080a514ce00b45b54a678096001460085c916160294533837d16d7335c1f88d2318961cb4392851b038e073c28e82d11a721c1c162831f196206ac633830b0dde29f2533cc012062345c3fe885b16d60fc469182d1059634e4645864108c2299a5b5cc0119ae40c468b8b0b05a234e43208465059643f43528c8a96170e9490683ad19e127a61f48be293232c2c1d48be692b320043bd920e8fbf27bc27089e88e6f0e048ce80b287a7146c28e873683b30edc43d400587a6264469987df000a012c637854b20620fcc0ec82d117f625643fe8cf91a16216c165864108ca31e47f586ed193925661e989911a661f7c63785b3011a40c41f981d9000a012c2a5851b0a3a2fec39bc8010ff61dec43280b30bba05fc91141d98096152c39687250e66330c6688cc706d60b4466e864103b20b2c63a86b90d4a1c244ac8c9683b3098c64b8c390dda430a002c0a5004600b40128005198607645b54005805a31bc2d98007000a012c2a5903107e6334466382d119ba190482386ed192d07662b3836f20621cdc39681d90e4a146c0e787330a3a48bc1689095058a098c38486610146172c2878549026646242c24c6f85960b4439287330d72322c0ea8725038e1ccc162906705ca22223efcd33132240c439287330fbe345c16882cb1a721ae422d8c628fbf0f4c1f982610096152c4c88d33205240c416882cb192e328465b8c6f17f6190423286a50fbd456e4cb80ab126140a681490b584b24252814c02d19ae098464b4d3387f20f4a696cd190d4a31f268fc5bf04a9346e01e90e097f7012c5f5c3b306f92e068ce837c93230f4c5f5899107e62f8c016804b0a9e0ea41be83f9180202343fd88650a3614745c0817f0a1e1b8c5fd4b8187f230045f1802d0096153c1d4837d10021dec5c080b293230f4c4c883d317d62f9c02580a50a36071c0e7851d0a9e00b4585837d07f2300468d86e3034a143a68dc7fb10ca153c5fdd01f170309845ee4b0b8a3e14841d283b7073a015c5a5499187e62f8a1e9c0a5038e073c4c883d317ea069c5c0449b89362c2a5c0cc0500961c9428d87330d6e1a8c2368bfb09372c44270899687a726441e98b811a36126c81887250e66147435b8d1f096e115c5854d1f8e5a1c9428d851d1a3211b45858b1109be2c641fa870689370f4c4c88b811a3640c428d851f0a3a347c68c84570935347e351804a9a37012c6858d1f0d46346a68fc7250e661ada68dcd0b206233e4230804b206233e468d8ad107720eb45b5922f19c1) (ReplayFast.packedGroup 6 0x23cc195890ca4a343742a448f1864a0cc4478524f83d2077c479524d8bea423a925c5f10a9148de093845289fb13f43835231856648dc18e4393809e0e4a658ccb1246212c42548acca4930acc123524792ea29841958ab6a48b0c944b34b27964e12bc2508b20a487490c1d983b91b3d490e7ca83b51b51490625484a115912c1624f84b1094e2c12565c4e109d62b2a91fcc1d216546f62bd839aa16746f485951c7a3de471a91ec1df12e948ee3428a4ea473170c129523783920b92918ccb11622129c56f522f895e12a4551522d950e04bc4b8522b8076020a912c5730b51488e2a085450c25330e0b18cc2a43b0b9417181490441455690e915513d94876254915513b9486e2dc85f6a4331cac3918708a42f15cc2d3520d89de1836637832b02c646a2304c60d0c1125364a6833113e548261668708a40700e409b51ff891e122c0a5839ea3df0dd41b8848aa3db0dd432f8548a3c30adc17251d5895a27728e3cff30921471628084d6a33b12448ce848a897f12fc0c947a38fb21e8a8dcc331129546c60b8850309ad46ae3c287dca34f0acc445414d829a0ba2571d1a715c6129c58a51a7896212a456740e183e603828cec14708a5462626b84d102ea43028b1c7d305b1455e24e8b02a2ab129425789e0a2871bc43768f868dcb1b9442b43938ae20e4a89ec17b02e6114a894c14d05cd01ee00c807a9107078c1988882a247048c22950fd82ca46ac8d84bfd8e561c8c5fe4b279662127459350c39f12366c1db8f7aa0ff41fc58a84a51661429655a84a5154d421e03082208fa31d2c0f487d0a0ff12bc2548b0ea0eb12bc57150719d5e2eec76950638d0a04f483e5039801e486a3e8d1c50fa20d62816c01d019540a61158e5a9fef048c22a40b5a41e42b465c40b1816a00040584feb878a015c6324ecb879a020269cc42f13a90a9e15381309a6707cc0d24d2d805e11f468bc643209d344e321810f0561341e098800b0165340e08782ae983f005c129484186d648722a3c26110810af62a382bc92f3154c4bc44638d26307a06bc46301ad27a604589e8989715446254a03805e280a5f5c02d17d5303e0168c0e936b15444da4cf983da450a611c47118452c8e2548b228a23153c2884cd7805a0e0258fd1ed163d33462a9901e99870d148ff4cb984ba47ba65bc4e1238d32c625791b899230ccc8384c8b83ce448a63dc34520c531e612f8c2c8cbb1a4c32e4c6f86564752635c50322c5319e0f1913c98af0d9c852489386ce224a426c201109930e601a900a83b3153c0ec4c2d811616d411d4c238aaa0ed41bf4c1f8a8e3fcc01083990921307634d91a6983715cc2ba873a9833090480044d58dae135260ac05f073930460e481c1034d13560b884490a061352606c50308a530262bd839e9803016c0ed4bdd895a129448f4bcd978a2b842538b12978b12b42528ad2977711dc23e8eca975b0c0410f40e18a4203840ed493b9456034449d4b23894a125c59146098c12152244dc75111352e7e2ea87410c41104606985ff08211d8e0fd87630a512e6630a843a972b026412a4b8b8ea61ada5c2c1f520cd2db62ff9128967707bc8e842af8c860aba288c3a9220901362888bc9009a2cec1f98d0e9677013459d85110b0e2db4095800507e62ed25b6cb0b0a2212041f98587023e2e1459d804d0a3e071c0e78bb5034e263c5a6c189194901365858b3b0a22161c02684570902136c28f81c7039e2db44c781a7025600145a684b707d22eb25b6c4570902146c28f8b4d09c22c02026cb3b0a222f240268587176200145b6805523752db60ab8b6c969b147c28e848108ae2bfa59dc3f70a23161c288811e95d3125c56a45118a222d9c0264511970a2c2c1d683870a36147c2c383cf163912ee81689928973159482e44458fee0df214cc4b718f60a62026c587009a111460c84b9172a2d3225cc005177511162c3811f0b0e11142a7804d16160eb428f8b8506fe1ff442d84b9183e120456444b98a3e147425c4445805e047a026cb9f1832153c5cc8c1d16160eb428f851d009a2e2c1fd8c2308d60de43fe885b088a307c24084b715fd111628f851d0b0e0dd483f8bc9181a111408f404d973e30642a78b0b0b0e2e6460e83ad1676100428d851f0a221474290800500562fac5c287f70ffa1d9c410885b009a307c25cc37520fe2f246068445a3fa30b2026c11109022c0457f8ae907221114217842d097612e4206840b009a19144958b0303de1d3483e4b9f973e2eee1fb8b8a973f161c00283c9169b055c5a64b9987d6161c1f78b8b000a308c2e48c0916160eb45c283e91832153c017837f07de20045c5877b011627a460a4b95806e2e1458583ad0e4a1ccc2c391550d6e2b443518c2c970b2e145c8cb9108e611d466e4b9188ba2e145e48473198d2e161f98b85179211bc23a8d26970b11bc22e8d0e96d71c242874b0b8b0e047c5b5815716152dae5a28c1b16cf041c86b4b458786100a597c7c704061ea415885b119712a0e02a8a7d806240e246dc58702ae047a035c06b0ec9035e0c686ef01ad100639985870e4a236c35b840118c5236e1668a82880315b42b78a7d11b62f242008b2f08b2334253ec58708ea047a200c56d0ade161c5e48b2f08ba115c0028d03080229f2541c587023e15b42b7815915052cbe28f8521183e)) (q (ReplayFast.packedGroup 6 0x1e2e6878367226e1e2c693902b10021e4c5a681308f1744dc1638c5f194a080c0c481310f161e343b2877519da02cc5b882591871343e9888d2705a22f245fa84671a1d4c662ae843f199600b482e8bb4887f010421f804b22cb0f1c8b248db8082459221fc04111b610fa84cc1ff2131100e1d283a90806339a988c47d08ca4c445fa5317a33e21ea676c51f0a42011c0248ceca62b12048f25003807e400a989c3a50a3e14841db83ab00964c146735311a062343a936c46519ae3be493651378222043c89b530f8c86190489bcc5f226e343a223c641088d4c360fa81a8a6171a3c2455309860a419a307c34d0c1e1cea983c1f3017a06aa982c577073505d60bc8174913322643795303a51613ca980cca3192a11e45ed52ff858e0c728ffc30317091b7e175909082f705ec36f831c913322643f9835aa06f1a3c81b51a189de468438951518ab219fa0bac1750041286650c828d13b11126224869323fd0d668a88358a52b4a5439d52fd8066404a8a2c17b22894bee28a851316114be636b86db0a914bde01f9008a01f004480752f58aea1a4c2a452f38a32144c57652f1851a421a977c03b01954bb696b92eb83162054974c83b09e54b9e2dd85bd09a14b9601692d7101e0df21eec5190a2a02542db83dca5c7145c2898a7913c60ca4592525187aa494496d43bf8d1e1ada03fc057077e01fa970c019026d4b7e28a85130a06142456c52d78a32145496b52dd88ee4b6e28a851325b5110e28a85170c82110a96dc6eb09e14b66415880887ab146428a85b307a930a628c851718514b5e04683d6a5ab062c27952d387ae4946401883687070dbc1c19250a5a301241c64093a02a024c11e81670ec91b3613586cca59f16cc1ed47a581b21e9203ec03500aa01f2966c34b0d221cea1cfc74f25590186030839e8b0716842ce8548873f160c1cf52cb8d2e12422d5c53f0a7216aa8d4c1632352456232bc65b0cae1cea964c6930e76196c24952c78af2088a327c6510c9e1cea962c1e1066602ac0ca52c385f21d3c8eb52c183da44e295fc133026a038a888c0d922214af6346868b0a91492e2f3924aa5771d7c1828b84a573136c44d52b79892408c1ec51d783da01c48eb80f2a56b167c2d1906aa5670f0c51852b18d1e1242957c5551066190c87c52ad8c0203448bc52ab8ab64022062c135018a06b2954c39b237a4a9e2bf873aa2cb159c804439da2ca0ba202dc05b07394a4e0f6835aa4831d1c92047a58c061e94949827a8e3b14641a286030e3a09ea4a2c55f128a17da952c65308993f6e7ed8fc8a54717fc89752a18a6e14fc2fb529f839606a294ec5f50e1d4a6e0f08333015643f294cc5bb0bed4a5e33c870ea52b16842ce906aa52720743e15291809a012a934c577078a16a2923c5570a7e16ec84185a6a3f71d348fd496b92d6491a55cc74d0e862ae2927cae1151a0cc44c14c0f8b2e187a5f5c54f17d526d62a98c0e834700ac4da4039834600e28f0c1e7249d45c634a91e0a28f180c8a34c238052308a894c69b2251421e2c190868cbb051c32e4c6b8db631aa344c5190d1126ce10189b294d3097453447bb868a1eea604c50d22e1105620a8c089647189c934495992b20df2417c035250d209e591882f104d47568ea89cc8f57277424e89da845f08bc3d587ec8f5f1ebc118528f864e268a309c5730c254a360f49124a1e30e5460e48a1914243c423984591d91455e8ab8b0e8a0b43542829012a51720e43fd4e2f813e13340be495d92ba08344ab446988d238ba944ca0514120c8c4ab4fdb9fb6119c76950fb8aaa00bc23e90fb0cdd4a1e2b0820897fb18b4219872b0e4610bc5fe87090cf232c2942c0d918f515f62be821ea24b449491d5157894a455a941c2f31479496609e813f149d44763a6911d0c4148260c4854697fb17d492c920924f643cc5fe526b8ae63bf62ae85a89ad335fc1148d689a7b352c1148d3c97fb2ff414e4d719dfa37341148d709dfb08b41138efca4bb366c773822b1f11496e2ae9216a4131cac3919208a4b3496493d85b90e561c8c14e860f0bde0fe438590f324d53b8e771822b1ed549661fc925ca24b449492c512fa4b644ba940cd43076e384a93fc5990b2e2c5268bc6a31a2d496e892925aa40b0254902527d88ba11bc7ec4ec588ea11b422d8ec49b8b11dc22f8dc4a4f707e41b25099809e426293cc22b1ca549de7438e9508ca3a3293ac0291a2d49ce014904ea4e349c423e84671f0149c67be84691ee949be9378d591abe11946b3526fa4de11f42338dc4a4df36ec2348db2807300e4809526d8c8219b2935c6750a9149a62b992678aae16a2932c4a5150d446e3a6911aa4c711642388dc4a4c300bc23e904ea46f197c91b51758b6a097c0459175015d48be9178971137e0c9c52e4ad7960a2b5a91ec1e92479497e39587230e1941de3a79077226148be917832d064626da917c9470642259a852d22f214948f60f5923c889f048c22752418b26188a56bd24115a2125c56b525d8e561c8c166870aa4771d3c1ae46838d0648ea92dc74f0c4149663a7861ca4af055c74252558cf21ae2929c6790d75274e25689d2950312bc8e0496b95020c94198896a95032a0419189a48def1b240b184bf897e1bda5fec72b0e461c245fe867521712436479891c8e2713bc38948f391e2) (ReplayFast.packedGroup 6 0x12bc466532b89a610ac995932ea647141c991918ca65f231c25888dca65b134c25684b111d14cae26984a9094e2332464d32911be234c253842b11914ca625288d2a64f079c0388b4c915314244545325892e463698988d897db463494948b78856231a00dc08f003522d61b8837509a62fb445b84a911694c8e26984a9094a141c47453218d221aea98fc6c70e8a1bd298dc6330545494e34882e29ff30c2c1588ff92145443e0b78318a1e721946684c718856143a468c2b305c60b843948c709167154c43d48a58c0217fc46888a51165370e2a9825f0bb240cc43d4b3b8e521c7c35d48c58ea6494a461c1e905f248ea460c785232122fe21782a2917b1ca4384401b80360a3487948b98e8e22e245dc0d3232122e606985ff0b2a443a2a1c1bf20cd006e2a1801a9147228c474874d11d9228e3a3874911cd1e1e0fa83648a870a2c879453d860a424200dd3210035134e34791ee8037229445d88c30bfe228c069801b118a1d0498d84d31182079c8bc842b1171006e1b9837500362cec45f401b8036228c98d88c3114a22ec06988bd118214f489d881f0f0e079c079453d918614f42a183750a0e10ac45c85a90b2e371c25b8dc2917b4c7c45f81ef01e61e0c42490f509ba22f298fc37306ea2cee369850109a12296308931e89a7034c0f780f30f06212487a8b3b2366136c45f84d311494c8614790f2a63f0dc41b980e7082d4c760e481c103514c6e03888a2a633070c14444d382e2134a989c4af093a4c4c46e868f11a54c4e24e91ef11a51c460738710a4db155493653118cb61132987c2fd13514c2618091a6a52b1cec2658cd88dfb1c0c37e873aa4ef19ec35e5271864a476a846c4ed03ca4232925c09f07cd16ee2dc85bb0e75487e2528b20a3ff194c22951f98e621c8c35f51e98ce219dc2a449f58ebe27d28f3d1e71d2e11c475251e788e611d47cc4c2f8eb230ba8cfcf7508b63df28b6ceb308da3ab289bc47308e23b52898cc57005a467a896ceaf08ea3f22891c02f06f9445e01a807888970dc41cb8147089543f632182b08897123c225854892a309a44a8509b84e6421a5a8c30b16a208f27fec02f08f2440a693c2410511348e0f284e10a4923f603b807111f9053634d814c9a1f130491b4cfd859a0b1c4454ced80920db43b3876508824792673c41300c116862d092bc99b3195c2294cd38c7216b2666c579102d332e89680ee998b0c8c8984cbf84ba17747fe90a2994b058c19581949927139c87e46298ea618a494a4991811a2642646c10b08a50bb623b8cd6855f0d341a382ec84271f1c0ff8643021e1ea43b28213055d32162a284529903147c8b6465985fe088a244c659057d06c6141822081eb12241d140ef81de06c407a4c7183920c7262fc0d32281315606991170821311633c86d50e160fe43844c35a54242020fcc75f03f2419a60fc75f26112f7e10f821d0a7e307a43cc75f17091f563ea8878976b1d7c8ff47db8fb60b625d0c0e70cae448a5b8c50d0e1d2d7e28681ac969b08340688601111e45340794b3d8c860c2c1564ab1860a27de33c86bc93eb0c0c34886be915f130c2264403a4e249da1a9c5530a9e15547f043518d46413a19ec53f0a72169a16bcc1d210e44a213bc69105c908e615a82e0838b46140d241a3834631540e28b3d04ae0d2419e834b069a0d1c11c8c7105ae0bb45d0840304de098c4fa8c9319a630d45178cb906a20d4c13b82750f6a1f2c15582ad022e044c324864720f9100e11c89f718e10bb613691f884730d1c1a681a318aa0b2c5ef810f059a3364321823905370a7421a829a8473068c62a826f04c609b44fa8cd3186a32345d041a383460b0463841c585da07141608c54838b0d341a3823916be47a41768c9305962f7c1a481c5039a0d3413689f508062e8211cc2ed05962f7c087825703fe0d241a68347008e009c55888af0456333482f8ba1197e1db43db91e704b2098c11c8c349563095c1a6834713ea0a7431c822b19990bb663882ed034631544fa89f784ae089c1148b5f187233324fac263243e324a0d1c211058a2f7c0aa8b5f216e334c0d18c9285db31c41a4834b069a0d1c4fb82ed1401254e2098fea8f1700ac0c480b2887f1dec435901083470d241a58c0b058e0b146628cd903462f7a201c1a50312254a200d24b0e1108de01e900a810710fc665878b0096020c989840316e1020e21f8ccb0f16012c2a7811f005e0df43fd886510021dec3fb8b4d16e208dc67e89f5176a03fc0418c45012a1002041c0351562071c0e782690352020a4fac43f19961e2c025854f023e00bc1be87f710021dec3fd8865046e33f401a80a5011a1004622840704d64a1a200c43f19961e2c08f802f226e012c200854f06ce08042db87650f5232149878ce71a4e013c9484237a02a10fc665878b023e00bc025854f0b920fbc1f689f5188a2ed46918c3d18f208dc8f885dd065632925fac20101161d925a6c43f19961e2c025854f023e00bc1be8b4d04564a425a6cd27261e1ff442d878b023e305c02549f58b920fbc1f68c45176a097c691478b887e332c98c8d0f169a33f42e483ef188a2ed404583ed1a46154c62b825f0b6a1e2c3fd8bf510ca0b442ee89f51a4d2d3621f8ccb1a1e4c6482f8bb5011a1e2c5fa82d10596349c6408555261e335c3fe885b2135)))) (q (q (q (ReplayFast.packedGroup 6 0x47ea026c04d16d61c9428d851f0e661aec413404d85a20134383804a809b2dac026822b04522d5a5b5cb6b03520fe40414b6b859a342c0e382cb16d5342e0d483fb01052dae0e781a50352020c39687250a3614745b548f1922a23c44934a038a9e280a650c01d04a932760d483f301052cfe12f8b3e8533200c410829885ef40ac3fb87c70c86340c2aa902b0ffa0bdc9094c97820e3b2a61fc5790b512f560c58ffc976348a41f34b4b89024142223d2cf0016111a58fc643266d2abe3368531202129ee918898893cf153c017838088bf09bc84a41a98a36147c41381a90cf2117a4f1c00f25c11f7e28d851f104d1c1e28d851f104e1acc3838bd502be2d2a383c15702b22d5a2e4c0051761117e392872d09b606a422f8706835306a43ef85c9244d1f7e28d851d09ca1f7c26e84e313491f7e28e851b09ca267c274899c88bf1f7c22f89e3206211b4602847913cd117e230845f13cf0fd466e49e39a3211dc1fa8cc68fbf06a426d872d0e4a172438592268b9306a428d851d0b92405c4c945c98a36147461f443d81a617fc2ea9060858710b415141a9a41606a424e8b1e8353073c26d81c70356032428d851d0fbe0b0c0d483f707de325c9a38c9c8587146c28f851d13c6279c21e89dc8353482c3ef934909b6071c0e781a90e5a146c1978329058612dc2718d0b14e217248b742c38e5a1c9428d81cf0a3a2abc53d82c317091f7e90584db038e073c0d490310356032428d8ca126960fdc1f783fd198e1f7c3788b1308ee0b4468c534b8e4a146c28e89e7165a0cbc3778aaf26963462685c51b039e136c0e381ab019227740d48725193a1bbc1978d0b15464d2e1678b84a693146c28f851d164a2cb421e8b12a417136c0e381cf03561cb4392920aa68f12dc22f8b08a68b1adc41351d98a1247625d0c6110a420d345d05245a67e1aea918d24512e1231e17f854324620b9438f88c68bd31d7c46382768bc7178c2f48548a68717942f792bca0a7004482953418062465299fc67b0ce6152299ec4a5095e289299dd08718394ce632185510dda16d4336887f202a1f1c5a853378aaa11dc375876b10f94cd680082be81e302ac07853338ee647c2998c68f0d754cbe0ad81bca65b3f94756532b8e9a188a7ffcb471ffe309a962c799258938e61d38e38a653155c2fb47ab8f56129424b89e29803017c60053258b46167c2a4529b89ce4a6a991c32d21914c7e06180b71fe54a9e05f8d32a20307bc88052418af215dc0318020a233079c0399119248147a62bc85590d62408432785c70a9115ee2bd92a6802b00548f445a1802a1682200c01508014be600a92f8a5eb005497a4175802a05d20e2c0150389461600a9184a56b005495a52bd802a4af295fc015257d452600a91488b0700542c14609802a182206dc01501b5473600a91cca173005485c5197802a465a302c0150c09092e00a824aa10b0054842506b802a41aa7f8c0151fe13fce00a8ff2804300540104549802a1522989c5df0dd61ddc3bd885b10d619b4298889ca0c71da452f8c4a95031a745404fbb8e8a418a476c3311f750bee17d88ec91bf11b446f52718e8a49c2224c54108910e7e0f6839ea583034c96040f58afe03d2457c65b115d471636991c485db155417652a3806a082211cc145047131761338c5c95731d4455c40e3802a038a37bc32b0ded1c4e0ef87129083080442042bd8d2a0af293ec47524f91f4617787d0a53f154c2eb508983ca4222949c6d3211d49560b88503260d32fe2db8cbea3df00b48f851d7819246060fa9180a317034c7df510d8e9a17fc886918aa37f165c8cfc1e905f223628c6c431054545360f6923aa1d30744144509983da4a8a831c32525253efe17c91d683e317fc0f8912e9f77139c98f4f8185c60b84755c721118d1bce3a085d50de5348e0f3807102c12ebe0388d8491df18e42d3460b8c160a22476c59511d518a600a86288c1b077c27681590c19150e39487210a860c72475c1f111d317fc46c429d84fa0a72473c7310e461ada472c1c3253d238e276889a85870b0c18e48e18ae2426246fc47108b63eea22bc46d08d6115c7df44e589ca13bc2758b2c91bb07940f181e1123123663a791be91a7234c6cf83b11f29234e1d583a91b51233e2aa837e919b105c21d48cb8ebe419a464c75324a9231e0e09066916f453444748b18e561c2a453c33f02ca2eba452c69105cd228e394870a89a707a491d43758ec22e121b9c32b21d10dc618c831b037e1c7c833401b819206b200ac8a506e20dd400a848d0382006c8f787210a52134c1b988e889b31d74294436f8daa1c2a00fc45d1f75005600d88a309b2237c00a91d91161005626c88a70036007c1b7801506ea234c09b812f1fca3ab445ac4571d55136626c93249163238425488d29153467c23884591f01006e00d88a5894a4c4a451c523264a4ca200dc8a309b2006c26988c88037006c46e84b1116d006e25488e1003622a2451c8d9264a237c26984a911d113662158497093e231a1b9c4a92319006e1b891ef0e620dcc1ba848d03a2072439484d9116a0d0c34084d326464cac99688cb085a228c00d88e911ca23bc47688a50a261b1c42c884b1a45006e0ef837106e6105c1a184af05ee238c46788e711d614540b285ff0d8e418c42b80d90fd2006c45848cb9196) (ReplayFast.packedGroup 6 0x2754198894695032a046d482271ddd2a0611682291ad9272617e82f91391274e54089d323814a06105821f0713095c1c4414da676053292bcee50456363a0bbc54102ee13240108173212511460e480a31fe105e622888a082ef05e40bb86e08e3b036438e497f89da25fa923c20d22211cce39992cb0a9100de01b807ea1071524696c6972105267e6d68d9f1aae34b46c244dd89ba267a174c2e705820ba28c9c00f002e464c104523184be3c72532cdf504ba38424bdc5370a8219fa4b7c2fd05f22a424b2ca6512de2594194897aa45309746fb48e186d22382913cf971b560edc7d64f13a44e098412d8f12a44f3db412f8f0ca44b05340308c1c92df0c84197896e94cb0cb4199832714c9484e0f388f8a417077c37b50219f360b927fbd0211fed48167cd82e88cbb172c2a44463813a0952225c4630896197236ec6dd0db24c92900c55d20b547a63a4873f1665465e75b8ecea32b1cc439186baa2fb15dc96541d38e6a074c24850f98e5243e28b7d2bd0d6d459e2dd85f6a1f3172c7cd50cb8ebe1722860d189089942c63488301119142861fc8762a13b0e241114c8199021a5c2a44e39876638e2842d063153e12745515083872e1612831c4a5092e2aaa818c15f02b23592810d0b102b234ea80bced11d620edc6b24e4188ce11f47204ffd824643026f0cddd1bd211946f04ff7a162350a7f5c6a31c313e1e7c3847908f63df27c3cf7708fa3e1a7cec4771d1d26a65888b1909da265a4d1c9a909d2268a75bc47308ea11bc7e24d5b9ab63abc6b183ab1d6d356e7ce83b70752356a7cecd5907623a9a7cdc6990d2a15222e2c5c5038d3b2e29c8b9492a3254429c905a9a3341ac65e4cd982be33625fecbfd243533d667a86ab0d4e3eba685d0f902612b2e5668acb12fd32a695e86b891a7234c6548f8e9a0f4a0470c4cf59ede1a8c7b54cf1997a1ca44644097812e032a671cd6d02ae3952670c36906d63e6a66ec56116ed327664e85f699b305646ab4cc7a4ae363265ec6790cbf1d4c384424b8e521c7c35c4101849604044b8424b865e0cb44c441278cbe049c1254ca99f3a0edc6d04c9da57a076a649c6ff0c9d04061998a9281ef040407b81a88253072c0e8812898fb00ac3c887791a0d1f8e89982be8eef1f8c3bb4c779fe6123263ad2d90965318e41584b298b7283454c92851479306e32190629047133c41148538c564892411c5c507cd135e18b8254845f08bc1ae4481a5f2135a223c5510b660dac25b864110a614d44098823088d0f9624081110c8248045a5417582ea0f940514c0182ee2fc60b9802097c7400491b48c78566231a5e4c62f0aae49a25d4c487098613140e3800508292e963ab91669733038c144405d80ba01640d44091821e190c2aa902b0fee20043fe87c710061e4c42d8d030562481441991eb0cda04f40b1915903be1cfc3ee8c93037a02441eb4b9187e63e5a5b5d12908a12d1601a89b0965711f44199097119d2c6e06985ff22f12c2e0fa90fe95ff1a3c35f4ac987861242002c005180129be0029194948f00149a049db800a47a22bdc0050af518a600286288b7700142dd47df800a4a5239dc00519b11bf600286fc89130014244460f800a183a227c005089d1cce00292c88caf001432b464f800a193a396c00525511c9600292468b9300149664521800a306a28fc00521391476002917c82470014091451b800a465a1dfc00521410e2600290ca863b001484141db800a42120e7c00520410476002811c838f001439d41a9800a076a0c0c0050cae3fda08fd2bd0d7504360058003015d020e3ae83be809b04340c08130809700b48274005809a325c0258005038e12040418bc925220b341148c7c8107047c39287330d6e0e241bb8b9118c500160d48083000a073c1fd8ba8839f2d140264005863a01345a2804b16160e241d9854f005a02940e7837f045231dc3fe885b000a0b3467a91fd0582316a18ec389009a06a404185211fd6146c6858ba907d60fe46708cf1011a0c7462b451b87120ddc5b5845919510c761c48553005a01341e685210a3620043fd877b10ca30e412c80af208603a45cc41d584e631e43d889b4838f146c28f81c7104d073e1c4837716d611645c88bc90b91071e3ef8389074e0134392851b0a3e1ccc0ea8ac9160207ac0e383cd0d6d071e28f851b160206a4041872d038e073c28e86630cf2143c58392bb23a21d0c3638a9f108a21b437a832f064a276c53780c921fe0b2418e41d587120ddc392873316d611645c88bc917e20b3c35f81d518f91f7e28f851d0a362c6c2528afe871332741c446b38a8214ec2d443898d661c9428d851f0e664d143598b6b009a146c28f85211fd632f41e68b2b071212662568b008713146c290849907122bb22b8c5710f511ace166851b0a3e209c64e86b3174a01340d480830e4a146c399851d0d7e19e428780c918711ace64e851b0a3e1f7c5f18005104e32745e48cc70a4201347f58cbd09021acc63a81d58e4a071c359906703aa146c28f84a505f22aaa0eac725038e419c0ea851f0e662a7c16482ef05ca291a3efcc9d19ba1f7c359815918e9337628d851f104e1c9439982cd0d7d32a65e48ce28c97192c1584c058a76169a5b5cb9116d633746028459206234625b5cb9108e2116c6548be296af129457447078bfe)) (q (ReplayFast.packedGroup 6 0x4ca42c383590d1e4724168861d0baa1aec3af815a8c3b2b742538b0e82b7366c7c6807702b62b745668a8d08da0cbc9be43599e66366c03b8ae9159905761ff93770b460d6417c815d02be0564179861d0b7a19bc168903119fa29542ea8a508cdf1a3c59d91950d76432c3af8ab3147a175444582b314c20ca46d545bd85e60be4799903105a22cec8ca85bc8c3b4a644b493292436073c86585bd0d1e1aec3af8aa3147a222c15a82b3204e0a94530920d08a631ac4ba45bda10a1d7c2e4866e86b30ffc1ac85bd23923dfc30e85d513420ccc6634f7fa57622fa30ecb13134a04bc6aa8071085e24f22dec2d10b7900e601c92a88b7b0d641ff85bd23921874799d1570baa4db458945bd86b20e941ff83c70c3a1a748ab8f33160e16f42ea875f1b363e347bd86bb24e61a2c32090c71efd3cce24b8b250baa293e7c684711ef516f658393630baa3db2202d2730c863cca1acc5a307fe4ddc94c921b039e0d621ffc8c50d1a0ffc2d48557180d0d661ff93290b7a168c2c38359080a18748ab4405880a187634784bfa7021aea202d095243625a494c85cd117e1d7c95d86bb0b921a04202849702f2266c592854303be04bc27787410dee29e2202c5cd26c22c1c5809317149204fc30e8a21052224b4055929b1fee2c24202918886b30ffc994896906b22c3c1e38a4e86b34ca44b485cd0b0e0f1c1ac868f08321aec3af84bf149f22a486a8c6b007a404a25fcaed154617fc9464359825616f42e690c711524d84583835918d64b9c8a2931709b6482c5384359960e4d8458486c706b24aec98b81df196e0ccc0b284be86b342140f48419210a4d94892832f0e2e17fc1ac8aed09c62bca1ffc8c50d1e1a441ff82f30cdf292424b8a4e87ff23143948cbd118a1a3c34587290b460ffc99285bf2156416c9c48ff687ff173433c86e30b46161c86383ff115219bc6ce8d951b1e49b482d8d428cdf455c0ad8071125a49ec21293650bfe2bb21ffc67907fe1c2a334c66f0a5a19a2892cab715f617fc89250cb956e432c52a506da39641b4208529b8baa1d0494d538984b6331a7f5cfeb1c394e1e04c9239850248e29c2c42505451f5634787aa8c3b1804106861d0faa0b629c1cfef0bb64ac29c0c75f117d23a64748aeca6ff07e414d537da24a1c5c1ac537ba04e3fbc245848d0b02176a9bcc3b5074e36429bbc347069a0a6a965c2d7043a421c10f814b25954dd69ba83b9076a42547bc53759b3242541d98d8ea6bb365c3758d9aa55f15dc2d448e78c721af2161c8e7222a041c16148e7820e239a924c189255d45b64c98aa3064629c226ec4e509d213725f8d24917e20c62473c263006a435c03c805300a2239c18382c1073a45b2996c42d0101239e01a807900a2435c13182cd192e239c144916ca55f00ac2a3516d810210b41504fe58cf222d635b8cbc803f3f9400f846f1169007e7f2801f265929de8b68eb692d31514957494394ee25a44a18aa887434d741d05373959a226c5434a7794ee25a29b8c0e30c154dbe2fa85eb05454db624b8b24a6d700cc0cf819914dd05a6538816916114da655b85d513894d9e2528a949337125c4cd49c393be275c4e188eb13b94d968ab912521094d8e842832f160f2c4c24e8b06a6c31d343a08b12a6bf3ab4718818d1bb93ab60c781891d594d76849857aa62705ec28751a9839246a287cc73121f1440e017910294b70bcc52d4d2d9a5a41aa915c7350e4e1afa911c7350e4e1ae290fc55f0b761be42fb5157a43e455a8e0cfe320b2472a838c7530d712eee8388bbb245542763ac91c08b8b488c32745c18b821712642cc8507cd32a623d93128e67172484e46258c4a1cca2f8c5f119512eee8388bbb08f23f729adc71722a54d663a98ca8a6af4af44624eef9dde26fa385c7530e154d568ce882694970bf41798a4a85ef11f417b51e9848a47a29a9c69123994d4682991c68d370bcc52946998a7e14e42d443e18d321a6c7cd83e107454d3e17c9084935b0be417989aca43f125c90f534d89d613a44c4534998fa4d229a5c6ed22e94d2644291ea8d6f1ca438f86b6a68f1cc439586610c114d160c48c7c980b15046024a5d866229728b7c75322dd25a64b48999064a25ca98bc993093a263a957c53b0bed269e2cb8599134d48ae7e4847b1f8147a610b8548a1a3004c8685005909a401461351a983820692453c1e3114d2ff621a8bfc965700bc595404d80560132890c74f22412cfe23e92ae8db300b459f45a18db216828d0c269245533763a391e892a309a44a845e984d633721b7c75906dd03d618185e880bf017c07a438984160e220a1c51702852fb60f08beca32f077c8d04dc380524c5a453c515114d33b62da8dc28a6714cc67640938402024a88fc747223d1c9619591a88b7316e4392516d88d6465a75bceb722d94d067468e8708ba3dd28cbc471232d3a3622c84731d194cee29f801704412ad617c82fd15694b861d78f70a5b3195c247524585de29222d0c2bb063516762ce875b0b42491215cc2b906310d663a28358a59b2c4c538832515454b2624f899aa5533fcc2475295864629b2091c1230e7504161528c6e81f3041407c81a8990332040e351b9a37227128b7d2bd22de1be40e352918a3a09528ead1d5094a129c4e75285870e451a8e0c6d3038d46e68dc89ee9ddf) (ReplayFast.packedGroup 6 0x18161cd803907fe1f5468845bf885e16b22cec2550022402a2a1c5771df90e6e01c91d5078e00e48ea8237073600e49bb858707fe167c3d583c106264ac460e81c103a2232c151829b135a10944e185430cde3a1c23a8f7c8a874cfc303860a87ff00e48aa439b807245542d291d486b314842a4427fa2520e6c60a857f05cd0896308822484a30bcc17e8a44844b039c144405f84fe34f411682271be100e601c805f02b710b465840f784fa16fc14d88c704a24cec127405f807203dc0ad82d1058e017c688868f269e150c149894107fd03de01c875b26ee425447386730cf626c460382d10c0a003c00980f71a2242a49ba868d0d1e1ccc9108225163a3a34126d2571ef108961e78423074503de3ad86ad0b3a16ec30380f682b71af402fc6390073056c01c805f044a209c67e8358844b017c1268039044a27d467e934e844b4ddc0ad8039049a47e4854909500be26c400787e3180e19e41128a3d0bd22c923f1c733220e1d7c3f142df89163aac246422585a2017e12686bd15fa299457e805f05a6093435e803905be32c441390dd044a0ffe1ff90cd12d10ffe0af815907fe354412e8d5680bf2bf412686bd11a244a484a82c521660b8c17083cf0e42070402f906727092bf6126815b00721af41ac48d1849a1af484a82c5166516fe13e8bde86b31294525424d8072093460283590ab243942d38575058e0b8c444882722a245f40e0836486b348042df824d180a00e4631900b0aba08dc00985a705a615d41ac8b0b03ea069415f81c905cd0d6601c83590b7e09342d6823720160044631833d0b0e056c64e825511a230bc68b84191bd6136c1ff85d5261e47ec2ff84af15f937ae68b83ff0baa4c3c0af8d489a2f12bc1798a56993b09342df855d0b4e15dc2ba823705a6402c0098c05104e4d54894933498c729944444c5d9f360b8a532d129104d16fe12684bf8aba4392126c3592016004411b855d0b7a056c9bb84bf049a1ab433982c714ca42e451e8607267e4c9412a8577178a05ec8ce85bf22ad29969bf829e849b12fc8058013046e15749bb8b3b232a0b4c51e8a650ebe07e435d85c9053e4af4126848894cb12fc8ca8a3d007208dc169900b0022056c151842f0d32095415987e2947b14143af81f920ce4c6414f44bf8aba15e487685a9097e0b1c07a88be897f15742bc85a921da1a4425f47e394721bf62518a3a8b7f17541ff435987fa155c9bb85bf067a301461a908121ca485c1ac85750aee1bf41f6900b046e004c169882722521f8c8ce45bf8aae28f401c937714ca167c8ca8c9d0b7e08dc4b4c15f02b225a47fb4c078aca416a5e6c54f0aa63e2255ac029005e3552532c5590d5a1ac433c916694a3093414f4a3d8b5a1a649ab93288cdf11c42398e948c0f170c2e381ce880b2dac6054313983a4e0a15dcf111aee08ac76b427f9c32350c1158dea844b181c14e827d118e464c11240f79e26299470d4039a6ee00e420282bb07fe19bc663825d04c242ac7fb8099007641744a889b10a7209fc1698b950626209c7f980f703524bbc0fa82a28cdf49dc51e42bb880a00e49bb90cd250e15847fb801114a219bc2f485bf18ba347c91c835905a60aec6589083104d294635e86790bd219ba202c03924023fdc528803924023fdc80580110aba4ddc33785e90b7e347c91c9357180a169c2ba8577104e1bf48ce83ed226501be0e58288807342540ad84a5095e12b416882c5007a402c10492870d7a40c4202825d04c201bc55a8099007241fc2ea8b1880731c3c6038039104d2ad66a18e1d1c2649d46ff4a7f82fa001245ec03f255516f646287530cf222f2282c2a318c60a6a0adc15b1e66141455a85bd05fa057c0ac82f307fe2cc452985d5118e2cd453f8787251e355a2dec2c505fa0bcc5e68a528a0b3ccc28283ff0b7a159451eccc720b6345a2decf330a0a0ffc0ad85bd1479345e1308ff68b7b141479983ff198e1c3c13083fb1fed14162de9375212a3ccc0ad82d1058a141451e8a4f080901be6bb8f111e1e3c54780806f1a2d40c67b18f6f1b1a33d493a8f2e8a0b00f4104853b05a23ccc0ad870f180e1414413848f03820d94151842f196110168e18d9b1ef610147c64f7f8baa2b8251ed07f0baa28f2799c15b1e662ad4943803d0022433417e815f02b20bcc7fb8a53118e347c4b44f3382b64ddc86692870ac2004401e8ff71e6619bc2f486cd0b7e0a041ac48b980e2079c45c4f33a19a4a1c01e8ff70022158484a85bd02b632c441383cf072e19bc68f85bf0a920aec1694c6381f60a225e6c88b104d2cce6588827079e222c7f74ae98ffa1a8c63145bda01600f490085bd15d22c967fb83ff02be05641308d5695d3402c01e92010b7a3fdc528c3ff04c2331a51ecb1309522cd22dec15b180a16b461a90810aea15dc1f6882721ba46740e491c486b31be437f8c81104d056e0ad86bd0cf20d642de8f330baa1a3c30e93810d7d16f60ad86bd0b7a1af433c927716ee43341688ff70cde057c0ac89699aa2096c6ab466fa71242aa2dec2d107ff40c48e4435982b61af433c8bcd16662c4c24b8b2515fe1d7c55b82f909a61fc440e841915f642541e78387085e104449e415d878e1a620adc3ff02ba1a645e693290c3a17540ad903105f2057c17985bd05a219ba0adc3ff02ba2f3430e85d50d32))) (q (q (ReplayFast.packedGroup 6 0x3c6623182889e2b10bc46d4f1388b636ca2f3c7050bcd25766a4895c934f02349674987934e261c2ca89849c3b16d42e34ad1a4fe387217dca87159a2b4456782fb15793c3e2b192f69e030d4c2a585511f913bb6835870a8927243424949ad86a626b47e485511f8d26b62a5854d1f95259e80d8eec8b8f15442ee903320550ca64d685c713120ca44b349ad935a2752755ceab15bd1dae68a8289044a46f2266c5550ed5049609284cc97631ca438f921e899b027c2668bb08ccb15343324eef863a16b2776c5a10a913aae2cc859515b932a62a88ca88dcb185c3724ded83d2079c48c49efa45238d24d4c9a91c4926e64a589ef065626e261ac3e30a912df60168d3a96af153c1bc4a65865e454a51bd37722cd20be319882f04de0c1415149a99a8a08ac6f6499d94ca480a458cb13095e2c62417c2cd0c660dba307cd2d2561005600a92bd0c1d208e34889808e8719cc992421b84364732381c49714f11a5e03888f28bfb0be494145fb839646d2094c28902522e622f8cc830145179e2f387030be110f63a0843c8bd30c049a945c984ba4ce2291c74d22250e5e34b839689bb148c3a144bb8eba2bfa247c3472139118604f8822812311f4048444b8a76112a0bbc53f02ed111e230844682870d0c0a1448d897613744ce43958bf617f43d4436f87ea0fe413782a3072a4a1c2f4801106dd0e5624682cb04de0a7c24782251d560a8c246836121424ddc1fc85cd0ac220bc16088b116fa0a240e89155104e41fc53b90dd210228dc1e7916726c226a42438b57072a172419484af14e126a661a9361134612bc2ca899315da24b458989a903be10f2247c48d04de0a8c17f90451fde20bc1e7448d84de20bc01c4395891e12344518387072a2bc483689329db3216c3344e59856e3e6c17390b921d11196201846504523962696c1c903a234b2458c8b124353b1e59b818f031a3762755d0cd04de1a34746c3f90359370604591f1215a08ea63dc26f05452d5e6d38eed04563e9a51bc3470bca22c43ac8a36966f3a147b4818b1c210dbe1b78d1e9303114417249138922115234ac5410d2a4872486c72116ad23ee63d8dc0872f0e5c24548f3921a23cc489832311f5028e0b680a28e672cdc399849d1301390e49d8b308afb3fbc388857c9c8312344134e2f8d1e471a03dc01300f53876567859515a137c674b8b3582ae367a520d2bf190526a60c5818f1d41268e4d489a309d613bc59a4a3799fa32024b1ca3714820c8c4b14deb8d46199a6f0c19913c5030e05b80c30041371623c84772039320e0e581c3034929ee4938ac711722b9252eca7b19062974184832b14f533765478ae50662261259bc4ad259115f6843821d0afa016420b424786320724123474399ba1d0c3a68b369b5f428c6fe48b18e4622c2451c721114517161a3828b0b8935ce0d183b507662dca6b4cb57091d34f6262844e833f155c9574199833e06640d44b63876a0e9c5b14d2d81463fca68bc08b1b85318e290908097bf318c5ef4d118312390a67ec72b1a59328618d83190e3e06fc2944c9d844a0a8246fcb990541115e22b88de99074a5454948f180ee01c44784c7b9b8a36cc2308dba94db29b4150491f80e2247a631c46b08da3e6260ad027104d2f8e1058fef04ae124439086248cb7400491b865a91bf237c7e284591fb12f7e7d584711f25196e18d83190cb644f230fc5950c3d26764d284e3133923361f688cc96fb168418c90b900dd2d6e0928e2e96672ccc1614a07940e083451b4b578e521cc439a8c8096670a540404b1d85fe0b0a536c2251fde1c42529cbe3181524ee5298a2b127631ea473c8e70bb1171e193833314d911967ed8fbd1d8e11947574489932602ac49643158b8e0c54650848888d3378472084691c6d29fe58e91b887430e8400b801914fd2c9635386ab1c952c7658e8ab7066625d258ec32f065a2692078c1ef01e12c162da85b31e3118b614d862d05112bf601780291aad29ae12d920e848f091c18c81cb24812996009902c92b70bcc4ad4a4f8caa494a080c1011ddd28f623b86eb057528be5aa822b1905270e8a18f8d0dde3e1244cc745113126de17c82f3145d26c66e782291ae526b64a3832b136d25b65ad8b7d0dda2de215dc2bb10f925a67c38e871f3a3a524a0c02d14d5239e819837c88a30744228475b9ad208b41138ed88b930ccc194896c857740cc94f415b8c66056a147cb0512dd056e31c815b00720a3c2e492cb05762b5a2e4c75b23f242a42e492808577056c31c8039079e0a3c843415b8576056c3ad86390d7e47e485485c900720a5c51d88e7086e129c51c48e7852e1a3c9a742bb8c72185415d415b8c7218540ad82bb086e00e414b828f111225bc16b8b04857700e41268941057611cc74892791aa90aee01c88e7049a2504238826304da0b4415d805f149e33b46ce494184b2239c131824d05762f341bc87fb10ca2ce492e48e791ce3de41dc8d8e91cf0ecc1da8d9891a345f42a492f525b1232e17c82fd154d22fe32b844c8fc74de49708d8e8fab2d5c58e4733a592260a346c03d250d19ee17c91f48c0f10cc1514039807210cc303427f80c209fa337c42b0b59181e01c9091231918167318ddb04be3a8a1ffc3b91b5d0e6e10a829a8073181401c839b117e47521cdc39b00720ffc3af87d50d7d) (ReplayFast.packedGroup 6 0x296a154c167170a0dd4391908282cf18b4151415393863dbc7b486eb1ed904ee131826d1be9046e16682c10a35045632685b7012a14641a086cb0552045408d813b04761edc3da880b10b64794343885510b21ba435084970cd104ee11586a88237193408a813b02ce0aa41a0851902a6046a08ac1670d960d041d8852d012a15b428c8533022a110432287e110ba479440687b9109a08ac35481bd19861c741aa833b0e7e1d042cd46a98f864442326c22b0c99054e0a981bc8c9b0da404a820100921db43db884d0a5a44443e187c5001a20348f2868721461b2c38e888510c20ec42b686a90b361d0432646a986d2025410080490eda1edc426800d101a479434390a30d961aa438e464da3ca0d0428c813f0c9a0c34997464da3ca1a1c3658497262a19a43264fe58a0606b239bc02d0e6d16760c6846388f200bc0989097070106be25a92368247048c0d7859c834b2e5423181a49f37410c04691f28c27236c0ad42818502184a7b0c5550cd93cce7998eb09ebf47e48b74f5b8b6a412459c4cc383be330a34ac2b70d293d3e31c83898aba30fa004c009008608ec110c27304410b76394872107120b72181c75f06064c827a6c26f0cf23d067ed8cf085e31d3c19f82f10d0a47748a647018e023f92117c07703d21d3c2cb822e9e6b082c8944f0b8a8214fc5d2852909f61b8276cd02b1db21ff2770c41f00c13a0e0c48946975b15e42ae8bad21c9383e0ad85ac9b170fcc0d64ccd963a433a634c107078a28c23d8c7b118f12d7e180827692030df4366c7750ff5146e3668f3516be362c634851b1e9a0f1c666451b8d9a3cd45af8d8b045a3d7c4808f610a36383c63483a50aa621ec3fd80251e820b4c13087751d0608da634cb5f1b161b3479a8c69199b08b47af4c698aba2d7c6c586cd1e6a089c6668ee0902f15dc40b42bd840e081412182bd23d12d7e0838b5f1ebe1b346348f3496bf146c70789011ec23d041308b5f187215749348f4f07963d342a9802d136a1fec3ba8e8384c63c2a5afc4350d9a3cd45af855d1ebe31a686b82291dc12d7e31c86cd006a082414b84350d7a00d43668f3500f2435c84588888a37040c1368e830a3600ec4808f610d9a31a482d9095054614e47a68b8503ea3d041698fe7032e2e545378f0b1b1609745af4e8380761b3479a900b1ebe08b482a8d8a8a371b3416986cd18d23a0c0cb819d026602e428d909502b53a0e7a089011ec2468c785825d20aa42546c58f4d16bf00a47ad490184de1b3434682d28d9b24047a090cd1c1e1b3412c825b250e3c2c3d9c01105d11b367a082cb1d0624043668f5f219a383c0c48c690f6610d413785b916be251a3d9cdbd12011b367a089010f66362c8668e0f228a3d341db854f22a24a1c00882e91e16096c04586cd01d23e6a366cf4d1c1e1ecc6e18d8a85d30ba4366515184de24028a2c45f1201450e378912588de2662874c263212924061658e831202055c6c54f5ba0be3d7c13690951e9a0edc7ad85b51e1603dc1158ee09eb725e437883fb1eb524067b08c69006a3d04480825904ba098410482cb1e16383c29c8099172a03f4977816f2196068453750cba61a0b0a480cf6121963d3464b8f5f1e82019417582cb21d2029413680fd224a20043fd87e510ca414c1fd92ef16e23d6c0bf86f112020cec665852aa24b3a0c23989e6a1d30b2c74180351e82383c0c490cb1e9a325c7af8c6921d208244a3853923524494899825508c603e4829513396160b0a892c54b1e16022c3e59113874a4452874cf410312098c78584730db1432e64b8f5f0a963d042b39095059641741318e831c1e3c2c0158189208a1bc41f98f5aa18f2c7410e47b3a22a041c417477581161ecc3ba8865187a02cc1958b46a16716d42d98f2887730ee46e783b31b750ee61da83b91f91017602e92c6a15b1b24195908c96fb0df443d8b7ca15700bc0168de89997332c8a650a1a63e46a246fc26311bd1c0695a8cbc86b31c0437d864f06b105ae0e5816b248142763b58710a1072e6414f508188360282836d28b070141168f89173168d160e2c186b6a0671af41b74f198bfe180450d4c93820e00e23aac2250875189e0e5816f1e3117863aa85590df217843138c9306b140c60838035146140b65a28038a003130c0914d0b886a02024a5c643021e342a4a4c2f906b9251e4a58947094e25224a5c42b129612944a44ff7878216b2632c3c118c9195617186550a913f6e95a865e847b16d411e45b98b724ca27ecd195242d2e0671b86ed1c3d1f2e0168b8122d51f262a887c90f961f1c432853510fe175c2c486668b5716ac216833c9f7b020401c46358d6a18d42d64f9d8de217725b5cb6b14a50ba617484351b790ba66de826b250e004468f82c10ac22ddc86281c90daa0b3414883f904fa228c38582e9060d36f61668f9a8fbf0ed46de4147921a18942458d2d028e1f7a3e8c90b123a1f4449f4f9b84de18cc7cd4dbd874e36f27cdcf9b26360c141b742dd85ba087a7cdcf9b26360c146584f9ba1424c6a52fc6eb0cd2297c80f4f8da4623eb24d4c25f1351164e6d68f99076e3eba13ccac104f2284a0d5c9df0b26278206dc1f3035604cc09a80da9f0f16cc2e34f8597161adc9a1865e929b25344e34481a38a4a842404f33831238d2793c08d01163c9a06dc0db0331)) (q (ReplayFast.packedGroup 6 0x114c7f980f921a11d261b382590aa219b443f8885165e1ffc001887c83430d9c365864504b24ddc84a82cd0596000437685510582416c04c85390a760954184817b02de353c2b781a10e9216cc1f78d5c8e930d9c64689b2834300049378d5f0cda0464597887e82df0b2c07e91a102de432c0d08a468d970b2c3a58259059a00042a882c1212a480482d87490a6e1b2c100825d0b6a3a5c73983670c861db46ab91e711261fdc3fe87a910b615442c791ea8edb3a5c1b38001199a39542b783d310fe1d843b5c3fb1d3d1d862a884770dd619b2365c25905961d2c82d853724021d2484a82cd000215441608e631cbe399437682030c860d9c3b08d51199a393c2b783ef1cd216cc29a885b0d951d8616682cb00020b0472f864304b24254732874b00524cdc1fd8e6a8e971734302825d04c237523a4cea104ba39b2310cd651b1237445958db88c3f458c3df42f5885e09e63a4843304f2187c17a8435095a2cc217ac61f04f2334c0818107052a10d425789eb0b3201dc6a582f51b9a36a42cd825b1afd187e13c84b104f2334c20f8103020e0a4414a8597095a28ac57c89ed00ee352c17a8c0f1b9a21dc1fa881d1b6e0e9c8a342f584c236a213cc41f052209e43b082f5142a2b1456f8f1901b21d3431087bb10ee1d2c52242f58ec209e4148841f0c3e21c443b886f0fa6207483984af1582284c25082f5228e2b54521838718391d8621a876084f30a544e9843504f21d8683a8adc84f309e425791b684f3334c20f8103020e0a445608adf1426447c437907304f24444105825d13511d2e40e9285247d1d2618281f88b77152483585bb0e19170e08182ae8897043c3218ff888831514225436d86da1102140c5c305011cfe2a990428e3b07a44a440e781ce427218ac71f062913f63ab84fc83630b34816405980b206c215cc055218d05ce0b982b88dd307ac6f643c5878a40c2366c55311cd05d600b81748c4b074c31246cb8a9a37aa2e2c2970b890c5639583148bef10d42cd901b21ce17da362c50323ad1aa618082d689fb1b4c27e459b820e099c2cd862d8f664a1a2cdc26700710f9e7638b371c2e062474742e981e64164995419b860a0a8208dc11b0e921d2c546411b95be1d44548409ba15247e42e5400181361b2c72e800120be3b4c114819b1d2900061748ed51bd200041308ea480031b2c72e80011ace089c80e86cb1cba00046b3809b1d660ed41748ed5044e3a54354862d1da60b0480580110d8a39c408d85b10b660954761817b07ce10642cd411b8002359c08d809b1d660ed41748ed50aa637a41be88010ff621943bd8f9d1d9e01c462483eb1d8518b60008d670d9618b2354c09b1d6600046b383b505d23b542a9825904c609b43548e708d97026c75980011ace0ed41748ed50aa6191473886cb04b209b4354c6a91bd11b2e3228e710002026c01c819b0d8b0ba476a809b1d6600046b383b50aa637a412f86a88237026c759802902351aa63658ea48c8b098c07b463587a6024c362907c8b73200c28784b5259d0ba6322800104de00e404d8eb30002359c2dc8ed303b220043bd802905d6438480e8dbd00220ba407486348b7300046b3826f0b7200e4326c42f1b7918d65358e708137026c129c3c711b5026e04d811b8002359a04dc09b07ea3b5204dd0951da60fdc6f4809b045a3a5204dc259004a0bac131811b203a39c465c87b70ef20fa476183f313223b3a000cc971da6300c01a90e11daa000408386352546425414f82a30a7214ec7598273222a0e941e182531d7637a44da87f7202a1d9c63c8e71013603dc72e9051169608a423f8ec91d2a0d7c7fe4635992e3b4c01a90e11daa152c12c826304da3a947388de90c9a18d435486cba1562402326c26d1bd2098c7388ea504b2325c769803521c23b542a583c907863acc75d90ab0d9a26d231ac035205e015c75d8c971da60ea43544253a12a066c54186351cb9000601a90e11daa325c769854b0c2a342c1d286cb1d6619349518539000239c407b8e5d04a608a474a4253886a414c12982930585000601a90e11daa325c769854b0c2a1c7400086e91d2a4074160825d0a362ce41858863202a08f2374c71d006a438476a8c971da6152c30a8d0b074a1b2c75986e90c9a10d41758ea504ba2ce4431901510be09cc14d8761170a415238ec03521c23b5464b8ed30a96185468583a50d963acc2da88e704ba3a92374c5b51bd242ac12f88e68d970f2468546a991b63aca326c25904c609b473890ab0b6a239a322d0cd1bd1166e20d83ef07d60f7c2cd463580623a5480582291da5066e1f78ec320be3b4c8668ed51e023acc752819b0c2a19146b383b70c691916081932c8c6b16cc82f8ed304da00a431a88e704e609744a88e7083373a94136810307de3b0c82f8ed3219a3b54759829f04e6066c1db8634833709b408182a306be0c1475290cd1daa300c6b39055148e066c7678a770e1e1d8c37888b08c6b22cc3fb822b202a397407b8e7104ba2132316c22b1cb916e613783f500ca00e42ab862f1d660ed46018dbd0b5218d42dc83fd0a420fe421986d30b373b3c53b81ad159514ce0d6894680b73454112805b0ed514b69a384168883080c90a43b1a1b60b8a157c26d133a0b2c13682af032e0674523803886eb056c14f4355a1ca0cf462e434185fa) (q (ReplayFast.packedGroup 6 0x154408a866d110a22043ff88650bba16cc6ef8c571d51045616580d9059a000408a84711d510456165810d01b20b34000811508e2377208ac2cb01b203e416680010aa2002437685b30bba218c1608bcf0812045458e810705724a8c877904b05ba39d472b8ea704060b6a16ec02d12f20e9404042b98596036400480f9059a0004160826308e239d413c8e64822b0b2c08680d901f20b340008009058204542388e74822b154437685b30bba219c42d86670d3a21a43ff877906d6080c13c90470ad20454322816f0572353c2b78d628573009462482b903b215bc72b42b99d5e01d45be416f8aba23ba08ac6ed0aa2399416e8b7d02de0e948c340d9821a0b34165800100121bb407c855101b2045413c82b90b6643a46a88dd5004a1774434877913220fcc73542b9859a0b2c00080f90012036413c90e91cd1045616682cb0002036432182030082043400480f90aa20b0403f83cb21d204546ef8ebf1cd23ad42da8cb906d215b485741158c86080c376855106d616cc13c904702de15b473340d9a1d20b2c16080f9001204346eb8e79059a00042a886ed0b661774434877906a2218c80a8bcf06d6397c65f8c7904e6180c06c816f0676394415c90871aa639dc012856d022a0f4a19dc00906120b2c160810d1bae03e416680010aa21bb42ee8863202a31e443587e510d21de42e683f3035a1c3c73e818f13d20cec012834f041a354c58e896286a30f2c6a9802513220fcc73e42dd9cbe39a416e8e64821b0fec08642dd86ce190c10186ed0aa216cc668904710ce216c2c7866684f31bb42a885b5168e218c80a87c705b905be73f8ebf1cda044e1858cbe821b0fbc16682cb0002002437680f90aa21734160870f022609a404c88ad02de14bc29885b31cf23af42d782791d5219b499b810d10fd05be089907b059a0b2c00080090dda03e42a882c10bba21a443387ff10b605bc3218e7d1cfe0d442d78e7486a30b34165800100121bb42a88477061b0de42cc866882df03e416682cb0002154400486ed0bba219c42d811320f617343878269115a22ac33690470cce16bc5dd858d0b12275421689f282270b341f782cb0002002416081130b5e05ba16ec64316a105be376855102de09e465f830b1cea11dc73e42799d5211dc75e416f9cd611dc732411387de0b34165800100121bb407c85510b5e044c32185c90cda39a473290f31101044e16682cb0002002437680f90aa20b0473a8e5f1cf239f45a38fff10d2219c25a84b70ffe216c73d837910fa1d841d280290c76354c083807b08a504360018b2e80130024136810d00120b341658001058239cc32190951d2e2bf499b876a821b002401d82cd059600041608e730c86080c07c8551163a04340898e9b06d605bc80590ef1d4239542b790470dd61daa0b7c26d0011044e1f78008821b00241658bd90b6216d4731826902dd002600491150596376c0868e97005a00241668001058239cc32183a5079a3a848f38350821b0024075c3c911b500261658ddb059a00041608e730c86080c07c8551021a398c2da80eb1d2e002407481130b6a405463c827305ba3a8413c8e550ade1ea41b583e91d350b761e386390336334a004c2cb01d63a5c6ed810d1cc6022c2da8d57004a0b3400082c11ce6190c10180f90aa20c3475086cb202a31e413980091caa0b6c74c83bd11b50b6e1b48570801340542b382cb17b20b04739857905b600241b68bad210e0b7489f8e9d0c6e18ac28f80190cae4be448946cb8b6a044e431889d02250c3601286430456395413c8773241d09e680a8c7904e6421c74c83690ada0f4a075c2cb1bb604347318d57004a0b3400082c11ce6190c07c933701d60c340458551076a370c076808b0aa216d4012887b12f21f2c36687f70dce064c80a8117a2be31e2086c2cb1bb6355c01282cd00020b04739864301f21544119810d21d23a5c99b80eb04c642ec74d85b3011a045c076807712f21c943e54117876a370a089c3f31d3d0436165830901d643a474b40eb8596376c6ab8025059a00041608e730c862f5c5ed80f906ee4cdc07591e718ad03ae3fb88010f8e1dec158800b0226043408b916b01d603b43cf40f9859a0b2c00085510582096436580f91ce6080c32190e91d2e0d9c13c8ea1187215746ab863923ce308c1da92730fee1ff434e885b0b4e19b42b485d10f5109e616580f917b21b2c12c87491aae4a8c29c827902df05bc5ca4279859603e416680010d961d246ab90e91d2e15446ed802d0eda0df41d282c304f202023b6c2cb01f20b3400086cb058239cc10186430c8a39542b790e91d2e0d9c2a887f70ffa1ea442d85d123ce3d823a4c6450456395207cc6cb04b20b2c130909526ee191407c8e571bba480482d8eaf0a722e540b7822b1ab103e6365864504b24ddc13082cd0596000416080f90c861d2207cc6cb0c8a09649bb82cb04c20b0407c87499bae3944900905b1cfe14e45ca816f0456354a0d0c66d1df2224a07cc2cd0596000423882cb01f20b3400086ed0aa219b444287ff184503e613086cb04b20b2c07c81a11872480469d41a1a6ee0b2c6b18de501fa414c82e816f246903e6365864504b2425416682cb00021bb413082c1034234ec6e98035254615bc29c853b01f211a6083905281f309649bb825502f61d24234913d089a) (ReplayFast.packedGroup 6 0x7340e581bf0aba1cac2b9926b0a92106433081251a7a101a028c22305860a54028807f01010146165822305860a5482990d1006a0d1c1af807900a2091c04083050d8a006c2158351006a01e40298e4080ff0f241618223052a0204215803500f2014c1a3835f14de098c12383050582106403f846106362d6c7204351889e303434991c686771374292408f83c6023a19cc18d0312391a19ac6ed0aa22aba15cc47508de3eaa158c47303450ab65fa80432079036606c85310b8d096e0c4802b021e190c1858cff026101fe111820704b2008c00182c1059a0b2c083905d04c6096c03f851b0406043c1568e291f323ec478f802b18ae022c1b387f70eca010c88b42ad821e0ab41588f25249238da158d0b3005e154c43e87f710021fec80a879310ca04c42ee8189065636bc71f42ad9e5a39347eb830b268a1edc851407f8446098c103905d04b2008c00182c1055a0ac42aa82b9021e01fc37683350616112c87e8e3d0f9a06243c88832866b37ec0c48f270e6d01fe321802f00fe0e9459942b98aaa0cd437682b91f0e3c1a19acf531c1a02340c4873685731bb470e42b18562380c7a58f05005606242a886ed20890ac632182b11e4637dc2a886ed268a33a2158c5c908963eda156c107006a0ab470f8f971e6e3c5c0158551160a043c321808b048e435c7c788e11dd50ab60328367005e40ac3fb88010ffa200c3bd885b055a3cfc7008f391e062c142e391f107b231240c2909f1fc646ac63742ad820e043c8fe8c9700f2389478e804317e909ae2aa810f0c862f1a12dd1e708ea11cc28d8f251c6e49247e54247806a015c81d423f9e4a09747e54223844603f401a82090a7614e458e90ef05960fec04090550586414c868842d08560f0c0fa90cb235e0c1414f817104aa2e6439893548447088c2168d0a844744540838035041214e401182cd212a0b0416582c3053e0c14829822304aa10640bd9133185e028463884068447041c01a807900a6434458e90ef17321cc456481a18856209a011c26f0046158400182c1059a0b2c6de859b0bee117c86690b705ea0fe40d68d49044606846d68d9f1a8a361443a8da6844735ec69f8d811aea21d46be41a1928e259412d86e31a8e350459f8d4c823705cc123410d80ea23ca03fc4cd119d008e0ab8002801301c447a4003859a000c004807f0ac2008c870826f001e0c1414d83011b7a18cc07d8bfd0512088c7c292a080ff09ac316400980060c1416183010046002416682cb00020b047408ea31da23594321854d00fe425412c810d0b5e43a46f38e6f004a0c2c15688411d9a0fc4760410d8ada15bc75c8fef1cb501fe16682cb000200241608e810c86000c18282c31aca008c34e8eb1202e0432001c07f059a0b2c0048023000606840008ed10a9a359475182c11d0241742d783ef0a6e3ac480b8ec1005208ac72d86451cde0c2c04a85b706fa1fdc80a811b047e0b5410fc273043d06861658003001201fc6b28de7004a3a8c1608e81059a00040d0909521d20964737830b055a0fcc76642ad8dde063c4f4877706710686004807f0596379c0118ed1000635940d0826301ee40a20d0c2cb00fe000c0118009202e3ac46b28025059a0004768854d05823a0475181a105aa046c22241a180021534758802506fa0c1c7518e811cde0c2c3fb825b202a428c76088010fca0d3c19a818f07d63b3208dc7c704562cf472d86451cdd01fe32690cd05963a3416582c10046000c2b0826f21c2003c020862d00fe00241668dbd000210d42fb82f5060e48bc16a8e731aae3a5c75084330c8607642a78987023648f475591e70fee06843e384ed0dee0ab203fc3a51ab636f431982f5082a3b842824003a16e000c874800305960024166800105823a0432180231da21534737909504b200d403f8eb90ada3a8c185884107d23b02001c02300120b341658001058242dc7408ea31da23ac44d686430d460ecc89b91eb209e21fc001802d0f8e0ac46f3900d061239bc08ad07904d23b2a011c023022a18c432685ac822b008c318855d060a0c04137862d022a43b44178bfd0a0904563188b2307121412025c471074e012a011c009059a0b2c00082c11d02190c01182b91d620cec34e8115222a359219dc02319a50ae601188da822b0ed408640238c720e9416682cb000200241608e810c86008c34e83050586359408683c71d61043689b927280470b2c0048023192e3592011c009059615748728e5b0b4e15dc75c804f0ad20e94166800105823a0432183c71d6244dc61192730fee1d9c250839080130b34165800100121bb408a80f9004611c406cc5510cda3be462b402381f2045406c810d059a0b2c000855107d6378c23b8761266e221401180290ffe34ec1bc8107074a28c464b8e3881f30b2c15c810d1bba0b3400080f900120b046eb827921d2375215cc2b905960b342e6800900021bb408682dd07d6036216ec1ad0e1e3adc756899885b7098c85d42b987d2036208ac0d9021a0b34165800100121bb407c8551058214c43218dd70bba21a43ff811518ae0ae208ac2cd05960004160864301b2045415cc3e91ce9045616682cb08e2000206cc10d059a0b2c00080090dda03e42a882c101b2045429886430bba375c73a8869005a1ffc238887c822b0b2c08680d9059a000400486ed01f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38047028e0b0dda16cc33482bb0d3a185456840a9800640ac400877b005e004402882c10312361479e8f39011a01c4057822b04be3b743228f02810f40ac3fe885b10021e4c3fb87c708fa00bc1b38203021e190c6818d1304d647ac7b083430d0a077c09e86e7010e17443d481250152097c10987db22b104960b18195173a3894053c7970ad6477a043c6e703be058c0438195173a389471087970dca34d2043c1df0d92058c3bd8367010e029c092800d16ba368c6d480cf20fa185c69a408782c602bc9078c49010e456464d87a2824b029c033800c812340ac3fd88650ffa216c400877b0f261fdc3e3847d005e0d9c2038091021e20cc689826b1a920c247118fa905b63c6c12f920f00ce2fd2048cf591e76382403ac261066901ae01182cd0022236c4d6805100060b0416584db0e1e01ac0488063035a01d423c838108c61ff4087885b1076146c09286eb02e9049679f8f5d1b121bbc1db898880eb018c26d870f135a049423d80751f2e3d2c377894a80eb11ec03186eb1296262479b8e031b0e098403a8ca8824b146c7cc8e371f9609842a3894704c63c92048c06b00460b3400888db135a014400182c107de0244092851b021e118c7e48fcb1b763ee4378811302ee3c920bdc023059a3f2c37880511b761e34432901f047e05de322822b1de9049646d806b07de024401182cd002226b4001847b0dde049401783810ffa216c41d81758cd2053e25784f8824b000c01180510022236c16689ad00d60fbc048847b0dde001c1608f430582008c7a580511b0e3d24377800308f60b3426d870f04da049412e8f050c8a08ac76f4125803a16644ea400784062cfc4a58643000e009c3368db91b6236dc42d85c90b6635ec29a856f0c8a35ba048c023059a00444d6805100060b0416582eb012204947cb8f3f244e2caa048c51b0b263e640878dc5220501ae01182cd11b6014400182c105960bac0bf8183031a062c0c3812307de024428d8f991b5a3ec4101810f06ce00bc6e2887d0fee09b408192ef010a01aa048c023059a00444d6805100060b0417581251b563e5c7d68fa319563cfc6579227004e0d9c89180910406043c32192610fee054406a869f0f8e1e2468187d304560b62092c01100a2000c16086eb024a361479b8f391e7a009c2d983b7028f28f42ca90fa824b1bac01182cd002226b400182030c86227c43f888511021ffc432902b1f2a3e441b585b30f52162c2eb4123831606340318e1f1c52389c58f8e0081f743a479540df9c464d2479d40a1814206340c58e24814334447d340118c72004203fc1571a81018e015801a802300442bb855d200d00462ae905d04a6004202ec08d054d00762a88a5e8037009c0178d46802318e400886b50d5e0c0418280630aba006c00e820921da4ddc14d800f0026037c21781090d3249ac0d48289029e048c985401d8022006c16586b500060b3400e82b1114229dc217810901f649ac8008eee803b006c1468bad0582018c1318319040a0b2c95380110d6a0c04182807f00a2008c16682eb0aba10bc34c926b003a074c0a3401d803a1c3c4a187d519c601dc4ae401d89b64dcc24f849880370044180830500fe018c2c382cd05960bac37482a30f1e066c04e80a10b3e106400e805d050a4e0c0fe831d003622bc26d88a102490076008819b00fe0c1404e80a100460e9415182c1040a1ba434e855d0b0e014400182cd05960bac00e85f9217218ec0ba8a7707d6183c83188d922ad05d60ba815702ee361c6dd8d4704b635ea0bbc02f06f6413c3fb851b1b0235346e89015197105d60ab899e803b00440cd807f060a0274050859f05460b04102878f0d6a1abc2ae82cb063a237c09492f9003a471c45f40a187121d5204fc2a1013a0a22008c09f0aba169c2ba85ad21ca496c19e807f01420d1c2178011040a0d841318147104d0046104801104aa0a7c14481d102cf124441340a18aba439419e82c1060e48140a285ad0aba439492d842f0546081446f409f8b5a018c1608319085e027c17f809c813f008c2d682c102f6018c18c80a100fe0b2c04f83068143101c20c80a0813f2c2c862931280ff01fc182866e80ff19bc03182c1086610ac03f8319013b098c151407f871249ac2ae85a908661ad4151878f03363bbc131828903863c2a031c023037e07240e581cd00c6004400b801d013a027c0b681752016101c31c807f060a0c0495892c702ce10ac219926b11bd059e31c84db00460b340b392190a1d059e182801706024b1c35a8011201600742c382cd05960bac46f8181085e2284118937280c718e40e681cb039206fc2ae858700460b0416682cb05d601fc18286af0d6a018c24885c10a8a1a647fe84070a5a10bc21588a109b61ba4092407f839215742d385ad21ba0682031c1cd039215742c3805100460b0416682cb05d60c1495e86b50c4a01fc18e83510a924c942bc81cb0392018c31281cd037e3ff445081670866107c230840709b64dcc0bb8205038a08c603b82310f5a212c24f898f16064224580417789ae14120b3c1cb0392018c31281bf0a92059c5d2852902ee081415141678396072403181bf039a3ff421d852d07d6133c38786e1062e3004102816686a307342c386b30cae1b5c217842b0832228492586e9080e136c092d08511362c3c44d88e880ff) (ReplayFast.packedGroup 6 0x200c80a8367004e02546598fb1196a38a41f58fa5011a0f643b292cf015a03540228047009205940c287a11de2207c322914718f23c7a04ac2cd0006008c00882c10a36080c08780a700ba26b405f801b074a448c40080fb0fee405402883eb015e393471f8095012d02be1d2912310021dec0c480af04c201c405840fb86ce009c7d78e4b0b3a06247ee80ad011a0fac7ea40bf80460b34008805d135a000c160851b021e0fec07d80bf1f5e16747ee40bf80460b34008805d135a000c07d80bf07f6029c160851b021e05dc2ce822b1de103ee1f783fb00460b34008805d135a000c05380270582146c08782cb1f323f247e28fb9031a05ec53b8130817f0fbc1fd8023059a004402e89ad0582146c05f8f991f963f147dc86f10226191479240bf87de0fec00d842d085e008c166801100ba26b400182c10a360e9489187f7202a02fc7ef8fab1fa602543228f2a817f000c16082cd0a36043c231817f04da417415190390a6e196202ec023059a02fc02e85af1c99017601182cd017e3ec400180a7004e0b0428d810f0406006c0c483bb07d20fcc7e78fd71fbe11bc1b4805c817f000c16680bf01f616bc1f9833881f716bc16680bf000638a40c583f31f5502fe00180a7004e0b04166851b021e080c00d80bf0b5e38a41dd83e907e60ae47cf8fa519c20176024805c817f16bc05f8003014e009c16082cd0a360fcc723854701f502fe2d78023059a136c38786f100060b2c0d69124814f0b04166851b00360e9400880510046000c1658dad1ba2029c6dd83f707e61c3c6a48dcb035a450a053cdcf0a96043c89188010ef616746e583fb07d635340538dbf04c202348b540b391b63e5204ac25d0616025411e409988fa09aa03fc07f031a0624722407f9c4e062c7d4406b840626cc193904680370044028802300060b0416688db135a01ac03f801b0166061c04c81891f263cdc7cb8f991f2a0fac101810f0c863e441b5808d0b664694775800d10321e9c1ec856d081202fa006c10f04061f3c0068d0300920b547f78f8e8133000c02888db00d601fc00d80b302fe008c1668011135a0b04092870f1f263f047e28f471f8638c437682030c860fbc7da836b0b66044c3e48f211a2609a404c91a106120c9c19189cb0522093a092c00300a2236c035807f003602cc01182cd002226b416083fb07d638dc71a8e1f1c66380c7168b810406190c1b585b30f92340c68982d5064e411c2b7856d1bde049471541879b6a367c1fd81891a8d006e015802700360fec6da40b3859a0b04001802300a2004446d806b00fe021c0598fc31f8e36e47a583fb07d6080c0878e3503073edc1b5808d015a060644391fc824b15f403040b3859a0b04001802300a2004446d806b00fe021c4d682cb01663e4c7e08f470dda080c32180f707de3ed41b585b302261f247908d1304d20c245ca853920f103de7c98e31035a09842a3894704c63c82059c2cd0582000c01180510022236c035807f010e26b41fd83eb01663e446cf8f371f2a387c1b5808d0b66080c0878643015a20643d383d90ade15b42048eeb017f01847c740b387f6008c028801111b601fc059825904c238cc6a389ef01ee08ac6f740b387d60fec16682c10006008c02888db00d601fc04380bf1c063d0c04685b3087e02ca05fc2cd0582000c01180510022236c035807f010e26b41f586ed015311d400340878a363e647e28fcb1b76080c08783fb07d6009c71b8fb904c2151c1b5808d1e4a02cc322877324663bd203fc06b11b60044028802300060b04166807f0a36080c08780a9015e04941fd80871f563f746e580bf019223f412e8f2b0c8a05de1158efa824b0b34001802300a20044035807f0582146c101810f11b602a4057802f059604940d68fab1c8e05d61308547128e098c7954125859a000c0118051002201ac03f82c10a36080c08788db015202bc1f5812502ae3532092c2cd004600444d68051024a36b46df8261011a0ee43e5412580060b04166851b021e080c0178023002226b402881251f4a3f542a38f290c8a08ac77b4125805e0d9c04680ad10020ee443d40ad8ef602b2057c02f06ce3f847ef8dd103b20fec1f588011c9a3f5c3bd808d015b003403380ac815302a47d88fdf03120fec72640a982fe146c0878203005e0d9c4d6808701220fac05385931c5236b47d29123011a1fdc400800d1006011c02483d91de23e7c2048060814f062471f8e4b1a9a07643fb87fb202a219453480979bfa19141158df281230ce47d5408780760fec3878fab1fba372c1db826d02060ca404b91a1063101fe1b3806b00460b3400888db135a000c23e902b0fee20043fe87c70f26216c03f80a507f60fbc04382030c8620cc6818d1304d647ac7b08ca31f4e3e847d486850d42077c2d98ca5014e1ea2043c023000640ac3fe885b08fa00bc00882c11eae3d6479d8f510dda16cc3348595057501fe001902b10021e4c02882c1010e20cc03f800308fa40ac4008793005e04c400588330ef60144160916b015a02441308bae8123014401182c100e23622043c00320561ff442d88010f261fdc3e3847d00460b3400888db135a0b04043809104d647ac3518fac81233cfc0c48e0c810f0b2c16080030046014400888db00d602441f5902b0ffa216c23e802f059a26b417580870152)) (q (ReplayFast.packedGroup 6 0x6a03fc4350116398c113829d1ca901ee1d283b707563a842a18e9880a3014485b8d5680d728c474c4051808e01367508003045a3a12023c26f008b325c011c0030071006e1138e5480230a6c17a829e801b004446d800c802300341e383c904ae000c9159207145d0036006826f26ed00369bb800d0346004400d8023194e34a45b9802904da098c1638bb7188e31842a3818905a22fda011c01b000626f40228b548037004400681a305a20b1c166826304da006c6238bb7194e34a45fb8c61005a482200dc26d006a098c12c854f008e00b4011804d003632b2026c257009a08a4628404d937a321c9048bd2808f095c1148b968047095c1148c308023004410887270e5e1c2412b834906960d34136826317362e4c5de8bc1171a1bb41858a068023098c00681a306a6004401180472446481c6434047868e0b0a011c03504b2008c62382711a5e329c80886ed10c6387480a8bf719720b146304023805a09641a68347003630cc62686ed020e0a8430a852b10d21ffc1be83a5075228c461d401b820e16d412b856f005a0d9c0ff834906960d341a382a10c2a17647ad86cd10c618ec1d283a9202a01ec518801a8023068c016800d06a61c9c397870904b200440118047169e25b42da8d7312f1011e016825906920d1c0228c4704e234bc65386ed208a25e40bf810c808b08ac12b402384ae34a41158b7880230d4c12b80e90022008c1158d28804700b412b822b188e34bc9a58ca680370afc64c8cb918b100460168b4f16f225b42a99174801b000c0d1800d26ee098c1378259005a095c105873903ae1c9c1a58735068e18e48f1809f01d2004435d82c7085e3bf42bb8b63147231b46438c31016a3142008c73903ae095c10583470c7216fc04f400da0be000c12b8b97044e2d02003c55d102d000e0018007005e0114006804d0dda11f400d83a50022008c166835322461ff442d8f610a620aec87d82c100a2011c3fd8865066a098403585951c160fec7ab406b8dda43ec23e91230ffa20ec0c6814e809b000c028801100360e94022800700460b341a9800d008e11f401782c11e7a01ac298863f0c8201343758146809b361479e83a5224620043c987f71006405479d83fb07d6380479c804d011a0f6496784bd045620c476e87c10c8a444463c8f0280d70b0400180510022006c1d28045000e008c1668353008e3cf489187fd10b6305a023d1230ffa216c40087930fee1f1c04c815723fa36a2006c2cd0582000c0118007008a006c1d2800d1e7e00441a991230ffa216c8fe8fac801b006c1d2801100460b3400383530006448c3fe885b10021e4c3fb87c7008a0144160809902ae3622003c04500220144011800305820b34006847b000e011c4d68f971b723d2c377818d00fd011e01182cd001a136c3878045000611ec165806b0dde011a03fc027129501ae2d78003000e008c0288dab004e0b0479f810f00223eb4022800d08f6136c03f81310f2222148fe400780460b3400684db0e1e0114001847b00a20b2c37580070b5e06b404b8998808f06344cc85af0359001e022800d0dd61544001847b00a2008c16082cd0596001c091806312963cdc0238e02800f000c00682c1004601440088045166a0634375855108f60fbc0038d87004e035c7a2806b10d2219c3c8883d10b604c427b889f021612d431d845280d70b041f78003004601440088045001a11ec2a8801b166a063437580071e8616cc216842f09b60b2c808825904ba3c1415191a120f207d4472931d0a7214740d2400d801a01ac2d783fb1f2501ae00685af008a01ac2a6800d0046000c16080911e8e3f0c37683ef1f6a021c0898309022a3c82048c3fb0019021e2d9836b0406190c3e48d1280d7003400885af07f63f02006c0110006021c00680a100d60fcc7ca406b80060044050804500460b040c48e331c160254724400d810e014400182cb001a029c02280910dda000c0c4854d05820b2c9af8e030406043c32183eb1c5a0dac2d9806b0f9215bc2b68d031bde38ac16a8fee801b021c0488051000602a40318f931c3e01141608f370c86000c087820300a2367c2a683eb1f220dac2d9808d234a3bac00681808153014400182cb014f0fcc04bc1571a910246011800300fe2e44001802300fe0b2c1f98f32810f011400d80510046000c16082cd0596021c04883bb07d20fcc38781ad012e39146e48f591fa23f340158203021e0dac046847500920a9a04bc6ed08ea266204ac5510dda0fc471d811321d237e2048c02301220fcc7d44091808a1544022801100060b0416683f305723e9c85a86a301bd021e02882cb1be2000c028806300460b3400889ad008a0b040438e031c6a1bb423a894a810f000c0288063008a006c1d2801100460b0416682cb010e3f1c3108fc31e96080c08783eb0305021e001804500ba008c1668011135a014403186ed05820b2c04383eb01523d0a043c0f71e8d017613085b3011a40448b9878a808b0144011800305820b34165805d017e01147cc8fcb1c6e0624043804789b61bc416e4045817e008c166801100ba26b400182c10a36043c02880450246118a022c0bf0006029c01382c1059a146c01182cb008a391c0d68fdf012205d47d54045859a000c01180110582146c101810f014e01744d680bf00360e9489188010fee) (ReplayFast.packedGroup 6 0x99c5bf85190a2e03fc157800104f61fdc3b3838d1852010c3608d3084f700bc13a42678a32145c024838d100e204c13d8267178509ee28c851700920e343b387f7100e204c01283d91a1209d41f48cda84eb154c1be426787aa099a138c5190a2e01241d5838c84d745e4295426787de342212dc61f111d095e083825b04ae0a54217843314721bf42fe425785ea096c12b828d210e040c21a82eb040e08142179009187e053c4b786bd05a20b1c8d4827684b70bac01c425785d644a4081842f051e0bac4529253058a46a211ec2f9152507ee17c895a8373179c33c88a31191058684882a0829f053c1d987de829f053c1d783ad1b6d053e1ff8fb280e701cc0dc807304b608f40b082f313f61a440a790b082c308c414f825b047a307c0fd8a2100e60bac7a68160847b096c3af807305d62e1451382eb04b6255c17989fb118e28148488a210c1a0a9407a41b985f22822039c1b9144201cc0b0c4ad142101ce0dc8a2100e628240b08957083210b450b8a23047a136c27684e1144e287c369924d04cd08f6118890301a606e45108071220105860dc8a2100e628241188161047a10b414f423d98121b1413841618462240c0f381b9144208f429288490f06211c3ca825b00e628245da89fb027a01c413580a5093a28740b08fe30256095a11ec74d047909ae118890300e206e45108a670479095e50b91a9206d06e60398a090372035451341b984ea08c448180d30856284405f843114461d048c140738462240c0f381b906ae1fc43c2825704d628440398fe304eb106c50b426b8856095e51084ad1422095c20c8a1684af1d44118918b120508f62168a228373096c0dc89ab065e0c8411e8a27140a288433c86d525721c2a0dcc2750fe21e143f68795069e08c448181e704d6288c13d8a2104ae0a44508807301e6332c0dc80a502c204ac0c4895703ee43fa148c27b0856288213dc26b14461d3c13a87ef10e61fc442582311206079c12d90f509b609bc94b8a27064a47443788a05143e472c89a8a1684d708c4481826b04f628842568a110846462c50b427b84ea1fc43c282311206079c21b8a1100e63f8c2138a1684d70d3c12d87510e8a2884513826b04ad09d61a782311206079c12d84d306ba415c51187451442289c11e8257135609ae36a85ed1979096e135842d04b509c651384df143d09ae511826b267a2882135c25b04d6108450b426b8462240c45c8a2484cf08c414f425b944a12c450842579412281494483250a16289a11ec32f065a289c2858956846308f412b8a21046210d411e82f91446134c3f78873087228442149121142d095e11e84ad085e284211ec28d085e10d4219823d04ab2c3c127c4ad159d08f611881e905f210d4118923b0fde21cc219823d069e093c566841f05f62af42ff88eb0faa2e7c2c3868f15a619e45c5424f846208fe91d87ef10e610cc2569121083e2bb211ec231085e10d44ef874f0e3a1fbc43989cd224212b44eb842913b908c617a822388662a8c256842f150d086e2ea911c84270a3401c400da2ee16140064211a4fa3b1400041dba6de1c3a0ebc0d508664632006c00d0b75038600680e083a700347af41cf801a0d620e6c00d0bc1036e00680da838f003463141c5801a37820ccc00d033106a600688d0834b00341d041a3801a0c520cdc00d26d506560068bb0830f00342e04183801a32020c0c00d17510016006800482f700345374177801a276a0bac00d0af5053e0068628828f003439d4131801a193a092c00d0e59048e0068520823b00341df4115801a076a089c00d039d0436006811c81f700340e340f9801a06a207bc7d5094e127c58040df87be1c4206cc48d196e13945fd8b0c81af04ac03d40d583f62e9205fc1e7227102d610b829a815f160410d40ad8cf60cac4db40a9854a029e331807a814319d433e854881332fd49994097821e118a04ac47108e60002048c6ed01b1021e130901080ff099c5bb407b80060b4a035c06b075e0e9c6cf406b9f1e0ed46d0404d80363a5c026807f00a23a8c00d80f91d0a01ac1168d5680d7013400d83c91d2d013600d88db1d2d006e0268d570036435c0268d57192e01346ab803500363a8403d83a5075201aa03dce551d4201346ab807b1bb609b4043407b803601346ab803525663a640288ea30aa600b41be87fb10ca20043bd87f70ece39542b7804d1aae2f5c5ed804f0722024412f807a8123398c13180878452088c742407ba02a00b42b7855306ce16d481f8c7923de483c1e98bf5168e185c30c827503c21a1c0a08634809b0ed40288ea30aa601346ed887b0ff62194400877b0fee200c3b3808700522f5c5ed807b1d3616cc04683d918921cfc66883db0f96034c2ff80ed0e82139c0b286c703261e5c3cd881b105a1dc442b88730822442c24291e50c4501ee0288ea30aa601346ed887b0ff62194400877b0fee1d9c80a808700520f4403d8e550c8a398c63c903f241e2d1c13980d10c021e943a0908704f63a648398c41170d021e0288ea3010e19143a5804da0be0132043ce5500f7000c1138e8480373c5474b8435020e355c03d80511d463c5474b855300360964074826d04c6376c68b8e6280ff0f1c750401b8036000c742401b886a3c5474b81071aae01ec0818ddb05ea0144751855301d201fc6e186050c8a))) (q (q (ReplayFast.packedGroup 6 0xdc02a80070a320c5466486eb25b620ec4338769186e0c9c84084fd07be2bc2193d2fb07be4bca18ac315063b0c2400380370a320f6440a883b25b600fc46d8cc90a32145418e84fb0643106c575431d8a2a144c584850116261bb464a4317961e45e44964309807e001c160830908e2236c6644309806e001c23883f306120c561f58cc0861314642d983d91006218c0438c94860f098464a42ff8a32145c1c942fb926e0bb68bc8b2885bb00fc46d42c188da001a158c08d0a32145496982da806f01541588cd5000e0b0401b8cef05ba34ac1f4855b05da341216ec5170a260eb43518c7518510b0602a800708da0b7201bc05505623354160803716f50bb604680550562335401f85190a2a0bb2160c0550562335401f82c085db0f5c40a883b25ee2ffc16d82dd87e63482160c56700aa4bdc0ab8bfe856300fc02a80070aaa00b423882d5057234ac682818d00cf019c677418d80aa001c23883a7119e1fdc3b38271222a2dea033c51912a6104c5bd83b5157900fe02a803f00ce3354016818d19de0e9402a800708e20b544678d2b0fee0f343b382ec80cf01541e383c91a562dec1168003191100fe16e8259074a001c28c85170a260ac41dd83c7079200fc03386a3096620944148767100620e461483d925b60bfa033c5190a2e33ac5ba8049071a2024403883b10260f6496d82c0807f116c236803f07e6343201fc46d007e14645b28b7516de30a41f88807106a2da201fc46d08ea146428b802505820f6495b8811100a019c1c68be5007e0bea17fccdf07e2339217dc51907b2200c3b9901302fe3092160c3f307d233ea158c007074a146428b82b1079a0f0417d8b61197601241c68809100e20ac40983d919820c2428b851309661a9c0ab8c7305962f82158c0070aa20b7412c83a50a32145c1588ccf005a063413a92e519d61fdc3fd8d010ece21941c5852f113a0b02158c2b1000e0e9428b851305fe2d841e18107197630a43518809105612cc23a846d060d0c2623683eb19910bfe116800318e50b7617d805505ba425466a42dd85f60e9428c851705ba0bfc18483c7079233ac5ba8049071a201c40983d907d23402184cccf079a008a17fc3bb0782333a16ec2fb000e0bfc1dd83c316c20b7423a8be102be0b2c63942ff800e0bec35183a50a32145c28982ff19760c24259882510060f641f48cde8613001c23683f319c90bfe35183a50a2e144c6148809105612cc23a846d05fe0f24083830797c233240cdc19b21a50bfe2c39095079d0ac60c683a5000e1554972802d00aa0bfc6828cef056211dc1f58d2085ff1554972802d04ea1fdc3fe8767107630a466f83eb25ba339217dc00708e20b72176c27116f50b7628c851308560b6620c8aec831b0e94003855525ca00b402a83c10536233c0c687fd1a56340441d92db05830fac68e429b88e2001a0c6c007005a0a6a02ac007031a0fd41608555074a173428c851307da10b41fc842f0856106402a92e519f611dc57642d588e20a6a160c18d074a0ff428c851717460b041e683c116c232ec024838d100e204c1f692d719810b060c68007199e1a8c215818d0a32144c160882f0d7a106457c42c1885e063213dc107168506360c683f504de0ff4003856107f20b042aa847105722ecc1618bb90c5e09ec6118c3916850b0e28b85130d460ecc25987f916ad0b0628a85131746332423692d7102a20ec27982bf831e32520c6c18d07ea0fb41fe8007175633045f482bf07f233ea02bc057217d0afe28a851305da11dc3fb87fd0ece208441d844309e633dc0bf82bf19be09c497e8b68857f11dc01685610536340431792ae831b0fd41f683fd000e1454289818d057e330423e82c08537145c289829a857f001c1fe826f07da0fd416a854d031a0afc16c82d50a9a063415f82c285b7145428992d4831b14542898ba308fa0fe48158bb30ffa20ec279818d17390b5616d82d517462eac5dc85570c5e0fe48158bb304f71fdc3fe880310760f7413d8b8f0dc62dda16ac2db0a2a144c16a8cc105830fe48158cfb05821ff216dc47d05b311ec1fc8cc885ab0b0c2aa82b88587145428983f925ae4bac66442c183164ba215fc47d05710aee28a851316d24bb45b742b9a5ae203c66b42b18752233c14ed04d18510a6e1d98ae9119d0a463ae933084f7145428984f084cf11dc23e8bf280ab1c6c28c81b303761c54289892920c22bda003c26716fe01540038d3707fa0fd41f68bc319b6342496b8811100620143fb827103b233cc69885770c5e3bf2133d11500ab10640038d37219a2f0c13783ed0c6610ac28c851313b21454579856107f210bc240892902e202ac4c640078a32144c02a82671a120fa42098cdb000e0fac2158d2508d62bb2003c05504ce342420980070b9a146428a8513157e2b0427e83eb158e34943788cb484cf001c1338cdb0aa64b941ea8bc310261fec8918103055e0002133c05501ff0eec46d400780aa0e940038d31074a099c5bf83b701fd099e1d2903100ab33cc02a83a504ce34c41d480fe84cf33cc02a83a5192e2dfc1d580ff91b6336a02ac26716fe09ec3b387f700aa0f2c07f428f805a09d202ac055185634c41148003191d01561338b7f04f61d9c3fb8055237603fe66d80ff136a2f0a13dc0350a32145c1c68c29008634c41e6902e81ff) (ReplayFast.packedGroup 6 0xbb2028c5150a2601f400dc71b0a3206cc0dd87150a26006c5768419083e107418b8acc8037006c02a807500a211645f7405180a2006c03a80370312119c64f40518036014428083f907d602c401b8075005a1464289898d13262694070841d134217540d3826708ce33da00dc0510a020fe41f580b100ea1464289801b131a264c4d2841d04d6268200dc00700a214041fc83eb09b600dc03a802d0cc61c6c38c87150a26006c9798b13083a2c3c03f81890dea225c4398c9b00ae0ae42a7861a80ff015401b8075005a2fa402b8bfe8037014426184c5000e14041fc83eb0162015403a80370a2604bc5f48bff25ae20643dc82c725fe006c5e88261197226e41318bca80a301d41bb80510a32107428980b1131a0a6c02a80fe80a302c403a8377000e01fc12c829d226a10641ef841f080e157c0ca8481235a13440e58d1f0ca6182420b817501ce121c4a28a370ebe259402840e784b21c640db85170a2629e497189351642039c11a8a2882eb157c37f85e502ea152214ec0b10a32144c4c692f30536015403a8377260101fe03f80b100aa01d41bb85190a26107c4c6829b01ff4c04979407f853a01d41bb80ff08760f7c20380b10e3606cc0dd87150a26014414d807e80a3015403a8377006e326c02893010562328a07fc0b10a32144c1d2841901fe2764137818c8537015414d8036853b00dc03a85cd016201541bb85190a26101c1ef898d25e64c0414dc189031e2fca0c6c055006e2ffc0c58d208163015474680b1083a05fc03a85150a2606341f585030a1a2ca45968b0904d711cc0d3c055006e01d40168be917fe1754133418d8162107c20e841900ea0ddc38d8515036606ec38a8513080e0f7c17d8ad881c3015403a847317fd02c628a85130a322bcc02a8fe480ff260c47c9179134101f628c841915e501d603e8075074a236a03ec0e1199201d401b871b036606ec38a807f19aa32540c786f104c201f441f883b0ef6219c13580b080ff03846648037000e157c0c68b61004a0fb466092d710322054319877b1076069c03f8c3713d232520d3c5150a261b8c15f84f4831b444c03a40e1831a001c01b83eb198203841688be081c314641ec88190ef60234183878b192901d60708419053600dc02a807501c2069c28c85150a263f94579429b885603820d3cbe1085614642898419053626320b8c4ff02e207dc0d340e180aa01d45f0803701c20a74664818b01fd0a7628c8515053a106c27d8abe853b0384289807500aa2f8401b89830537062464a40e1a5be015428c851501c207dc0d3817104f7106c55f40e180aa304428c851503761c542898ad9158205c407081a7124207d47df8a8c80eb01541f981ad00e9099e96b9023184901d601b83f300ea03fc0c58189194503fe28c851304ce10ac20c898c80eb09ec1f48be925ae2044402807501fe2f9213dc00704f60e145a4427b87e60fa4003838516de11bc15d42678a32144c4be841b130506361fc8cd48207156440b407d8a2a144c0c786f109e900de01b8b8300ab0b44003403f8766153c1bf4037806e2ecc237807d174601545dc83b3007e2e9c0ab8b4307860c9a02ac103079a0152081c07d174600bc01b8bb308de01540818ba7074e0c9a081c9531756015c5e48bbe80fb001c1c2805582ae2d0a01bc03707e62e8a01bc473006d00fe14e8510806f0fcc5d1802f07d62eac1fc8057177d001e081803f006e015403e8bbf000e0fcc1f48bb324a22eaa081c07d007e00dc00383f308da2eca03ec3f7007d01d628c851725a100fe01b8007007e040c03a807d1746332423d82af17c101f603a8103007e00dc003847704ce0abc5d94075807e01f403a802905ba01541f7818d1a42015c67d418d800e15541c087fd1076015428a8513053613c43778cae80fb00fc01b8055000e2e8c66a818d199101d601f803700aa001c03a8ba319aa332403e818da4a20fbc660407d80ea00fc1608cc880eb001c238807d020600fc03a818d055e2fca0c6c055007e34840178057065101d603e8055000e09ec017829b16f600c41618d2b079a063403a42c3800e00bc16a427b80fa040c02a827b055e2ffa13dc0070aaa4b6c161883b0ffa0de41d3827b05fe0abc5a442ff855e0f145f2427b855e2fe203ec0070aaa040c01f803700aa2efc5d98b4308ee4b6c41b883b0ece200c3fe83d506f22eac1d2807d17120bfc5d382c312a62ee2081c309020600dc13d4309807e00dc1848037000e0c74196847702062eca196c029000e0b7402b829b06530fbc67d429b8aaa0a6a18ec03700aa040c5df430982062e8a16ec0070aaa00dc02a8bbf17660a6e83692da80eb31a4677405787aa203c43e403f806e015400383fb07d62efc5d18bab0aa216cc1ea88030fee218c14d838106f200a45a18b9d2022096461c8bb9048e0ea45d3403786120b7400380370aa20ae401f8075063a0fac5f483270aa20ae402b43278a32144c566841b1579015e1da83a716d2015c66f431d805a15441c087fd10764b6c41587f70ece2fcc28b851305863474165831518fe2dbc35383b5096501d60038037007e0c2416e802d0aa20e043fe883b25b61fdc3b3807507d60b0c68e831502ae2dba18ac3c5020e01f467282ff184101d6016855107020ae43fd88650ffa216c03a8c9a85bb0b7418e8cc10612)) (q (ReplayFast.packedGroup 6 0x34647a68b22801f003c00b821522910bfe36b86db21524c947de42efa24620043bd81890f16002c88141e399b2331a054c0a913ca0bfc24e89ea8153277c05484a513d502a64ef80a923b20c32054c947061227cc0f189c7015226bc17788e313d60bfe4ef84a708562742054c2ff13e20c244f9894703c6271c63387eb10da1fa43eb87f10f3a277c98480a883c7078c8488305060d0c2618483070ea619e418a89c7060a1aea18ac34f0c0e078a186c4a913e10c26347830793e20bfe25489de83c727ac25289de8153251c4f984ef138e1d144a681e313761b241b98c6f0dea04ac05442fba57a1afa178c53b0a8a15042ed8be285db12a403942e980e203ba15ed26305790b761308e8283f7000c21a81fa802b1d4c00a4271814a09c2117c2f9045d05ae0e4816a85b703f482a42d58d261102140c62b05010ace1598bf0858711f476c41cf8e3e3c2a0b6c559039d05ae0b6816a84cf000c13340db81b634ca160d35b225d03c607891b3036a4b14422421b8a021c3208ec11d2075079619981e509da175410d87172119096e0ab80b8841b083412d42bf88e602e215ecf131b750aee36491968573232c13b8a3a8113022434442b18a6e14fc10b8c5c802b19dc00a401b8c56006a153c10721a10a766588e2f0fa90a6e2ae81230b4d01be8da824100dd09ee46287530cf21ca42ba840084eb043c15342718256136c0c5853283a747e4444419fa1f226020c1d091030501f63ac8557033e09bc14f85e507f201f42cf92b5002a3bb20cfc36503864244591819f1199060e17a875906ca0704138826f053e3ef40c1855f2065060e2f281d306de1be413a8183104d09d685c88270ca635a2138c5f5036509ae15b807a84cf085415e41fb885a3ef2056c0ad03f508d606191a881bf037c21d41d987d20f3a0e6d0930245071e23a83e48303369c7d3822d1ed1053601580271a89001626184c90916001463240ff983a409c0c09237029a2e8491240dd83de0ba2062c02b031603fa05cc23501720fcc74340b9846a02e41fc8e92817308d405c83fb1bb102e67428261005a0ddc11a80dd1aaa325c748826704ea03143fe87fb168a216c432800105a61bb419a8cd10172100a06ece85005a0ddc03281c7039a3a442ae86390b5215dc74483ab01b90736130802d0aa607643fd87750456073211ac2351bb209c4743802d04f63a4c2a98e8504c209aa13dc26f04f606cc748427ba16e355411a8dd904e23a1c0168e8f03b220043bd822b1ca6191473089e91d0909c622f90b51d26094c748854b046a37640758d55004a09ae11a8dd91d1e3a141f381ad0de2251c82282631cc108d61fe823484cf0edc1d48d55048e3a2211ace9304da417c74883ef1d1616cc1fb8e871d1e154c603800112d21bac11a929f0b2e1654893423590d2219c3ff885b0619073672986451cc101e601a919300f1071e1d28e87156a037601c80c584b209bc13682631d263a146ec8e610aa6240205ccd0f1d1502d63568187003502c644583a30afe0ec203fc2eb016a02c405a85ef0bca17ac03f867905d61e1c604859b26b210bc5918c3f0a0902d603f850d252d01fe1758c09038e14343c380c500fe07348c291cd01ba02e47f681ad22e20b9405a82c90546178c5b8407fa2ee01fc45141cd801e005c1cd9148838f0bac3c38888837b0e1c95841bb8baa29920dbc241054506ce61c8038834f069c22e84731b65069e6ac84591abd01f603e836e832b4c2c329919c831b08542f441758d72092c348928082e30e9465840ff85321dcc61240e78ab2048c2d440b585ce302405a40e198120a8a058c78726dd01fe38283fd05a206b203ec6f90dfe07340e34007800e0bc203ac00720f9019e003901880af001c0de4055800e215a028c6bd196100de01b8ae1130613bc5664037a69a25fc569401b8ab204c42a44007800e417400d40078aca001a00dc05107d6014402a807500ce006c1d983a7076a2fe45f289531691006e01b807d0036146428a827a806f0154033805700a201d401b807f17f20fb45ff8c570fee1d9c0588be504e2325c5a440b1800e0154033807f17f2156403e805108264c142bb8449186901fe03a807d00ae0ecc193406780fa006c3b1805700aa01d401b871b0a32106c218806702e20c9c4c58a9501622bba033c01b0862106c03e80670ec6014403a80370e36146428a9081157e2a5c57a807f016306241d9907680ff015c03a803718ae1ff441d85150a2613cc36c8c4280fb10ac00d406780ce01f41f6805080fb015c01b8075005a14542898d211a560634981803e80cf015c02880750a2a144c1f68d21031a13cc41d87fd0fea0e9c033405780aa01f403a405180aa01d4028805700fb11cc2358bf280af00dc028805725ae200c3fb8811100a205441d805500ea00b403e837b074a0e9c1da807f17ca0f145a4407f85620c5415d405780a2015403a80370a2a144c67d8be900ae062c279883b0ffa1fd44f383a7076a340466f83c5057501f603a80370572153c02a8d1d05b62fe2028c01b09f6014400d85190a2a0c8202bc05500ea11cc5f440518036015403a8037000e01445f492d708b2200c5f7841b07f21fdc329845317fe2fac4da801917f231945f2405188e601d200dc01b0a2a144c0288ad90a322bcc20f8937036606ec38d8715083a) (ReplayFast.packedGroup 6 0xb401c825916a615642e6855310fa101c3fb880107a218e405390150ece1dec1d283c1083210ac6c8807d21ca35ac5a5838f20a2365423f848322fe02e40c585df164e1cdc06981e70bfe022203ec03904b2167c35880b5050241a46bb82731859004e1f983c707d2365c6c98f0f07ee0fd405c8d431b3611bc015818b011a00e412c8c2500fa1dcc6ca8803259e4aac25a801323fd031608187e2814f15641f480a70fc615dc0ad85a8814f18e405383ed1b35029e6c7828f0fee1d9c2ac8c3f1ad6383c42985a9022615dc6c88b4b20a2365423f84cb262101d61f58d930c72156461f8d6b03fe363c14787f71006023496783d90b661fec43288010ef61d9c2a9802d06ce2d4c70788530b52044c01c85690aee1b0c12c87a91b221f2c624873f19a21034205804f20a205940f087410eca0504343807480fb0444062406d80da01f402b80e080fb01f45388057154624b45898fbb0fe21e140668057154624b403e8a7116263eec3f5886d0fd21f5c36492cd00da023c8e982a5014e033c33182af00f5033e37980c913b9029e03e8a711626015c9668aa3125a3eec3f487d723a60a943f6879500da1a7404780a70256033c7f68b5f1492491409e8d22819f29c43648fbb0fd21f5c18891d30fd621b483987f10fce1d3c0f688d511ae136c0dd91db214e298c2e786430cd6140c43f8169202a0e543d4884d041e223a053caa3125a3eec3f487d723a60a943f5886d0d92023c0d684db014e429a066c1b5232101b602b8aa3011e01f4538892d132633143f5886d0fd21f5c3f887850f3a058c8b681ed11aa235c06b8b130d92456463782a5019a0644095810f00f6198c37988990b9e01b2066c99300fa29c402b8aa3011e24b466287e90fae035c5898c6f054a456411987eb10da45b405280cd24e2426406c818b15da000c02683df007a208c53640cd89122774052899300fa29c402b8aa3011e33143f487d701ae2c4c63782a522b208cc3f886c90fd621b440e916d0d3a17342e985cf0006081c10282a104e631e43da885b23d623b458480f507be067c536406d8e9e450467c80ef019a033c11d806d233503d6047874f067e24b446a88d715da17fc62f80d320ee015404586470edd035e02b8aa3011e01f45388993198a1fa43eb87f10f3a45b406b80570545035e33c81630bea4a7465e84db0d8643ac06b830e80fb24b403e841915da034c02b892d15464b0c04740ab8dba42a203ecacd011e015c551874f125a07b41cf8b1b00e62bb40db820b045d015e0558305030614f404780fb13ba0a2c0398601036623143af83050a7a060c05580fb13ba0a2c039808f0c0206cc35d86bf01a20d140389067037e4aec4c9807d26c22c4c9568acd0e864664538805716021aa45a68a4880af1b240b1813f0286015c52487dd020a03d20d9c6810d221a3c524925905e6083207dc53d257602ac2448993060a060c03e875f011e03ec34780f70a7a4aec0558489030601f404781b3162610f416c41b3860a0c1a07dc259118a4d84589929b0baa10f4584916915da0bfc07d40ab860a060c3af808f01561a3c1118073051606cc35f40ab830614f495d807d011e0894039931701560c1406886010e9a01c48b080dd2366161c3d581b9160d089629e828b0f5614f495d93170157060c04780ab044a01c45334225830614f404784db044a19e4184870e844b3244583422381a2180403880dd0b0e2bfa0c1c53d125a060c24e892a830714f4496808f044623fc14580730c021d7c18292bb11ee060c49984ed00fa2bfc2c3911a84474aec47b853d125a060c49981e5011d060e29e892d0cf20c140c18bdc81f701cc30880fa811f088c0478aa5044a093e0019090844b41fc1748b0f044a2a941828255162e19e40c1824e84ab089455282e9161e088c4978255132a078407891b313be21241458783053e01ca183c67903050ba6111808f0a7a2a9212ac255161e4764571825508562c3a12ac255095e4aec58a429f81a2463a12acaa5044b088c04740d7854a035a111c433161e12b42178ace811f0be4497808f04aa07b40388225161d023e17c834f053e265404782e904461e0c3f78882853f24bc17c81ed0a162c5c3a2835d0fe21e1414f42e9925e0a7e14f807103da3f8a14fc41b15dd023e17c892f03da0a7c3c187ef18ce0d5c047835d162e0c8c58a873d188a29ca14fc2e9125d088e4978071154a0be458b81ed04462c3c12a8225a0ae1fc43c28419125e3f8c57742238156277c8ae8a73064610ac20d8c8b159e2bbc3f88785258106e60dc8cf0817f02fc074c223122d02fe31c8aa50b0e03a405f8aa3044a0f1c20c8a950bfe034c5b6910d2656136c0528877103a103c1e88c7b080d089631c80e9044a02fe31c8aa50b0e10ac20d8a87152a17fc0698307093e02fc54f877d0f0a206c43b84111ff60e1c55492b103822e92112c22505f22a8c2568a86844b10ec20480710b0e089412a88c322f61fb2112ca95154612b420c8a868307060c7a0401b8c6e006a03ec1df03d6484a00ac01500fa4dba00ac5e50bea0a7c35e86f9002906de0db8224862b09bc38042fb80ee247a07ec75f05f500c607e803126a105ee0e581c302f50c3606985ff01b90c26182807d156103c627680f081ff03fc2944307954e446454340178d1614ec2a09071022a)))) (q (q (q (ReplayFast.packedGroup 6 0x149488d88430452165c83991111509035e256842f0479033e01b82eb00a210cc17a923d017a02a44aa8a0f05e627e40678a01234e282c24a8230819f46cc422886d0f3213b419590ad0d92058c3068373214e174c38991f6806f10bc028843305ea48f405e80a9019e00dc06b84a3047d035e06684ed09d62aa2067c0a9017a1d34028843305ea48f4292884910e6033c2529372819f148c2528230817b02a421a80bb894a023a054c2f5083e10cc05d8a9901522adc3a080a1051a283405e82eb0bfa10bc546859720ca21bc839849f22223cd455540bd886628343a08433085e2a342cb80770f5e419205dc41f0152230c3f788730fd241cc17c84330142096421780bd01762b0205ec42f0152033c0288433247a041c2ff912111b2493c06b8a13248e4444521822b0179035e14680a0819f10bc062c433196102a621a8433085e1872050c42f086a02a405084330c3902f61808d8c81530284028842f05ea10cc21a841f015203142ff80bd0b2e467c9b440c5818a2762054c41f086629fc91e80a90e9e0d6c89787ef0bfe21cc6078ac0815310cc53f8107086a2a342cb807701524a849338da8815310cc546807714fe041c6d540a185ea10bc21a80a901b6014405081e509da4c8c2568a8e814310d405080cf12ed0286219923d086a10bc20f80a10baa035a06dc42f178902a605484ad1a7102a60288947086a02a48d984ed109e1fcc63382f5085e107c4df89c10b2e1c1a06bc0db01ae251c19781f1095a25f206dc0db095a040206dc1f1095a2b1a06bc4ed06620b02067c42f019a033c0f284ad1525033e25689be819b12b44b840bd9efe273a050c32f219212b4276898480a301440018c9280eb366c6c780751a85018e33d8325136d014603180bd00a206b426d810705ea10cc217825726e602840f990df1e2a081414e92f100060afc126406384ae02f402881ad07f20fac050810704b205fc78a8077019a16442cb80030172430c6838d9300c63e6a066c0031b31028605e8051235210bc0664051886a014421780bd019a3fb4359801905ea000c77e85770a06136c78a8433020e4354050825711524dca066c435020e02f410280db02d63bf2028c42f0866000c1688050818f494c1aa40ad861602b2062caf70baa2bea05dc0bb237d030658384a526d902ee2ff8601143102d63478194815b046432540ab84de00e2053c2e520422d7c8bb894e8123022c8cd8c78810311f4048406b81e61df43c1907310920cec72140338c721a6200dc03313c640ea002c75f0032006c00190670382070c035800505160a4c1c48efd24d601ec45282890346048a002c00300d644540fc800506ea0064001806b052e1a643af855d023d01ae0358019003601ea035c081000600642d281f90036001403583031815020600180190b4a168c2cf875f20ce06fc0fc801b000a1b7418f808123da092452840818b4a01ae4508056803715741658639046e098c137875f10f207e401e8019000a404c02b8b3b232a047c22b83eb0b95001684a83050ebe156c14b800502ba047a00cc2d10032000c64b80a6803300141638018800b001431c833d0006424400d40198c720014001855906aa2222002c6390009003e30080d101b9001635880050006419c0e081bf2122003c0088879052a1ab4331867900ae00643a1919900d60f04248406ba2ae12944cd870326da058c3a0832b057500662ac85a922fa129407b4005801e0044137800f054210bc46d800f054215640088081085e16a42bb841f0d62039c21980c1020e1ab408480ab080e1bec0e69255000a006403587d481571ac4040800f0542004421780e7083e10cc23083eb260e0b4433c8107000600640f14081801e004413180808143095c3f140818ab202042d4800f0542041c00882c7040a046a040c00f05421b7408982c706361094140401994ba12b44b5400f8d5a1ac40018559003202840898131001e445461f85a90d3200e410982e70aee07040e88289048219e437081cf01bd003e00c800f0101028685c8285149d003e00186ad001e29f401c80c7017606348a440818032325c16380030072167c04086ad05c609dc1428177040a1142040c6ad0d62000c2ac80b5030e0a1432a401984e61ac42ac82d120be06c412c8263051a0a2c040801924d630fc2d480e70d32027c2bb81cb038607446418625058e0c640508a39040a19e495580ad00d502863588003002602ac0b680a1098e0732055c4d907ce1cca050c1cd11e212d47b390051e1900660d8826305a2006406282870b3e156408992f90d6204c435681b1058e0814094844d0782065200cc5590d5a167c05081b104c60a34040828b05a21ac400192c7050a4e0c00c8113026202ac97c8455019a28ec06783c7034d033e16880cd0cf626dc51d8155009a0c942159062819b000c05340c58c161d0a053c0b902ae004a040c08116ce00d486893710e85028633890b90229022649e84af127d006e2ac8827121a006c05086750aee15cc2479354803715644bd894f0036169a03ec0d30bfe41bc89d40758db235da009c03904b2004c6c7905f1a8600b403e83f907d6366c6c98553011a16cc03a83a508560a3c3e589790fee05fc37185b880eb01f41fc8d9b0026417c6a180c500e901f601c807d04de366a03ec0131b1e365c235905f1a86) (ReplayFast.packedGroup 6 0x23402e8d9d058e04f46c1405d80ba0072077c56f0a960fcc0ff85cd11b60b141dd83e91b0636446c983690b660b440a98d9d003a190c1309046802f0e1c62a40158cf2005405581431169005633c80150cbe1b3c368814d0d6e160c00280370712005c077414d8cf20054283870e828702ac7ed40138006004a0a0c0ab211d04fe1329386827b080c13a4109821200da098c2eb057104b672c8c5c8103098404040aba16e02aa00ac63300060052094c2170151048e5928fea808701c406e4041a206043c020400da4be003200bc0170085002e00b800a80f3005c03c406b802e01aa044c0170111046e00b817a80af005c02b406d802e01b200ac0170029046600b8160822f005c8ad4115802e0bea089c01723c1027600b809c813f005c04f4009802e0022088c0170551042600b88de820f005c3e84105802e1a5a081c01714f5040600b893a81f7005c49240f7802e468207ac01711b903ce00b90d881df005c21d40ed802e07f2073c017121d038600b890481bf005c48a40dd802e249a06dc0171241035e00b8932819f005c49840c5802e244204cc0171271025e00b89068127005c4854067802e23e202ac0171211012e00b8918808f005c48d4045802e2472020c111025a3d5478486d91c0d00fe034822d0039008e0628290803b00746cf802307ea36aa011c02305a200fa011c0031b1a010403486ab0046369c2e68dad0e1e1af4627403f803a367c85a8045009a05340118d49003a367c1f48da31a8a369c02080690a9609c47cd82630095008e049801d8006008c0208069008a35140168055007e1fec4328d8d045235b4023854f0c8a09bc6bc8dab003a2ce202ac47308e201341688dac8047078c3468dab1b1a01040348047008a35141bb8a810c8a008c025c01d1af1011e0228d4504b2011c6bc825f1b560fb46d1804b1b4a0154346804c80ab01146a2804100d2280c23381110fee0a6402a404b808a35140238d7904be36ac1f68da304b2363402080690a9e012c3fb8803184e12d4346804d00ce0fe46d38d49012e0b1c6c24067809a36b417b92371b0901561fc8da6809701146a2802d008201a42a7837724860df2023cd8d008219145404045808e010403480031b1a005c157804d07f60fdc6d38d9f008a12e46d640458d4a0112023d0cd1b55011637582c28083161c5ac80031b1a010430a804504b2006482f804704c636b46a28dab1af21a9c2da80551fee334c6d083a5078e367c01689b5009625e43fb863d0c7e1d0480a80670c0231e202ac055008a098c6bc80031b1a00640238dab20be35142ae80410c2a3f646d68205002e00142de82a1013e237c021827301ca08e463c8c650cf61edc6d086eb0ffe369c4da809387e6367a02ac04504c635e40238dab20be351402086150aba005c61f84bf078e0f040028d9f1b420754150404384c63272020c019008e36ac82f8d451b5a011412c8263040a35e42da804122ca367a020c471128100de00b82a2803b152c12f85b5040208cc2cb858b0b2a00740498d9f0a96161c0528098803b186430b85950b16165c2a5858704be02942da823316b200dc32186470c9236b402a889105a21594026814d021e010c6cf8003008236341f98a8107d20072021c97917aa1bd201bc0030b2a162c2cb854b0b0e097c04585b5046636341148a810086367c0168037051e25e43e587bd0fee1f6480a8c6f1879010e2a580a5008502660018d8d1502010e1f4804281270d9c85e828e8087159c02083f3003b35146d1836b1af216d42e682011b4e024c13980431b5a1bac223801d208e3ffc6d2847b0c7612d486a804c8087368c1b58d451af20b44163804d1a9236140cf814d021e08740218098812716d463c90050f6e405443185dd113a139c2718dad18fa036a011c6451af2024c6a2826d0045024e2da80691b3e153c0168b390d9a218c1d2809311a6200c6d18c5300c100de2a585970c2e0a3c01b888f0f61031600c84ba8177035c572800301764244547808f05f203744c28cdd018a13bc06784fb1ed1037657191d90175035e571867901ae02ec219850703b5035e06b80bb81762b7206dc2d10099033e56d8ac3019e2a3c06bc53d15c5033e4c281df09ce05943a2833118ce005c3f889230f0a034c5f68fe302a2229a062c1e90e8a1b8c1a78cdd06b61fc44c2884b2366106c56e40bd863e0c64163824a8167097413c4069817a01a40ac804c81270e9467388d280d302cc1d282d11f5e03140678da9002e0abc71280251a363eb409582eb1502191478e8f8d011616d406b8f9506ce2f9c1478ced006e1f2c4bc87f701da01a437390150126045c0c940d785a23ebc00b82af1c4a0fcc67a82c51f4e3cf4065c46d183502ce05980cf002e0abc71282d11f5e03146d480250195033e0758f95002e42dc7d68553055e0b447128faf005a032e06582c51e79033600b819a81970bac3318cf508e248448f540c58aaa15447ca83f51f5902f60018f6a810b1d1c033400b8016021482080ca80f3098c03c40ab800602aa054c0170541025604a8dbb08ea3562050c095225900de0168958802f10bc01b80170cf2031200bc003085e005a028c28f10f6350a00bcc93018a00dc00b827b13ee00de050828d006e0be401b805108660bd491e80bd0152033c06b842f083e033427686010e9a)) (q (ReplayFast.packedGroup 6 0x15202ec0fd07d6026a00fc03500020b342b2802d04da0b44029801916ce3e041238469001a098c1b890910156007c02e80fd07c6026a02ec3410d3607ac0aa88450f320bcc0ac8a3506e6258200fc03500020b342b2802d05a2014c123846901d60a9c131837102fa04741b1801f0cfe10642e2401f9c5e015c952801e801b424405584db035a003406c84db134619cc07e90a91c5e0f8c02e4053800200b401a82cd023615945b38263013a006404f860b025a074a016cb45000100460098bcd017201448824001805a00440018053187202ac8e1801b05b6000409182dd19e9014e043802d000630e4075806500a62d9c00d8051014208a47794053805a00460018035041214e45b38469054e40ec01b801101c6044402981f52521021e016800318721af401a80ab00ca278400880372546424429c8087170a07d4391811d16ce189a043cb11019e023c4cb811701e2299c58c84db2526126a000c0b90d4e0002016c0350006046c0438b67005a015c8ca809e805b00d4234824700062d9c131802d05a62dac63b81a0810f000c131802d01d6228432d803502522d9c2348405010d04a607588a114a601ea016c26d006a2d9c131824708d20a9c066801b1fda3fa40018207005a424443c8b850e42059a016c09d0212182c391814d23f200b48e7882680d74424035410384b200da04cc07101310396072809c81bb0914305404384e60272015c02b047a2f1457086df0057037405d802b152645343f8878503ce010c7f18103158d007652e801c82072f1420d8ae0805700ac5e28ae1060a106c081402b808600aa081c10315cd01d603a8128817701d405d40c780ea031a035c07500d5015e03a8056811f01d4047406d80ea01b20aec0750535046603a811882b701d425f415580ea0cea04fc075013d054603a8354829b01d47ec410980ea0422081c0750205051e03a86b2828701d4602414180ea2ae209fc07524d504f603a925a825701d44d0409980ea026207bc075156503be03a8a2c816301d459840a980ea295a052c07514b1027603a80a8802301d4008403780ea00da006c1410eb21944006403180ea00c2045c5b501150236835865c8117154c81a887c810f3fc417040818826067a03ac42d00e901e603880da80eb4454001861280bb462406c4051857e004a027cc6b070500ee0588fee80630014054402ba22a002a009c00b222a004c01585c3006209a407b83fb085a2d9c82e8079027e027429c8627261900c62e180b9222a0f0c7b883a5006a0fbc136905d150607ec29d856502363b940088f7d0512071c398872b1eea0fec01890c0805b24348e3402b8016004c709802d00762d9c7729115085a10ac0558f7b07863dc41e68f79074a00d400d8469054e00ac084804f08fe31dc71782d520a241fc22988070b2a12d440989a3134e3ddc1f58f72809f209c35e805724424d02015c73123f200aa01dc00b222a0f344fb842b01560f0c01a882708d20a9c63b82d5238e114c3908729043500b688a803b07d62d9c20c842d078600d40168469054e31dc8e38c850e624604084403b81563dec7b984070b66140c88a83cd1ef202ac7bd854b07863dc42b68369074a00d45b38ee503fe00b423f9051100a214431d919d08d20a9c3908731028e31da016cb67222a10b421583cd006a209c8fc8879054e0422015d1c7104d004e075800b8016363c00983f51b35004e0058d8f005a002c6c780a5007636740098d99009e35ac1f9802a807701446c9803b00ba02e2028c00b07d2363a01dc00b1b1e00ec02882c51b0501460058d8f0ace0b446ce864300a2400c6cc40518016363c1f98d9705a2367423685cd26ba16cc2e18d430cca01d4440403b87d2364a016c3f71a85002e00580ab1b35002e00580511b39002e0058d43007602046cb8477005900ee130801c805b002c6a1802d0102365c43e87fb10ca1ff441d885b0b9a4d7444e85311896007401d818f095613e2005c5c3001501d64328074810301446ce847107f601446ce8d4318ae1fec1f588651b2616cc03ac08700390146168800a8077002c2a980510ff621946a182d11b3a021c2d98d93007611dc046403b8aa601443fd88651a86002c1688d9d04c21ff442d833480170ddc005807506ee00ea03ac64500e9002e05c8d8f0aa6056c0408d9d002636640058d4300ea022c04e8263003a0b7413092bb03560bba040c01d0172363c04080ef1a8500ee01d80efa0be002a01dc0b91b1e12e46ce847d20561ff43fd885b10ca007419a825d0c8a35da005cd8f0016170c13680b9180e11f46ce400b9ad636642b781ff1b1e154c1b385c304da00ec1f780b9156a301c6c98d9d0b6621f43fb880110061ea43c986430c82002c6c18d95035e4b3a045c12b057e363a03acd8f027a04ac15f813d1b1e350c6bb825f0b6a03bc6ce80131b32022c2a985cd18ae250484f807522621fdc3fd8619031206140c5901510ca31e45a380d10d92409209ecd8f01de36740098d990aa604f43fb83b300a104f605c80ef1b3a350c6bb90150592360c65c801c81df35dc09e80ef017104f66a18d8f01020072077c2c51b0602cc00e408d87d6365a015cd971a860b4405c818b05a202e401586451aee0b1c00e85471b05013e6a180ef017200ac46d83f307760fa46cb8d911b26062c2378369009e) (ReplayFast.packedGroup 6 0xf40028019232a027482f8a41013d00f601983c1000a027401b80150032167c2d180ab05060c4c13e80c9007a0b144b3842b00d61a444c08b5f07d63fb2035c253258e176c0e2806b02a60302035c00700c62f7c0984033a0be006405582530b0e001403d8037000e0274102805307821064215808302f201b4019840700d6136c15b8a3b113500ce003801507a20fac01982f902a5020e9858c1d2562052c093407f8016057c12d401f85fa007a03ec0a5149a024c4ff8ff514a9012e0058ee3009608ac7c58f891e6202cc788404b9dce3b6c76b80b31dd1011e09f82631e9e0a22019c08f1552035c578874f00f900be03b8171049e0e9488a800705f20282010c2f9000d007600e88db003a334c88a896f11120bac0a7827f083632c200ec103139222240108133026a00740cb80b7033a030c7f880e501f1007601081350206272444482eb003a3fb47f4809d04de004c162820704c6067c172839d02a208541f081d8803b008408189c91112007417580cd013a04d409980e3033205247f8824301460b1410382b111de0fc451f40218042040c06489c88043040c4e481ad11120bac0179171119601fc00e82070cfe01ec1f98178803b0bac08189c91112005e44582b52252409c60e82d70732030c162820504ce06b40108d0f0be1001e00b8087006607bc00380471552474442487830106106445d8a94800f005c028801700660074003808b008e2a8463590850106012c20c84d50efa4d9c992881b22560f448d880032151011e00b8087008e00cc0f7814109d20254292408b802e021c02380170066022c04ac8490f06012e00b804b0105022e87a91b309d225ca041c4ad24c9012e00b8033083222ec9b34047894a2aa2019c017094a03a200bc0070066001c00e8083000e03dc00e80470832012c54c80d301ea040c4e28071232231543be877f070e41cc3cc806d09de125c09783731556298460e92b12616005c62d81c9246e2252043c0150039020e00a8ab6808f001c0258071008e021c0018001010617f2043c007020627144ba80f7003a012c0f3807115323f8c62a8781070e1e548428c1d256217f409c914f2141020e8789084808f001c019c01d151a129c036402f828a052411a401d800e429200bcc190139001e003842b00ee01c406f4007802e47640034017800e00bc08980330116007400b841b074e11ac0748c55152900be01b842b222a142427d808b003a165c003801706ee1d74008809d005e011c1fd8527029e020c01182cf1ac6438c23989728107020c02d404786ee011a041c2410349011e041875d0836053c35b8124805f10ac88a84fb000e005c1bb8147003200bc22680a8805f006427d8007002e10ac01780be8067022c00e8597000e005c21591151b8e00646e58471017d0076003842b003a47644b8401d802210ac015801d09de2a1a00ec42b0116001c08189bf150e02740bf801100561d0400b9115025e007427d849715162a243638165005e198c8cb8a5d0482196c0438022805f0ddc04a808324c6051c86a401d86ee3584168803d202623ea003c42b003a2a44045804700222aec3a081e71636001a00ec42b222a0bf405040178856236c00e809b011610ac0198db70b2e037c0f380ad09b22a1c20d84fb150a005c01740ad8b2e35640fb922c8067026c00e8019012a02fa00ec42b003a051c01984d9015a13ec86a40ad803a026c01984d907e60064054c2bd017d00ce215801d117a00ca022c0371a4e0272019c42b0116026c00e8527038207740198db5006e00646dd875d0022106c05480ad1b721bac0228a9d093e31540de8aac815b000c2f9811e8153037c0158a850e821bac8e0401d815207dc2158527003a3c3c00186bc803b026c045842b002236dc6da8597006e0274015897109ce2a2c60c801c81531d7404d808b085613641f98db70b2e02a407f8a87092e2a22054c42b0116026c26c83f31b6e165c51c80a18006002a04dc42b2229022e047842b094e02ea043d11507e6069c16782bc80d7168c99290b92295019633a826a80c300fc771405d802635c202ac2fd00a901661f9821080a742a400c8b3a80a3129404740018002002a020c013001500d60e8805905cd00be0d38095016a4a92016c03d026d0046283801080530014669401380024452008c7570a52070c0eb85f522ee497c20d842b01aa005404f80610382124456b400d84b2098c7b18f6d1e1a00a4045400788362a6a000c3a501560004016800d00a600d403282cd00260964131801905a22f3400880b900a21fdc40090150f8e1f9401780410dc6439c177808f04da096409d8e1b1c3237fc2da830b16a2185c08782ab14ea031419b8649000d010605c8019179a098c136856500820624609813b1bfe02b470a404198260102017c065002600bc1b3826d1c223cbc786810f055900d6006802d00020b3401a806505a2046c028805704c6006404e91f916ce0a22006c2fd0019014e1638000801b0004163802d00020b34029909116ce3e0400683151496129434d401f85e602a2006c03500020b342b2802d04da0b44029801905162d9c7c0824708d200348488065003e21e4035401f806a00041668565005a09b4168805300320a2c5b38f81048e11a40068263212202ac032801f00ba01ae34d81eb00aa1064035405585e6))) (q (q (ReplayFast.packedGroup 5 0x9bc00b826304da00f403f80750026000c35e91f9058e00ec04f403d807a010c0038205040e098c1368013002e09bc00a800300a61af4163804f0076015c0398060807b010c0038205040e09bc001801704c6004c00a802700e6168405e8173010e3004084803d12ce0b1c35e402784c6004c01f802680df01c4044401784de005a023c27300dd003e139800e8063011c018408b84e60462043d0b90061020e139869480b7016c0184081825a00c203fca41006101f613992ca80cb038c018404f911a00c201ec21900610076139821c802f004c001826304da081c102803d003a005c032801d00fd005e001803d003a09b4131807d05a20b1409981a1002e012c178937b08a630347f6804e80fb00f403ac26d1b1500f600382f9040a081c136800304c600f4041806585a20b14025803b879e43dc8838081007500f6001826d013a098c139825900ca017c01e803480cb000c0058205013a098c04382150566019416882c5111601d403e810480eb000c1368e111e1a3db41f98cf51ede3cbc065818080cb000c04e8263010e085410282b300ea0a14005820704e6009c082806507d20232043c20b0006002c131808305a20b141f981530e1e021c082807119420222043c071020d020e0018034804f000c00580b9004e09b412c8e111e1a3db41f985b507ce370201ac035017100460088015196101ae0f3806a807743dc01d407d8022209a039c10500ad01be3af817480db050c006814680d722dc14f4005800a0132033c28b0061018e88a80db00e2015e17c800a809b005484888790516098c3af9067037e02f401889f500ae0134252812b00ce4c9c4af404d80ae27d4022812f009a02e4179807d06561294519404585a21af2020c2fd016100d60ab800080630274031804500e200c4182804080630274031853d05e600c401a89fc80630274031803113e9018e176803514560bb4017842b142900c602282ed0b0e00c40778cd300e2018c515830d0832286a031c0310856334a022c09d05da025c29e803501c100f616882c5009601743ad803f0b6a31e480a8863202200de4d8822d044e3bfa01ac4a500e5003e0808071001d00ce06888c10f8500b6413935521ba0e5c2608d2c801b10ac002809d001a0a0c01e803301da0434016400d800a014c00c9195006e094c1e6803d002a02ac01a800c806f027401b85fb0089003601b8021001604140a9800b17be003201ac035007a10ac0028015006e02740298019232a136c03182530bfa027401b801500de25ac7b18f6f08e201b2031c007113643240378062806b001404e80370b3e168c3488035018e037415b9324807b) (ReplayFast.packedGroup 4 0x446c36180f30d060212016c5770aea00340168152803b006c00180172122098c00e400f8082003c02a401d801a05bc2bb815b00f62dac16f88268037005c001800d0036007410382050b5604f40b7809f021215dc0e881210926068200ec017000600340ad401b802e000c0068263040e056c2d580430102222401a40178026005c00d92bb000600cc0338263058a0b443c3826f003a3e04029804a803b01f40d0401b8066006c019801d0006011200ec03305a2005c0019091006609bc00e8263040e0b147c0804b00a61d643848cfd104d00760018033007608144f1900f044202bc00e40338026000c00b909100ce00f40268047058e3e040194047802e00f4001826d00be0134131909104de09641698b6b008e11944d68c151496013a023c003002e00f413182d316d601348488c150006005c01e826305a62dac026803500b2292a01ec01700ce426c1e78047002e019c001826f007a020c2b189f50cfe0d9416383f30382029a01ec0470ac6005c03380032122087c29f80fd0079011e00b80032122019c023803d80fa209a019c01f006a015401e8229001f0bf4019800e80830144020405380ba00fc1a086ed006d013e1d28001017209341778ee2807b1804035401f803e014404c80008077019c00bc017000601140218205040e)) (q (ReplayFast.packedGroup 3 0x1243db80910ffe042c14780651ec600c40228026801301dc19883250012003c00640178002004c0018011001601dc002800700c6129408a40118002005c00c80110055006600180192122008200cc01704de000c000802100ce00a400282510032426c91f4019802600fc02e8f810dda0b1c01b4017805e0084002c0030009003e0fb910f058a43fa006c07101cd000600b80190002000c00d9091003a005c006858700ce056c1628f81001d000600d801d00ce098c001801b002e00340ad82c51f02424400f8601068a05bc09e8205040e09b400085ab00da161c137802d00de0d943ac870f03ba07040ae81a909b6) (q (ReplayFast.packedGroup 2 0xe4001801104c609b41378001000a004c00580770176334c07d859500d23e2470c8f11000e022c2578078800f004c005802518f21edc3bc87ff051e3de41f989e91f050016102801300060044005807704c609b41378001002a001401580070086005c011805b001238447b68f0d1eca00941008c7906d2) (ReplayFast.packedGroup 0 0x30026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29295 : (runProg 6 (evenMask 217) (s29295,get4 s29295 0) p29295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h44 h76 h82 h84 h88 h90 h94 h102 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29295 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5443,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1968 102),Z6164,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),(R Z6960 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3845,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),Z5704,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2191 44),Z6480,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3018,Z7105,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),Z4798,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1424 90),(R Z5839 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u102 Z2382 102),Z6619,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3215,Z7411,Z3215,Z3215⟩⟩,⟨⟨Z676,Z5151,Z676,Z676⟩,⟨(R Z1737 u38 38),Z6030,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),Z6792,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,Z7677,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3697,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5490 u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2061 104),Z6279,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6984 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5733 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6512 u94 94),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3082,(R Z7125 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z441 65),Z4864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1502,Z5857,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6695,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z7449,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,Z5187,Z712,Z712⟩,⟨Z1815,Z6062,Z1815,Z1815⟩,⟨Z2684,(R Z6830 u94 94),Z2684,Z2684⟩,⟨Z3460,(R Z7708 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3756,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1051,Z5607,Z1051,Z1051⟩,⟨Z2099,Z6334,Z2099,Z2099⟩,⟨(R u49 Z2920 49),Z7026,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4540,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5764,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2326,Z6539,Z2326,Z2326⟩,⟨(R Z3123 u108 108),Z7150,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z525 15),Z5075,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5954,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6718,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z7587 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5365,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1850 104),Z6098,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2738 113),Z6870,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,Z7763,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z5659,Z1096,Z1096⟩,⟨Z2142,Z6438,Z2142,Z2142⟩,⟨Z2961,Z7070,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z4688,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,Z5785,Z1388,Z1388⟩,⟨Z2352,Z6572,Z2352,Z2352⟩,⟨Z3175,Z7331,Z3175,Z3175⟩⟩,⟨⟨(R u12 Z586 12),Z5125,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u88 Z1650 88),Z5991,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6744,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3299 127),Z7632,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5401 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1900 102),Z6131,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2781,Z6895,Z2781,Z2781⟩,⟨Z3598,Z7852,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z5457 u106 106),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1977,Z6236,Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6967,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3854,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1181,Z5711,Z1181,Z1181⟩,⟨Z2235,Z6487,Z2235,Z2235⟩,⟨(R u63 Z3037 63),Z7109,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4836,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1447,(R Z5843 u106 106),Z1447,Z1447⟩,⟨(R u102 Z2389 102),Z6627,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3225 u94 94),Z7417,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z688,Z5156,Z688,Z688⟩,⟨Z1770,Z6039,Z1770,Z1770⟩,⟨Z2652,Z6816,Z2652,Z2652⟩,⟨Z3408,Z7685,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z979 20),Z5495,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2065 104),Z6290,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2891 104),(R Z6991 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z255,Z4184,Z255,Z255⟩,⟨Z1254,(R Z5737 u106 106),Z1254,Z1254⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6524 u94 94),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u44 Z3088 44),Z7129,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z455,Z4879,Z455,Z455⟩,⟨Z1509,Z5863,Z1509,Z1509⟩,⟨(R Z2503 u108 108),Z6702,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3253 127),Z7467,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z720 u94 94),Z5192,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1821,Z6068,Z1821,Z1821⟩,⟨(R Z2696 u84 84),(R Z6836 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3467,(R Z7728 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1058,(R Z5634 u106 106),Z1058,Z1058⟩,⟨Z2121,Z6342,Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z7034,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4568,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1324 90),(R Z5768 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2331,Z6555,Z2331,Z2331⟩,⟨(R u63 Z3128 63),Z7162,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5081 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5959,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6727,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3270 63),Z7594,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5371,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1857 104),Z6110,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),Z6879,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,Z7767,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3816,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u82 Z1108 82),Z5668,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2146,Z6446,Z2146,Z2146⟩,⟨(R Z2988 u26 26),Z7074,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z353,Z4716,Z353,Z353⟩,⟨Z1393,(R Z5817 u106 106),Z1393,Z1393⟩,⟨Z2360,Z6590,Z2360,Z2360⟩,⟨Z3190,Z7342,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z634 15),(R Z5131 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5999,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6764,Z2594,Z2594⟩,⟨Z3320,(R Z7639 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5411,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6139,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2791 102),Z6900,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5466 u106 106),Z935,Z935⟩,⟨(R Z2002 u40 40),Z6248,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),(R Z6971 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1216 88),Z5715,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2240 u108 108),Z6492,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3051 127),Z7115,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4842 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R Z5848 u106 106),Z1471,Z1471⟩,⟨Z2401,Z6662,Z2401,Z2401⟩,⟨(R Z3229 u94 94),Z7431,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z692,(R Z5173 u106 106),Z692,Z692⟩,⟨Z1789,Z6044,Z1789,Z1789⟩,⟨(R u20 Z2663 20),Z6820,(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3418,(R Z7689 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5588,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6302,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u88 Z2898 88),Z6997,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z271 u38 38),Z4356,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1260 u26 26),Z5746,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6528 u94 94),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3108,Z7135,Z3108,Z3108⟩⟩,⟨⟨(R Z484 u26 26),(R Z4887 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1516,Z5869,Z1516,Z1516⟩,⟨(R u49 Z2518 49),Z6707,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z7575,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5350,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,Z6080,Z1828,Z1828⟩,⟨Z2700,Z6840,Z2700,Z2700⟩,⟨Z3517,(R Z7732 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1071 u81 81),Z5647,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2133 u106 106),Z6402,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),Z7055,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4644,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5772 u106 106),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2342,Z6560,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z7170,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u12 Z567 12),Z5087,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1618,Z5978,Z1618,Z1618⟩,⟨(R u49 Z2546 49),Z6733,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),Z7608,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),Z5379,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z6119,Z1871,Z1871⟩,⟨Z2762,Z6883,Z2762,Z2762⟩,⟨Z3572,Z7813,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3828,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u82 Z1121 82),(R Z5689 u106 106),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u44 Z2150 44),Z6454,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2992,Z7081,Z2992,Z2992⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4756,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1401,(R Z5822 u106 106),Z1401,Z1401⟩,⟨(R Z2369 u38 38),Z6596,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3197,(R Z7352 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z5138,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6016,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6777,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,Z7643,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z768 15),Z5415,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1955 102),Z6148,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2797,Z6929,Z2797,Z2797⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z5484,Z962,Z962⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6256,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2870,Z6979,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1224 88),Z5728,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u44 Z2247 44),(R Z6498 u94 94),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3062 127),(R Z7119 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4855,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1494 u94 94),(R Z5852 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6672,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7436 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z704,(R Z5177 u106 106),Z704,Z704⟩,⟨Z1800,Z6056,Z1800,Z1800⟩,⟨(R u20 Z2667 20),Z6826,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3452,(R Z7696 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z5598,Z1044,Z1044⟩,⟨(R u104 Z2074 104),Z6312,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7006,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u102 Z282 102),Z4516,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1267 90),Z5751,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2312,Z6534,Z2312,Z2312⟩,⟨Z3119,Z7143,Z3119,Z3119⟩⟩,⟨⟨Z512,Z4898,Z512,Z512⟩,⟨(R Z1525 u26 26),Z5879,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2526 113),Z6712,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z7580 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),Z5359,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z1838 44),Z6091,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2727 113),Z6846,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,Z7747,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,Z5651,Z1076,Z1076⟩,⟨(R u44 Z2138 44),Z6414,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2953 113),Z7062,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4660 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z5779,Z1366,Z1366⟩,⟨Z2347,Z6566,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z7304,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z5115,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1629,(R Z5985 u94 94),Z1629,Z1629⟩,⟨(R u113 Z2569 113),Z6738,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),Z7628,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5393,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R Z6126 u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2776 u38 38),Z6889,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3591,Z7839,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3832,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),Z5694,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,Z6464,Z2154,Z2154⟩,⟨(R u90 Z3004 90),Z7099,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u104 Z386 104),Z4764,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5833,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R Z2374 u38 38),Z6608,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3208,Z7387,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),Z5146,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1733 u38 38),Z6022,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2624 113),(R Z6782 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z7649,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z792 79),Z5432,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6159,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2806,Z6943,Z2806,Z2806⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5444,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1969 102),Z6166,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2826 63),Z6961,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3847,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),Z5707,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2198 44),Z6482,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3024 63),Z7106,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4806 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1427,(R Z5840 u106 106),Z1427,Z1427⟩,⟨(R u102 Z2383 102),Z6620,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3217,(R Z7412 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z678,Z5153,Z678,Z678⟩,⟨(R u102 Z1750 102),Z6031,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2636 113),Z6806,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,Z7682,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3703,Z35,Z35⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5491 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2062 104),Z6280,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6988 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z244,Z4008,Z244,Z244⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5734 u106 106),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u44 Z2253 44),(R Z6519 u94 94),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3085 44),(R Z7126 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4865,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,Z5858,Z1503,Z1503⟩,⟨Z2454,Z6696,Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7451,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,Z5188,Z715,Z715⟩,⟨Z1817,Z6063,Z1817,Z1817⟩,⟨Z2687,(R Z6831 u94 94),Z2687,Z2687⟩,⟨Z3462,(R Z7710 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨Z1052,Z5613,Z1052,Z1052⟩,⟨Z2104,Z6335,Z2104,Z2104⟩,⟨(R u49 Z2921 49),Z7031,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z290,Z4544,Z290,Z290⟩,⟨(R u90 Z1317 90),Z5765,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2327,Z6540,Z2327,Z2327⟩,⟨Z3124,Z7151,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z5076,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5955,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6719,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z7589,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5366 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1851 104),Z6099,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2739 113),Z6871,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,Z7764,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3810,Z139,Z139⟩,⟨(R u88 (R u82 Z1103 82) 88),Z5661,(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z2143,Z6440,Z2143,Z2143⟩,⟨Z2965,(R Z7071 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4696,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,Z5786,Z1389,Z1389⟩,⟨Z2354,Z6580,Z2354,Z2354⟩,⟨Z3177,(R Z7332 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z5126,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1652 88),Z5994,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2575 113),Z6745,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3300 127),(R Z7633 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z761 15),Z5404,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),Z6132,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2782 102),Z6897,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5458,Z917,Z917⟩,⟨Z1989,Z6242,Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6968,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1210 88),Z5712,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2236 u108 108),Z6488,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3045 127),Z7110,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,Z4837,Z406,Z406⟩,⟨Z1452,(R Z5845 u106 106),Z1452,Z1452⟩,⟨Z2390,Z6628,Z2390,Z2390⟩,⟨(R Z3226 u94 94),Z7422,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z689,(R Z5165 u106 106),Z689,Z689⟩,⟨Z1786,Z6040,Z1786,Z1786⟩,⟨(R u20 Z2654 20),Z6817,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3412,Z7686,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z980 20),Z5504,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6291,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u88 Z2892 88),Z6992,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z261,Z4309,Z261,Z261⟩,⟨(R Z1256 u26 26),Z5739,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2259 44),(R Z6525 u94 94),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 Z3091 44),Z7131,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z459,(R Z4883 u106 106),Z459,Z459⟩,⟨Z1510,Z5864,Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6703,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z7485,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z5320 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1822,Z6071,Z1822,Z1822⟩,⟨(R Z2697 u84 84),(R Z6837 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3510,(R Z7729 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1063,(R Z5636 u106 106),Z1063,Z1063⟩,⟨Z2125,Z6344,Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z7035,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z294,Z4576,Z294,Z294⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5769 u106 106),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2338,Z6556,Z2338,Z2338⟩,⟨(R u63 Z3137 63),Z7167,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5084,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5960,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),Z6728,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z7595,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),Z5372,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1860,Z6111,Z1860,Z1860⟩,⟨Z2750,Z6880,Z2750,Z2750⟩,⟨Z3559,Z7768,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3817,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R u82 Z1109 82),Z5669,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u44 Z2147 44),Z6448,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2989 u26 26),Z7078,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z354,Z4720,Z354,Z354⟩,⟨Z1394,(R Z5818 u106 106),Z1394,Z1394⟩,⟨Z2361,Z6591,Z2361,Z2361⟩,⟨Z3194,(R Z7343 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z5134,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6000,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z6767,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z7640 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5412,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6140,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2793 102),Z6920,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z5469,Z937,Z937⟩,⟨(R u104 Z2004 104),(R Z6250 u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2855,Z6972,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1217 88),Z5716,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2241,(R Z6494 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z7116,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4848,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1490,(R Z5849 u106 106),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6664,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z7432,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,(R Z5174 u106 106),Z694,Z694⟩,⟨Z1791,Z6050,Z1791,Z1791⟩,⟨Z2664,Z6821,Z2664,Z2664⟩,⟨Z3420,(R Z7693 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5594,Z1023,Z1023⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6306 u94 94),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6998,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z272 u38 38),Z4364,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1262 90),Z5747,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2263 44),(R Z6529 u94 94),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3112,Z7136,Z3112,Z3112⟩⟩,⟨⟨(R u90 Z491 90),(R Z4888 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1520,Z5870,Z1520,Z1520⟩,⟨(R u49 Z2522 49),Z6708,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3258 127),Z7576,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5351,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1832 44),Z6087,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2706 49),Z6842,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,Z7738,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1072 u81 81),Z5648,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2134 u106 106),(R Z6406 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),Z7056,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4652 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5773 u106 106),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2343,Z6562,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z7171,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u12 Z576 12),Z5090,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1619,Z5981,Z1619,Z1619⟩,⟨(R u49 Z2547 49),Z6735,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),Z7610,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5380,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,Z6122,Z1885,Z1885⟩,⟨Z2764,Z6885,Z2764,Z2764⟩,⟨Z3575,Z7814,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3829,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1129,(R Z5690 u106 106),Z1129,Z1129⟩,⟨(R u44 Z2151 44),Z6455,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z2995 90),(R Z7096 u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4757,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5828,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R Z2370 u38 38),Z6599,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3199,Z7356,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),(R Z5141 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6018,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6778,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z7644,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z786 79),Z5416,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6155,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2798 102),Z6931,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z963,Z5486,Z963,Z963⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6260,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2880 u40 40),Z6980,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5730,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u44 Z2248 44),(R Z6503 u94 94),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3063 127),(R Z7120 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z429,Z4857,Z429,Z429⟩,⟨(R Z1495 u94 94),Z5853,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6690,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7440 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z706,Z5179,Z706,Z706⟩,⟨Z1812,(R Z6058 u94 94),Z1812,Z1812⟩,⟨Z2668,Z6827,Z2668,Z2668⟩,⟨Z3455,(R Z7697 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3746,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1046,(R Z5601 u106 106),Z1046,Z1046⟩,⟨(R u104 Z2081 104),Z6314,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2912,Z7013,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z283 102),Z4524,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1268 90),Z5752,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2313,Z6535,Z2313,Z2313⟩,⟨(R Z3120 u108 108),Z7144,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4899,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R Z1526 u26 26),Z5890,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2527 113),Z6713,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R Z7584 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z739 15),Z5360,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1845 104),Z6092,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2731 113),Z6847,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,Z7755,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1084,Z5652,Z1084,Z1084⟩,⟨(R u44 Z2139 44),Z6416,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2955 113),Z7066,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4665 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,Z5780,Z1375,Z1375⟩,⟨Z2348,Z6567,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z7320,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z5116,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨(R Z1630 u24 24),(R Z5986 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),Z6739,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),Z7629,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5397 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),(R Z6127 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6890 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3593,Z7841,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3840,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1154 u24 24),Z5698,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,Z6470,Z2155,Z2155⟩,⟨(R u90 Z3006 90),Z7101,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4767,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u20 Z1412 20),Z5834,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u102 Z2376 102),Z6615,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3209,Z7394,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),Z5147,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1734 u38 38),Z6023,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2632 113),Z6783,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z7650,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z794 79),(R Z5436 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6160,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2808 63),Z6944,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z5447 u106 106),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u102 Z1970 102),Z6168,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2834 127),Z6963,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z3848,Z194,Z194⟩,⟨(R u88 Z1162 88),Z5709,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2205,Z6484,Z2205,Z2205⟩,⟨(R u63 Z3025 63),(R Z7107 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4809,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1433 90),(R Z5841 u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2384,Z6623,Z2384,Z2384⟩,⟨Z3220,Z7413,Z3220,Z3220⟩⟩,⟨⟨Z682,Z5154,Z682,Z682⟩,⟨(R Z1762 u106 106),Z6032,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,(R Z6807 u94 94),Z2645,Z2645⟩,⟨Z3397,Z7683,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u81 81),(R Z5492 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2063 104),Z6282,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6989 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z4148,Z247,Z247⟩,⟨Z1235,(R Z5735 u106 106),Z1235,Z1235⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6520 u94 94),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3086,(R Z7127 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),Z4866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,Z5859,Z1504,Z1504⟩,⟨(R Z2478 u40 40),Z6699,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z7452,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z718 u94 94),Z5189,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1818,Z6064,Z1818,Z1818⟩,⟨Z2690,(R Z6833 u94 94),Z2690,Z2690⟩,⟨Z3463,(R Z7711 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1053,Z5615,Z1053,Z1053⟩,⟨Z2107,Z6336,Z2107,Z2107⟩,⟨(R u49 Z2926 49),Z7032,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z291 102),Z4552,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5766,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2328,Z6546,Z2328,Z2328⟩,⟨(R u63 Z3125 63),Z7159,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5077,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5956,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6720 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z7591,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),Z5369,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1854,Z6100,Z1854,Z1854⟩,⟨(R u113 Z2743 113),Z6873,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,Z7765,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u88 Z1105 88),Z5662,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2144,Z6442,Z2144,Z2144⟩,⟨Z2986,Z7072,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),Z4704,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,Z5787,Z1390,Z1390⟩,⟨Z2355,Z6587,Z2355,Z2355⟩,⟨Z3182,Z7333,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),Z5127,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1655 u94 94),Z5995,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6746,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3317,(R Z7634 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z762 15),Z5405,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),Z6135,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2787 102),Z6898,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z922 20),Z5460,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1990,Z6244,Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6969,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1211 88),Z5713,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2237 u108 108),Z6490,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3049 127),Z7112,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4838,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1464,(R Z5846 u106 106),Z1464,Z1464⟩,⟨(R u102 Z2394 102),Z6659,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3227 u94 94),(R Z7423 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z690,Z5168,Z690,Z690⟩,⟨Z1787,Z6042,Z1787,Z1787⟩,⟨Z2655,(R Z6818 u94 94),Z2655,Z2655⟩,⟨Z3415,Z7687,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z990 20),Z5506,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6292,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6993,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z269 u38 38),Z4311,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1257 u26 26),Z5742,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6526 u94 94),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3099,Z7133,Z3099,Z3099⟩⟩,⟨⟨(R u12 Z460 12),(R Z4885 u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1514,Z5865,Z1514,Z1514⟩,⟨(R u49 Z2511 49),Z6704,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z7488,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z722 u94 94),Z5341,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u44 Z1826 44),Z6072,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2698 u84 84),(R Z6838 u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3514,(R Z7730 u94 94),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1064,(R Z5637 u106 106),Z1064,Z1064⟩,⟨(R Z2130 u106 106),Z6346,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2935,Z7036,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z302 15),Z4584,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5770 u106 106),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2339,Z6558,Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z7168,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5085,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5968,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),Z6730,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z7596,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5375 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1863 104),Z6112,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2753,Z6881,Z2753,Z2753⟩,⟨Z3560,Z7792,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3823,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 (R u82 Z1114 82) 88),Z5671,(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u44 Z2148 44),(R Z6450 u94 94),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2990 u26 26),Z7079,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z364,Z4724,Z364,Z364⟩,⟨(R u20 Z1399 20),(R Z5819 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2364,Z6592,Z2364,Z2364⟩,⟨Z3195,(R Z7349 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),Z5136,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6768 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z7641 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z766 15),Z5413,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6146,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2794,(R Z6921 u94 94),Z2794,Z2794⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z5471,Z960,Z960⟩,⟨(R u104 Z2009 104),(R Z6252 u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,Z6976,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),Z3875,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1222 88),(R Z5725 u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u44 Z2243 44),(R Z6495 u94 94),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3057 127),Z7117,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4849,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1491,(R Z5850 u106 106),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6666,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z7433,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,(R Z5175 u106 106),Z695,Z695⟩,⟨Z1796,Z6052,Z1796,Z1796⟩,⟨(R u20 Z2665 20),Z6823,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3434,(R Z7694 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3741,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1025,Z5596,Z1025,Z1025⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6310,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 Z2902 104),Z6999,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4444 u106 106),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u90 Z1264 90),Z5748,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,(R Z6531 u94 94),Z2295,Z2295⟩,⟨Z3115,Z7137,Z3115,Z3115⟩⟩,⟨⟨(R u90 Z502 90),Z4890,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1521 u26 26),Z5871,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2524 49),Z6710,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z7577,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5352,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1833 44),Z6088,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2707 49),Z6844,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3522,Z7744,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1074 u81 81),Z5649,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2135,Z6410,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z7057 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4657 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,Z5775,Z1341,Z1341⟩,⟨Z2344,Z6563,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z7172,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u12 Z579 12),Z5091,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1622,Z5982,Z1622,Z1622⟩,⟨(R u49 Z2549 49),Z6736,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),Z7621,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5381,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),Z6124,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2768,Z6886,Z2768,Z2768⟩,⟨Z3579,Z7816,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3830,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1141,(R Z5691 u106 106),Z1141,Z1141⟩,⟨(R u44 Z2152 44),Z6456,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z2998 90),Z7097,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4758,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),Z5829,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2372 u38 38),Z6600,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3200,Z7361,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),Z5144,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6019,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6780,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z7646,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z787 79),Z5417,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6156,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2799 102),Z6934,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5488 u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6264,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2881 u24 24),Z6981,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5731,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6504 u94 94),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3071,(R Z7122 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1496 u94 94),Z5855,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6691,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7441 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,Z5183,Z708,Z708⟩,⟨Z1813,(R Z6059 u94 94),Z1813,Z1813⟩,⟨Z2678,Z6828,Z2678,Z2678⟩,⟨Z3456,(R Z7702 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3747,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1048,Z5604,Z1048,Z1048⟩,⟨Z2084,Z6318,Z2084,Z2084⟩,⟨(R u49 Z2914 49),Z7014,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z287,(R Z4528 u106 106),Z287,Z287⟩,⟨Z1277,(R Z5761 u106 106),Z1277,Z1277⟩,⟨Z2318,Z6536,Z2318,Z2318⟩,⟨(R Z3121 u108 108),Z7148,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4900,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1553,Z5915,Z1553,Z1553⟩,⟨(R u113 Z2528 113),Z6715,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z7585 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),Z5361,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1847,Z6094,Z1847,Z1847⟩,⟨(R u113 Z2732 113),Z6853,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,Z7756,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1085,Z5653,Z1085,Z1085⟩,⟨(R u44 Z2140 44),Z6434,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2956 113),Z7067,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4668 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,Z5783,Z1376,Z1376⟩,⟨Z2349,Z6568,Z2349,Z2349⟩,⟨(R u127 Z3165 127),(R Z7321 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),(R Z5120 u106 106),(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨(R Z1631 u24 24),(R Z5987 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6740,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3296 127),Z7630,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z758,(R Z5399 u106 106),Z758,Z758⟩,⟨Z1897,(R Z6128 u94 94),Z1897,Z1897⟩,⟨(R Z2778 u38 38),Z6891,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,Z7850,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3841,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1156 88),Z5701,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2156,Z6472,Z2156,Z2156⟩,⟨(R u90 Z3009 90),Z7103,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u88 Z391 88),Z4789,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5837,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2377,Z6616,Z2377,Z2377⟩,⟨Z3211,Z7395,Z3211,Z3211⟩⟩,⟨⟨Z669,Z5149,Z669,Z669⟩,⟨(R Z1735 u38 38),Z6026,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2633 113),Z6789,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,Z7651,Z3392,Z3392⟩⟩,⟨⟨(R Z810 u76 76),Z5439,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6162,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2811 63),Z6945,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5453,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u102 Z1975 102),Z6234,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2837 127),Z6965,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3849,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1165 88),(R Z5710 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2229,Z6486,Z2229,Z2229⟩,⟨(R u63 Z3030 63),Z7108,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4811,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5842 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u102 Z2388 102),Z6624,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3224,Z7415,Z3224,Z3224⟩⟩,⟨⟨Z684,Z5155,Z684,Z684⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨Z2647,Z6808,Z2647,Z2647⟩,⟨Z3399,Z7684,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z978 20),(R Z5493 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z2064 104),Z6286,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2886,(R Z6990 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z249,Z4168,Z249,Z249⟩,⟨Z1248,(R Z5736 u106 106),Z1248,Z1248⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6522 u94 94),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u44 Z3087 44),Z7128,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4867,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1508,Z5860,Z1508,Z1508⟩,⟨(R u104 Z2495 104),Z6700,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3252 127),Z7466,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z719,Z5190,Z719,Z719⟩,⟨(R u44 Z1820 44),Z6067,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2695 u84 84),(R Z6835 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3465,(R Z7727 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1057,(R Z5632 u106 106),Z1057,Z1057⟩,⟨Z2108,Z6338,Z2108,Z2108⟩,⟨(R u49 Z2927 49),Z7033,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4564 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5767,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2329,Z6548,Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z7160,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5078,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5958,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6721,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),Z7593,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5370,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1856 104),Z6106,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),Z6878,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,Z7766,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3814,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u88 Z1106 88),Z5664,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2145,Z6444,Z2145,Z2145⟩,⟨(R Z2987 u26 26),Z7073,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4712,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z5788,Z1392,Z1392⟩,⟨Z2358,Z6588,Z2358,Z2358⟩,⟨Z3188,Z7341,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z630 15),Z5128,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5996,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6747,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3318,(R Z7635 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5408,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1923,Z6136,Z1923,Z1923⟩,⟨Z2788,Z6899,Z2788,Z2788⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z924 20),Z5463,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2001 u40 40),Z6246,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),Z6970,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1212 88),Z5714,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2238 u108 108),Z6491,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3050 127),Z7114,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4839,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,(R Z5847 u106 106),Z1470,Z1470⟩,⟨(R Z2397 u106 106),Z6660,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3228 u94 94),Z7424,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z691,(R Z5172 u106 106),Z691,Z691⟩,⟨Z1788,Z6043,Z1788,Z1788⟩,⟨(R u20 Z2656 20),Z6819,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3417,(R Z7688 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z5587,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6298,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u104 Z2897 104),Z6995,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z270 u38 38),Z4323,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1259 u26 26),Z5743,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6527 u94 94),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3106,Z7134,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z472 12),(R Z4886 u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1515,Z5868,Z1515,Z1515⟩,⟨(R u49 Z2514 49),Z6706,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R Z7567 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z723 u94 94),Z5349,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u44 Z1827 44),Z6078,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2699 u84 84),Z6839,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3515,(R Z7731 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1070 u81 81),Z5639,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2131 u106 106),Z6348,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),Z7053,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4636,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1330 90),(R Z5771 u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2341,Z6559,Z2341,Z2341⟩,⟨(R u127 Z3151 127),Z7169,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z5086,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1606,Z5970,Z1606,Z1606⟩,⟨(R u49 Z2544 49),Z6732,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),Z7604,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5378,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1868 u108 108),Z6118,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,Z6882,Z2755,Z2755⟩,⟨Z3561,Z7796,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3826,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z5687 u106 106),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u44 Z2149 44),(R Z6452 u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2991 u26 26),Z7080,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4732,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u12 Z1400 12),(R Z5820 u106 106),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2367,Z6595,Z2367,Z2367⟩,⟨Z3196,(R Z7350 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),Z5137,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6015,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6769,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,(R Z7642 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),Z5414,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6147,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2796 102),Z6922,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5481 u106 106),Z961,Z961⟩,⟨Z2029,Z6254,Z2029,Z2029⟩,⟨Z2860,Z6978,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z225 65),Z3877,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1223 88),Z5727,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6496 u94 94),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u127 Z3061 127),(R Z7118 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4852 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1493,(R Z5851 u106 106),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6668,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7434 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R Z5176 u106 106),Z702,Z702⟩,⟨Z1799,Z6054,Z1799,Z1799⟩,⟨(R u20 Z2666 20),Z6825,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3451,(R Z7695 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z5597,Z1038,Z1038⟩,⟨(R u104 Z2073 104),Z6311,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u88 Z2903 88),Z7000,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z281,Z4464,Z281,Z281⟩,⟨(R u90 Z1265 90),Z5749,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,(R Z6532 u94 94),Z2300,Z2300⟩,⟨(R Z3118 u108 108),Z7142,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4894,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1522 u26 26),Z5872,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2525 113),Z6711,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R Z7578 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5353,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1834,Z6090,Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z6845,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,Z7746,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1075 u81 81),Z5650,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2137 44),Z6412,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2952 113),Z7058,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4659 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1343,Z5777,Z1343,Z1343⟩,⟨Z2345,Z6564,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z7295,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z5095 u106 106),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R Z1627 u24 24),Z5984,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2568 113),(R Z6737 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),Z7627,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5390 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),(R Z6125 u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),Z6888,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,Z7817,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3831,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1142,(R Z5692 u106 106),Z1142,Z1142⟩,⟨Z2153,Z6460,Z2153,Z2153⟩,⟨Z3002,Z7098,Z3002,Z3002⟩⟩,⟨⟨(R u88 Z382 88),(R Z4761 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u12 Z1404 12),Z5832,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2373 u38 38),Z6607,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3201,Z7376,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),Z5145,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z6781,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,Z7648,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z788 79),Z5431,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6158,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2801,Z6936,Z2801,Z2801⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5489 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6272,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6982 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5732 u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6511 u94 94),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3073,(R Z7124 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),(R Z4861 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1497 u94 94),Z5856,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6692,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7443 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,Z5186,Z710,Z710⟩,⟨Z1814,(R Z6060 u94 94),Z1814,Z1814⟩,⟨Z2681,(R Z6829 u94 94),Z2681,Z2681⟩,⟨Z3458,(R Z7704 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z5606,Z1049,Z1049⟩,⟨Z2096,Z6328,Z2096,Z2096⟩,⟨(R u49 Z2917 49),Z7015,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4536,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1287 u81 81),Z5763,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2319,Z6538,Z2319,Z2319⟩,⟨(R Z3122 u108 108),Z7149,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4903,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5942,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6716,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R Z7586 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5363,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1848,Z6095,Z1848,Z1848⟩,⟨(R u113 Z2733 113),Z6862,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3539,Z7758,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1086,(R Z5656 u106 106),Z1086,Z1086⟩,⟨Z2141,Z6436,Z2141,Z2141⟩,⟨(R u113 Z2958 113),Z7069,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4680,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,Z5784,Z1381,Z1381⟩,⟨Z2351,Z6571,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z7322,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z5123,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u88 Z1649 88),Z5990,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2572 113),Z6742,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),Z7631,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5400 u106 106),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u102 Z1899 102),Z6130,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2779 u38 38),Z6893,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3596,Z7851,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3842,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),Z5703,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2189,Z6479,Z2189,Z2189⟩,⟨(R Z3012 u106 106),Z7104,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4792 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1421 90),(R Z5838 u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2378,Z6618,Z2378,Z2378⟩,⟨Z3214,Z7396,Z3214,Z3214⟩⟩,⟨⟨Z671,(R Z5150 u106 106),Z671,Z671⟩,⟨Z1736,Z6027,Z1736,Z1736⟩,⟨(R u113 Z2634 113),Z6790,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,Z7676,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5442,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1967 102),Z6163,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2814 63),Z6959,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29295 ok29295)
