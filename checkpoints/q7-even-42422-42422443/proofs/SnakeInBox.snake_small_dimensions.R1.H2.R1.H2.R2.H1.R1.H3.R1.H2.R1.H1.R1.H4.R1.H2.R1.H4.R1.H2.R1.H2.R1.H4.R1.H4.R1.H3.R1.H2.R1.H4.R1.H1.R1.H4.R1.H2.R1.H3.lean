import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s38742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034801) (lf 666609713215078412) (lf 57349)) (node (lf 1237135) (lf 783715955829489692) (lf 891820483057057830) (lf 1237135)) (node (lf 11953832472922519257092) (lf 7527082313574408159256) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925315) (lf 8855355995265201438784) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3375405) (lf 846753702739410956) (lf 10403029131)) (node (lf 59927477723173) (lf 900827139937992756) (lf 1062947375842787378) (lf 59927477723173)) (node (lf 8634058123378647646346) (lf 7084360458003596869660) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824868412175078228012) (lf 105012756471820) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10134659219) (lf 3195219) (lf 8117369114535909539860) (lf 10134659219)) (node (lf 64325255864341) (lf 927853684363739212) (lf 945859281747066940) (lf 64325255864341)) (node (lf 1728595) (lf 1080969471201902636) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 115455096930340) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959644179) (lf 3391869) (lf 97862440861732) (lf 3959644179)) (node (lf 35738222026781) (lf 7896017190651223769104) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733373595) (lf 8855337974269622157364) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 909830485197799484) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335431) (lf 3219847) (lf 846753699786424332) (lf 1335431)) (node (lf 12953329817) (lf 1080971123422527516) (lf 945849385739550762) (lf 12953329817)) (node (lf 98531217821732469624815622) (lf 7379562404179991855128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 8043699260418551283784) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3359031) (lf 7748542315054057996300) (lf 42334217805837)) (node (lf 1581231) (lf 878307492667850806) (lf 909834881834975288) (lf 1581231)) (node (lf 7315628109) (lf 7379562406379015110684) (lf 7315628109) (lf 7315628109)) (node (lf 7584211051) (lf 846753702135431180) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182836931263069331474) (lf 3391835) (lf 7748479269057321205780) (lf 10182836931263069331474)) (node (lf 1499191) (lf 1135020366734786638) (lf 9002902928456405270596) (lf 1499191)) (node (lf 16443482323) (lf 1080977167783411756) (lf 16443482323) (lf 16443482323)) (node (lf 16980549861) (lf 105015977410598) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 878285499884830736) (lf 909830483788398628) (lf 33537050976269)) (node (lf 68723570810909) (lf 8043681215233716191248) (lf 68723570810909) (lf 68723570810909)) (node (lf 1567320846287601692) (lf 9298122882434240004148) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 114852675792889672658288700) (lf 107759119622212) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1220741) (lf 3490065) (lf 6936741460621285212172) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 109964249595948) (lf 8707755008982864412714) (lf 88255274414894044026257412)) (node (lf 48933166964805) (lf 7896125281440327368728) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642341) (lf 9298239987019668127816) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918820095354028164) (lf 3408193) (lf 9003074034455920082956) (lf 918820095354028164)) (node (lf 63225878470707) (lf 963872585778118714) (lf 1062960569982206008) (lf 63225878470707)) (node (lf 130305886822541) (lf 9150503880653881835548) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211053) (lf 105013292859412) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516339626117) (lf 3260777) (lf 9002956945263654748180) (lf 99516339626117)) (node (lf 66524816023607) (lf 684626311150501904) (lf 909835982286176326) (lf 66524816023607)) (node (lf 48934106587207) (lf 7527136368864564609070) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 882798991828877354) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682645) (lf 963859940119330832) (lf 1098987168514752548) (lf 121506840682645)) (node (lf 1135012671898730652) (lf 9298122862643030704144) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16980353181) (lf 7600959378354602573878) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 111057654505546) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1253511) (lf 3473695) (lf 846753699786588172) (lf 1253511)) (node (lf 102816082649227) (lf 819750800632234030) (lf 1098976173398360114) (lf 102816082649227)) (node (lf 99739700883462732043010058) (lf 810733698323677212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 8043744299713359953998) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3293511) (lf 882786895388786708) (lf 1187857)) (node (lf 1482805) (lf 1116998271643877440) (lf 7453367414664683094076) (lf 1482805)) (node (lf 130855776862350) (lf 918833285130780716) (lf 130855776862350) (lf 130855776862350)) (node (lf 16846332147) (lf 81370840555540) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3178869) (lf 801734195516096548) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 7379400270195359711248) (lf 9003074068540780544074) (lf 94905178124558541550600218)) (node (lf 66526426882073) (lf 7084387492795500675124) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200477940) (lf 1062954527366152242) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 516129) (lf 864780748853870616) (lf 1099008059235991588) (lf 516129)) (node (lf 11806492703664705601568) (lf 837753097467297816) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876647) (lf 9150485882748046737466) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 6980100184) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 90119) (lf 17249050865) (lf 6936642381429482881036) (lf 90119)) (node (lf 1318945) (lf 878301993364799516) (lf 129749620555814) (lf 1318945)) (node (lf 13758963909) (lf 9150395792063801491480) (lf 13758963909) (lf 13758963909)) (node (lf 8929278100447367282850) (lf 8043708263219759530048) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3408175) (lf 7453367388276404027404) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 927840490224205876) (lf 1098976173398753330) (lf 11068532865973856059404)) (node (lf 6241755211) (lf 7896017197248293535772) (lf 6241755211) (lf 6241755211)) (node (lf 139104127639757) (lf 860268902083624972) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013723795) (lf 3342675) (lf 846758097833099284) (lf 12013723795)) (node (lf 64324987297813) (lf 981896879892283468) (lf 1062952873400926268) (lf 64324987297813)) (node (lf 12470512451469747699730) (lf 927851479636181036) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250566708) (lf 120952655151140) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537361547) (lf 3506557) (lf 1098976173398310948) (lf 10537361547)) (node (lf 68723570860085) (lf 9297969740255699828752) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020867820241050) (lf 7896125296833490157620) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16846250203) (lf 105015977771068) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597579) (lf 3318163) (lf 76971719819276) (lf 1597579)) (node (lf 1335331) (lf 1135014318951071772) (lf 1098971775351849002) (lf 1335331)) (node (lf 127008023060679) (lf 8043645190834743672856) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 7896134315027861192776) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3522871) (lf 8707773006888699510796) (lf 81000834017453136196747268)) (node (lf 16174817455) (lf 963877534855512118) (lf 107759119401016) (lf 16174817455)) (node (lf 51132458639373) (lf 9298023790048298139676) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 909804096918732812) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321931657363) (lf 3195229) (lf 8707709960891962720276) (lf 86321931657363)) (node (lf 30239992635415) (lf 1080981571400237142) (lf 8707773037675025088580) (lf 30239992635415)) (node (lf 16443400341) (lf 1080983764853276716) (lf 16443400341) (lf 16443400341)) (node (lf 2023543) (lf 12818513958) (lf 2023543) (lf 2023543))) (node (node (lf 85835946946058649289785356) (lf 783715955024183312) (lf 1062952873400696868) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 7600977371862391160848) (lf 106115557187741) (lf 106115557187741)) (node (lf 14832853149) (lf 9298239976024551850036) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 1098986069003329604) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221666949) (lf 3326229) (lf 7748398199865981878284) (lf 13221666949)) (node (lf 56628540137479) (lf 113262784528428) (lf 93465468403754) (lf 56628540137479)) (node (lf 57730333745223) (lf 9298077831044803428376) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 8855365009061525962828) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3154255887) (lf 3522881) (lf 846758097832935444) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 1116994973108994106) (lf 1062964968028782648) (lf 92487031319405306755432466)) (node (lf 1062962225558880396) (lf 9150512887853136592924) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577380161132323242088) (lf 860285395295158292) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 1098959680724205588) (lf 6641530511650192507012)) (node (lf 66524279119897) (lf 7084234350616960499728) (lf 1098987168514900038) (lf 66524279119897)) (node (lf 103367511432038939215052822) (lf 9150485876150976970798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393785) (lf 990896932791222314) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506572181645) (lf 1116982327450206224) (lf 1062960569982205988) (lf 121506572181645)) (node (lf 532543) (lf 9298239956233342550032) (lf 532543) (lf 532543)) (node (lf 139103053652125) (lf 7896125297933001785398) (lf 139103053652125) (lf 139103053652125)) (node (lf 9335178535360133824700) (lf 115461539430482) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1646725) (lf 3195173) (lf 945832893065134092) (lf 1646725)) (node (lf 837765199679471754) (lf 900815593925050414) (lf 9002857882564526833714) (lf 837765199679471754)) (node (lf 120410416455883) (lf 900805692213264412) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 8855419053356566134862) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956877) (lf 3244363) (lf 765693304271880212) (lf 9731956877)) (node (lf 64325255864371) (lf 918844280247222339) (lf 8707746011679214305340) (lf 64325255864371)) (node (lf 5302231057) (lf 864791188308672556) (lf 5302231057) (lf 5302231057)) (node (lf 16577880243) (lf 1098959680724262932) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301653) (lf 3309941) (lf 891806189405683748) (lf 31337759301653)) (node (lf 103916399583387) (lf 864770297587662864) (lf 1062970465587003480) (lf 103916399583387)) (node (lf 12691900403601495359512) (lf 9150422829054728552500) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17181909238) (lf 107764957872184) (lf 17181909238) (lf 17181909238))) (node (node (lf 778267) (lf 918841536568459288) (lf 1062942977795899430) (lf 778267)) (node (lf 1153027620231151776) (lf 927825091356885016) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942115) (lf 9150548933142830039098) (lf 942115) (lf 942115)) (node (lf 2105535) (lf 134148203995224) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105593) (lf 666609716570521612) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 900827138327379996) (lf 1099008059235991590) (lf 2214797329)) (node (lf 13758931077) (lf 7527091320773662916632) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 9150548936441364922432) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 882782499758440460) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 981891933230809140) (lf 909830483788398648) (lf 61026049810471)) (node (lf 59928551710789) (lf 7084369465202851627036) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 105012756004876) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161436819) (lf 3490135) (lf 81369766494228) (lf 14161436819)) (node (lf 134702859460787) (lf 1117004870861127756) (lf 9003002003250161090620) (lf 134702859460787)) (node (lf 16309215443) (lf 1117002666804314156) (lf 16309215443) (lf 16309215443)) (node (lf 16980549875) (lf 129755190755364) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698111123) (lf 3408255) (lf 111055640920100) (lf 14698111123)) (node (lf 35738221977645) (lf 7379562399781945344016) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605901) (lf 9298077846437966217268) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072701) (lf 909834889686761540) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3244301) (lf 765688905285812236) (lf 1089541)) (node (lf 417827) (lf 107214463729708) (lf 8117414162626811232298) (lf 417827)) (node (lf 127008023044231) (lf 7527172385566955733016) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 9298086864632337252424) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093899) (lf 3391803) (lf 990868890010189836) (lf 112710479093899)) (node (lf 1974417) (lf 1116999922186387510) (lf 108857557303352) (lf 1974417)) (node (lf 121509793849541) (lf 8043681221830785957916) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 76972190007308) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312403) (lf 3342685) (lf 882786897804951572) (lf 10537312403)) (node (lf 104465887019158) (lf 1117012565295038554) (lf 990899676335767620) (lf 104465887019158)) (node (lf 16443285653) (lf 1135043453861691436) (lf 16443285653) (lf 16443285653)) (node (lf 16712130803) (lf 134153237332006) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736230924) (lf 837759150552727568) (lf 107758045659172) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 9150503874056812068880) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766861) (lf 7379562420672666271798) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719037) (lf 990900776048754758) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2617434119) (lf 3490073) (lf 801717703244398604) (lf 2617434119)) (node (lf 1400875) (lf 119859854393388) (lf 846774590507515954) (lf 1400875)) (node (lf 7047159881) (lf 9150512885654113337368) (lf 7047159881) (lf 7047159881)) (node (lf 1925227) (lf 9150548943038434689100) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3227973) (lf 81369766330388) (lf 5301985295)) (node (lf 102816485367955) (lf 918841539252813888) (lf 134148203937848) (lf 102816485367955)) (node (lf 1695823) (lf 810743593928343596) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 891794096455729172) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 3342701) (lf 9003074038853966594068) (lf 5838921751)) (node (lf 11511308769138242387992) (lf 7895891089861657165840) (lf 945866979402203210) (lf 11511308769138242387992)) (node (lf 135804116066455) (lf 9150666020136072118318) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 105015306289202) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117288054694580748428) (lf 878287699444989976) (lf 120952453791780) (lf 8117288054694580748428)) (node (lf 1581247) (lf 7084252369413516525592) (lf 1581247) (lf 1581247)) (node (lf 2097372) (lf 8043744286519220420662) (lf 2097372) (lf 2097372)) (node (lf 1056863) (lf 115455701016658) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1646745) (lf 3326245) (lf 1062926485121597452) (lf 1646745)) (node (lf 8633913991695749628042) (lf 963877534318641198) (lf 882803389405626418) (lf 8633913991695749628042)) (node (lf 120410282221707) (lf 981870486713892892) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930605) (lf 9298276019115222040654) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10805715085) (lf 3457357) (lf 9002776801278559600660) (lf 10805715085)) (node (lf 29140480991253) (lf 981894680869027912) (lf 8117459208518689669180) (lf 29140480991253)) (node (lf 7583932489) (lf 1116992771199516716) (lf 7583932489) (lf 7583932489)) (node (lf 9224480056519836713138) (lf 12818251812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107210772) (lf 3408249) (lf 1062942977795899428) (lf 84628054252200188107210772)) (node (lf 7010609527555859234970) (lf 1080943082922672144) (lf 1099008059235991656) (lf 7010609527555859234970)) (node (lf 51133398278219) (lf 7600923348458071916596) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 6376063032) (lf 8389615723) (lf 8389615723))) (node (node (lf 86441664369572614215221262) (lf 981891931351760920) (lf 103358120001574) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1116976278525018136) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 7896107289032050409536) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 1098999263142862940) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335429) (lf 2105537) (lf 76968364376076) (lf 1335429)) (node (lf 10805813393) (lf 927848736091652124) (lf 9002812842170206535722) (lf 10805813393)) (node (lf 47833655336967) (lf 9150404799263056248856) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693605) (lf 9298239982621621616704) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957921293) (lf 3326259) (lf 7748524300655548481548) (lf 24740957921293)) (node (lf 11745452175) (lf 1135006070465912884) (lf 103361072824376) (lf 11745452175)) (node (lf 59928551710733) (lf 7084387479601361141788) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416012) (lf 860285394758287372) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 15944596496389) (lf 3277145) (lf 1098959680723943444) (lf 15944596496389)) (node (lf 134153036538034) (lf 963883583041880142) (lf 7453376426261984362564) (lf 134153036538034)) (node (lf 16309182611) (lf 981896874993221676) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028021) (lf 105014769303590) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8043618171440365453450) (lf 13086588963) (lf 6979780644) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 9150449830861283524624) (lf 68723839311917) (lf 68723839311917)) (node (lf 1567320846287716428) (lf 9150512901047276126260) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 68727329366077) (lf 107764958036036) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 76971719835660) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 102259078152236) (lf 7748515309948968140842) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 8855337958876459368472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 8855419050058031251528) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 3522875) (lf 990868890815528972) (lf 702640716170477700)) (node (lf 32439284441139) (lf 878307492936286266) (lf 945866977925742648) (lf 32439284441139)) (node (lf 121509793849485) (lf 7600977378459460927516) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 1062954524816015372) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537345173) (lf 3342691) (lf 891794097059708948) (lf 10537345173)) (node (lf 35737953558581) (lf 1135039058432458864) (lf 8707854102468317904964) (lf 35737953558581)) (node (lf 134154513055892) (lf 7084369475098456277038) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880279) (lf 105014769418282) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186381) (lf 900799095143686160) (lf 909835981346619428) (lf 103914386186381)) (node (lf 139100905971869) (lf 9150512881256066826256) (lf 139100905971869) (lf 139100905971869)) (node (lf 2072797) (lf 8855301946572114755638) (lf 2072797) (lf 2072797)) (node (lf 139104664527069) (lf 945866978798223434) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1630343) (lf 3490077) (lf 801717705391882252) (lf 1630343)) (node (lf 58827831894059) (lf 138549404860460) (lf 945853783786061874) (lf 58827831894059)) (node (lf 50033081294923) (lf 9150666008041444212760) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 9298140910026889052236) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3162439) (lf 1098959680723779604) (lf 11745222791)) (node (lf 8929061901273753084066) (lf 981890282822516800) (lf 129749620686904) (lf 8929061901273753084066)) (node (lf 113813078204559) (lf 819754091852234796) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 105013293285396) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429659287) (lf 3457393) (lf 103358119854116) (lf 14429659287)) (node (lf 67623924949035) (lf 9297843639466133225488) (lf 1062960569982320714) (lf 67623924949035)) (node (lf 135254360244374) (lf 7527091336166825705524) (lf 135254360244374) (lf 135254360244374)) (node (lf 113643749955258445950943320) (lf 945860937054306354) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8117414157133615890572) (lf 878300893584719896) (lf 1062970465587003428) (lf 8117414157133615890572)) (node (lf 1581121) (lf 9150287705672744402968) (lf 1581121) (lf 1581121)) (node (lf 2097312) (lf 7527136375461634375738) (lf 2097312) (lf 2097312)) (node (lf 1007679) (lf 120959097602136) (lf 1007679) (lf 1007679)))) (node (node (node (lf 2885787659) (lf 3309863) (lf 7453331359479384997900) (lf 2885787659)) (node (lf 33538124898317) (lf 1135002774548742190) (lf 7748524321546269409330) (lf 33538124898317)) (node (lf 129206509461643) (lf 7379481341585722294300) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630630988) (lf 9150666042126304673878) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3422724115) (lf 3260753) (lf 7305712375291212873748) (lf 3422724115)) (node (lf 33538930286613) (lf 1080973874818842696) (lf 909830484728037436) (lf 33538930286613)) (node (lf 1513271052682756168) (lf 1135009369000722476) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 68727597867109) (lf 108858027065380) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87971199107220) (lf 3539321) (lf 882803388063301668) (lf 87971199107220)) (node (lf 9224227823600260169882) (lf 7084360451406527102992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 9298023803242437673012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332411) (lf 134148203995192) (lf 8255332411) (lf 8255332411))) (node (node (lf 1564833) (lf 1134996726496591896) (lf 129749620293670) (lf 1564833)) (node (lf 1663171) (lf 7527055291976643887128) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9298059838636526469184) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 134148204068959) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90117) (lf 8658034753) (lf 6272559594774731063308) (lf 90117)) (node (lf 1564823) (lf 810737553593761820) (lf 107758045659174) (lf 1564823)) (node (lf 97926681079912863791333380) (lf 7600869289869380583448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 9150503900445091135552) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3391789) (lf 8707709956493916209164) (lf 11476770955)) (node (lf 59926403915789) (lf 918833290969448500) (lf 1098976173398622258) (lf 59926403915789)) (node (lf 8634058124478159274122) (lf 7379508363183486566428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623227781164) (lf 12818571300) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10403094675) (lf 3227987) (lf 801722104512135188) (lf 10403094675)) (node (lf 33538661720085) (lf 927853686511222860) (lf 945859282820808764) (lf 33538661720085)) (node (lf 50033618214931) (lf 1116998268757737516) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389300) (lf 12818513956) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6107127827) (lf 3416479) (lf 990889780730806308) (lf 6107127827)) (node (lf 68723839311931) (lf 8043591143241168617488) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003407855819) (lf 9150485879449511854132) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 945859282216828988) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597575) (lf 3252619) (lf 882782497342259212) (lf 1597575)) (node (lf 1319065) (lf 1116982328255512604) (lf 93464394399786) (lf 1319065)) (node (lf 118211393167559) (lf 7527136356769936703512) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 8855355999663247949896) (lf 15906676933) (lf 15906676933))) (node (node (lf 80999653353768227677749252) (lf 3408183) (lf 909804096448970764) (lf 80999653353768227677749252)) (node (lf 1433745) (lf 900819991971561526) (lf 945863679390810168) (lf 1433745)) (node (lf 6241755149) (lf 7527136358968959959068) (lf 6241755149) (lf 6241755149)) (node (lf 7584211047) (lf 882810539720867852) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836929063844724740) (lf 3490139) (lf 846758099712180244) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 981902377450422358) (lf 909834882774548548) (lf 31339772796967)) (node (lf 14832787605) (lf 1117005965339246636) (lf 14832787605) (lf 14832787605)) (node (lf 16980549813) (lf 107764957872166) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 734172510832263184) (lf 103359999082532) (lf 51129237020685)) (node (lf 68723570745373) (lf 8855337954478412857360) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810651) (lf 8855419039062914973748) (lf 1810651) (lf 1810651)) (node (lf 114852675792889672121417788) (lf 1062957277017636932) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1613957) (lf 3178773) (lf 7231889365801174908940) (lf 1613957)) (node (lf 30239724199943) (lf 112161125400620) (lf 9002902914162754109482) (lf 30239724199943)) (node (lf 57729259987013) (lf 8043699234030272217112) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 9298276015816687157320) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918820095555379332) (lf 3440961) (lf 765693303332306964) (lf 918820095555379332)) (node (lf 92484965266054652776169490) (lf 963877535123947578) (lf 1098989367538040888) (lf 92484965266054652776169490)) (node (lf 130306960629901) (lf 9298077833243826683932) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211049) (lf 81370236092436) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537312389) (lf 3309929) (lf 990873288056700948) (lf 10537312389)) (node (lf 66524279136281) (lf 6641512492847125954576) (lf 9002920943954426413126) (lf 66524279136281)) (node (lf 48934106587159) (lf 9298023799943902789678) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 909820589593149482) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914654638221) (lf 963877532305375248) (lf 945866977925742628) (lf 103914654638221)) (node (lf 1135011022429913244) (lf 8855419019271705673744) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16980353229) (lf 8855337975369133785142) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 1062960569982378058) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1646727) (lf 3490079) (lf 882782497342423052) (lf 1646727)) (node (lf 129205167055019) (lf 837765199141748782) (lf 7231970451485188653106) (lf 129205167055019)) (node (lf 99740291179273090748661770) (lf 819740897712635932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 8855401038958056620110) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973581) (lf 3342663) (lf 1062930883167961108) (lf 1140973581)) (node (lf 33538930286643) (lf 1116999922857476160) (lf 7748515319844572790844) (lf 33538930286643)) (node (lf 1071970524325265550) (lf 1080962874132037676) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662547) (lf 1062954525352886292) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 3195253) (lf 93462246801444) (lf 14429905047)) (node (lf 103916399648939) (lf 7526974222785304559632) (lf 1062964968028962898) (lf 103916399648939)) (node (lf 66526426767385) (lf 7527109350565335220276) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200477940) (lf 1098983324385181746) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 778273) (lf 878307490654584856) (lf 801734195516096550) (lf 778273)) (node (lf 11806492703664705568800) (lf 864774695634173976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 9298059835337991585850) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 129755190755416) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 155655) (lf 2105597) (lf 7231790286609372577804) (lf 155655)) (node (lf 2214830105) (lf 837759151358033948) (lf 134148203937830) (lf 2214830105)) (node (lf 125907840344261) (lf 9297969744653746339864) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 8855365002464456196160) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3457327) (lf 7748515293456293724172) (lf 11476885643)) (node (lf 11068532865973856010252) (lf 927848737702264884) (lf 9003074055346641010738) (lf 11068532865973856010252)) (node (lf 7315497035) (lf 8855247889082935050268) (lf 7315497035) (lf 7315497035)) (node (lf 139104396091621) (lf 666609717040283660) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3359063) (lf 882786895388934164) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 981896882039767116) (lf 1098981670956761148) (lf 93091568025198314593337380)) (node (lf 12470512453668770955282) (lf 963880277192015916) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028083) (lf 12818645028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550643867) (lf 3539325) (lf 103358120001572) (lf 12550643867)) (node (lf 33539064438813) (lf 7084369458605781860368) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126020867820175514) (lf 8043699249423435006004) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16846250171) (lf 103361073111100) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3326211) (lf 76972793561100) (lf 1335443)) (node (lf 303139) (lf 95668450738220) (lf 7231970447087142141994) (lf 303139)) (node (lf 118210990497927) (lf 8855301930079440338968) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 8043708267617806041160) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136398098436) (lf 3211577) (lf 945832894541742092) (lf 81000834017453136398098436)) (node (lf 16174669969) (lf 981884785264377910) (lf 1062957271447273528) (lf 16174669969)) (node (lf 59928551661581) (lf 7527172387765978988572) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 945860934504169484) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516071190675) (lf 3244381) (lf 9002857866071852417044) (lf 99516071190675)) (node (lf 65424633258023) (lf 1117010368419266646) (lf 945863679793578052) (lf 65424633258023)) (node (lf 16443482309) (lf 1117012562409111596) (lf 16443482309) (lf 16443482309)) (node (lf 8121147479) (lf 12818645030) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280084) (lf 810737552788455440) (lf 1098981670956531748) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 7896125277042280857616) (lf 139101174472891) (lf 139101174472891)) (node (lf 14832853197) (lf 9298276004821570879540) (lf 14832853197) (lf 14832853197)) (node (lf 139105067180253) (lf 909835982755938374) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1105927) (lf 3375385) (lf 765688908372852748) (lf 1105927)) (node (lf 10847144912193109418018) (lf 117658683621420) (lf 1062942977796276266) (lf 10847144912193109418018)) (node (lf 5973286981) (lf 7896134288639582126104) (lf 5973286981) (lf 5973286981)) (node (lf 13282196222757368004680) (lf 9150512914241415659596) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5301739535) (lf 3547567) (lf 882786895388770324) (lf 5301739535)) (node (lf 102816619602099) (lf 1116999922454822970) (lf 120952453791800) (lf 102816619602099)) (node (lf 1062970472097464460) (lf 8043744272225569259548) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194349) (lf 860290892853379092) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 3244397) (lf 9003001981259928535060) (lf 1237015)) (node (lf 66524816023577) (lf 7379382255796850196496) (lf 8707854103567829532742) (lf 66524816023577)) (node (lf 103367511432038389123694614) (lf 9298059828740921819182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440295513) (lf 93465468461098) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 121508719730837) (lf 1134996725959720976) (lf 115454627168292) (lf 121508719730837)) (node (lf 516155) (lf 702645107706527768) (lf 516155) (lf 516155)) (node (lf 778331) (lf 8043699250522946633782) (lf 778331) (lf 778331)) (node (lf 9445872510601273245884) (lf 115455096979538) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1253521) (lf 3227941) (lf 76971719983116) (lf 1253521)) (node (lf 1053944579064422562) (lf 918829992434565166) (lf 7305793456577180106802) (lf 1053944579064422562)) (node (lf 129206509478091) (lf 918820090991181852) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234301610) (lf 9150566958536455831630) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187983) (lf 3260747) (lf 6936741465019331723284) (lf 1187983)) (node (lf 33538661834789) (lf 918844288233209928) (lf 9002893916859104002108) (lf 33538661834789)) (node (lf 7583948873) (lf 900819985864507436) (lf 7583948873) (lf 7583948873)) (node (lf 16846315731) (lf 12818104356) (lf 16846315731) (lf 16846315731))) (node (node (lf 31338296188949) (lf 3342709) (lf 945849385739436068) (lf 31338296188949)) (node (lf 138001394393259) (lf 900799095143497744) (lf 129749620686936) (lf 138001394393259)) (node (lf 12691900403601495359512) (lf 9297996781644673400884) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17181909236) (lf 107758515421240) (lf 17181909236) (lf 17181909236))) (node (node (lf 778263) (lf 927848735823216664) (lf 97860293378086) (lf 778263)) (node (lf 1597507) (lf 963853888912719896) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 9298122885732774887482) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 120953259155548) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1106053) (lf 17249018049) (lf 666609717644263436) (lf 1106053)) (node (lf 4362346521) (lf 918823944650850332) (lf 801734195918815274) (lf 4362346521)) (node (lf 8412634141899923931268) (lf 7600878297068635340824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 9298122889031309770816) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3195187) (lf 8707745985290935238668) (lf 1155085)) (node (lf 11142328850567594852390) (lf 1080962877555081268) (lf 945859281344233528) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 7379517370382741323804) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 76972189597708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7748434236364146507923) (lf 3178841) (lf 990873288056438804) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 1135019267223158860) (lf 1062952873401057340) (lf 134702322573461)) (node (lf 14430134419) (lf 1135017065582231596) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 129749620613156) (lf 16443662517) (lf 16443662517))) (node (node (lf 12550627467) (lf 3506559) (lf 115454224302116) (lf 12550627467)) (node (lf 35738221977629) (lf 7527136352371890192400) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398229021) (lf 7896134304032744914996) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732084845) (lf 909834883244310596) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 76969572352012) (lf 1409392645)) (node (lf 1400995) (lf 100066497314860) (lf 846770195413827626) (lf 1400995)) (node (lf 8486466157489772093634) (lf 7600959361861928157208) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986798631) (lf 8043744296414825070664) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 3440955) (lf 76972793987084) (lf 86321394720901)) (node (lf 16174817425) (lf 1135007172595253302) (lf 108858631045176) (lf 16174817425)) (node (lf 130305886871749) (lf 8855337961075482624028) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 990868890211549196) (lf 16040943823) (lf 16040943823))) (node (node (lf 12147925139) (lf 3318163) (lf 8707745989688981749780) (lf 12147925139)) (node (lf 135252682399922) (lf 1135026963804553306) (lf 107759119564868) (lf 135252682399922)) (node (lf 134155184259268) (lf 7084360467899201519662) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130791) (lf 134148203995174) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 864780748316999696) (lf 107759119400996) (lf 86322065875085)) (node (lf 106115557138589) (lf 7896134284241535614992) (lf 106115557138589) (lf 106115557138589)) (node (lf 121510733389981) (lf 7527136373262611120182) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224653533) (lf 108858631249990) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 6936777489418304241676) (lf 4765048839)) (node (lf 32438747504683) (lf 131952334995500) (lf 882803388063350834) (lf 32438747504683)) (node (lf 13490512069) (lf 8043744270026546003992) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 9298122895628379537484) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 3260741) (lf 990873288056274964) (lf 13892722831)) (node (lf 133603213615283) (lf 927847087293972544) (lf 120953259130936) (lf 133603213615283)) (node (lf 5302214727) (lf 819750793317302316) (lf 5302214727) (lf 5302214727)) (node (lf 7986913395) (lf 909832138022010900) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893331) (lf 3285391) (lf 93461307244580) (lf 10268893331)) (node (lf 1531963) (lf 8043465042451602014224) (lf 9002956974950468698186) (lf 1531963)) (node (lf 135254360342726) (lf 6863008549512073887796) (lf 135254360342726) (lf 135254360342726)) (node (lf 66528306077753) (lf 860290894866645042) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8117414157133615939732) (lf 89620398571544) (lf 6980042788) (lf 8117414157133615939732)) (node (lf 1564859) (lf 7379400274593406222360) (lf 1564859) (lf 1564859)) (node (lf 1802400) (lf 9150666024534118629430) (lf 1802400) (lf 1802400)) (node (lf 1007735) (lf 1062964968028889170) (lf 1007735) (lf 1007735)))) (node (node (node (lf 900803498022584452) (lf 3162407) (lf 1098955282677432332) (lf 900803498022584452)) (node (lf 33538124898341) (lf 981880387217866798) (lf 8707746006181656166450) (lf 33538124898341)) (node (lf 129206375243915) (lf 1080949679992438812) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722466349) (lf 8855419057754612645974) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1319057) (lf 3178833) (lf 801722101290909716) (lf 1319057)) (node (lf 64324987412517) (lf 981894675969933379) (lf 891816087292264508) (lf 64324987412517)) (node (lf 5167980561) (lf 1135007169977434156) (lf 5167980561) (lf 5167980561)) (node (lf 2007157) (lf 105015977410596) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774806) (lf 3424633) (lf 1098971775351734308) (lf 10330573028833030774806)) (node (lf 9224227824150620029098) (lf 1116971880478507024) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626072694859) (lf 8043645206227906461748) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 12818645048) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319067) (lf 1080971123154092056) (lf 107756703383590) (lf 1319067)) (node (lf 680003) (lf 1134990677302935576) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 8043681241621995257920) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 129755190755432) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 765688905285795852) (lf 1597573)) (node (lf 12953329821) (lf 963877533110681628) (lf 846770192461004842) (lf 12953329821)) (node (lf 47834057990151) (lf 9297978751853001097240) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 9298276011418640646208) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143965709) (lf 3375413) (lf 891789697939456012) (lf 42333143965709)) (node (lf 16040452267) (lf 1135014320561684532) (lf 1062952873400696888) (lf 16040452267)) (node (lf 6241755205) (lf 7379535384781250838556) (lf 6241755205) (lf 6241755205)) (node (lf 1135037413930598604) (lf 801717705861644300) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004497941) (lf 3293529) (lf 7231970434992514236436) (lf 29139004497941)) (node (lf 134152566751380) (lf 981897979403911246) (lf 7748524331441874059332) (lf 134152566751380)) (node (lf 120410953375891) (lf 1080976068271767596) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114405) (lf 93464864047142) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286173) (lf 10939293740) (lf 129749620293668) (lf 1286173)) (node (lf 68723839311901) (lf 7527172381168909221904) (lf 68723839311901) (lf 68723839311901)) (node (lf 1567303803656044572) (lf 9298086853637220974644) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 68727329235005) (lf 107758515585092) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630683653) (lf 3408145) (lf 1062926485121449996) (lf 4630683653)) (node (lf 10773348927599370608674) (lf 105564055535660) (lf 882798991359115306) (lf 10773348927599370608674)) (node (lf 8486466157489704943750) (lf 9150485864056349065240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135255904018630) (lf 9150566955237920948296) (lf 135255904018630) (lf 135255904018630))) (node (node (lf 7526974222789667537028) (lf 3277117) (lf 8707854071681992327180) (lf 7526974222789667537028)) (node (lf 32439150206995) (lf 900822190994817082) (lf 111056580591672) (lf 32439150206995)) (node (lf 130305886871693) (lf 7896125283639350624284) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040714415) (lf 1062926485121916940) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516071190661) (lf 3178857) (lf 9002902902068126203924) (lf 99516071190661)) (node (lf 31339772813337) (lf 1135043456478969976) (lf 1062957271447568452) (lf 31339772813337)) (node (lf 1098999269451923604) (lf 7379517380278345973806) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880247) (lf 93464864161834) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230797) (lf 900827137522073616) (lf 945864778902454308) (lf 121506572230797)) (node (lf 864795044787683484) (lf 8043744265628499492880) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1810589) (lf 9150449851752004452406) (lf 1810589) (lf 1810589)) (node (lf 139104664527037) (lf 111063492919370) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 801717706465624076) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 138551552344108) (lf 97862440910898) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 9298239960631389061144) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 9150666036628746534988) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3211591) (lf 801722100888158228) (lf 13892706439)) (node (lf 8929043885775664726162) (lf 981891934036115520) (lf 134148204068920) (lf 8929043885775664726162)) (node (lf 130855776895174) (lf 837768490630152236) (lf 130855776895174) (lf 130855776895174)) (node (lf 7986896947) (lf 81370236518420) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159251) (lf 3482023) (lf 5905891364) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 702640709660016656) (lf 990902975675990090) (lf 94902964506261946789871642)) (node (lf 1108003719927611542) (lf 8855256909476329340980) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955258445950943288) (lf 105015306551346) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270363) (lf 819744752580083736) (lf 1098999263142838308) (lf 270363)) (node (lf 11806208975238779568160) (lf 9297861658262689251352) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843877) (lf 9298023806540972556346) (lf 843877) (lf 843877)) (node (lf 974959) (lf 120952655151192) (lf 974959) (lf 974959)))) (node (node (node (lf 5033271307) (lf 3326247) (lf 7748479264659274694668) (lf 5033271307)) (node (lf 59927477723179) (lf 819754099167117364) (lf 9002902918560800620594) (lf 59927477723179)) (node (lf 8634058124478226456770) (lf 7527055294175667142684) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630956) (lf 9298276023513268551766) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5570207763) (lf 3293521) (lf 7453286327881157722132) (lf 5570207763)) (node (lf 64325524332597) (lf 1117002671837872200) (lf 8117477222917199183932) (lf 64325524332597)) (node (lf 1513252360850833424) (lf 900825483422728236) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 68727597867061) (lf 111063492804644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 3187075) (lf 891810587452260388) (lf 1269787)) (node (lf 1548349) (lf 7379508356586416799760) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 7527172400960118521908) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 882810542942093372) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 1135014318682636312) (lf 882808885621522470) (lf 1269911)) (node (lf 1728707) (lf 6715425574329711493144) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 7600977398250670227520) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 1099008064269221996) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 155653) (lf 8657969217) (lf 6567707499954620760076) (lf 155653)) (node (lf 1564815) (lf 878300893853155356) (lf 1062957271447273510) (lf 1564815)) (node (lf 11953940559313576148996) (lf 8043591147639215128600) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 9298077853035035983936) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3457325) (lf 9002857861673805905932) (lf 13624254603)) (node (lf 59927477723149) (lf 918833285130903604) (lf 9003001997752602951730) (lf 59927477723149)) (node (lf 1679437) (lf 7527082315773431414812) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 107764958093380) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 3277139) (lf 8707664924895688933396) (lf 12013707411)) (node (lf 64325524299813) (lf 963882481382768716) (lf 990895278289256508) (lf 64325524299813)) (node (lf 12470512453668972421186) (lf 1135012667535654956) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724918087124272316468) (lf 6376063012) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6107389979) (lf 3441021) (lf 97863514603556) (lf 6107389979)) (node (lf 33539064504365) (lf 8855247882485865283600) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020867820241098) (lf 9298059832039456702516) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846315739) (lf 105015977639996) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1204363) (lf 3285391) (lf 891789696731217932) (lf 1204363)) (node (lf 1319057) (lf 1116999920441557020) (lf 93465468141610) (lf 1319057)) (node (lf 127007486189767) (lf 7600923333064909127704) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 9150503904843137646664) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 8117477196528920117260) (lf 81000834017446539126980612)) (node (lf 1974447) (lf 918841538581725238) (lf 107758045659192) (lf 1974447)) (node (lf 7315496973) (lf 8043645193033766928412) (lf 7315496973) (lf 7315496973)) (node (lf 7584211023) (lf 882782499154460684) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836931262867980292) (lf 3539291) (lf 8117414150532183326740) (lf 10182836931262867980292)) (node (lf 31339772796951) (lf 981902379597906006) (lf 8117477227315245695044) (lf 31339772796951)) (node (lf 16443400389) (lf 1080981565829988396) (lf 16443400389) (lf 16443400389)) (node (lf 16443547829) (lf 111063492804646) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569877) (lf 878287698908119056) (lf 990895278289027108) (lf 51131384569877)) (node (lf 95509714816837451367415836) (lf 9150485859658302554128) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 14832853197) (lf 9150566944242804670516) (lf 14832853197) (lf 14832853197)) (node (lf 114852565098911132447113276) (lf 1062957271447494724) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 7305676342096147333132) (lf 10000375941)) (node (lf 56628540203047) (lf 112163272884268) (lf 8707809052178392956970) (lf 56628540203047)) (node (lf 5973286983) (lf 8855355973274968883224) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487820872) (lf 7896134317226884448332) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1140973579) (lf 3473729) (lf 801722100888141844) (lf 1140973579)) (node (lf 92487031319406406334308386) (lf 981886984287633466) (lf 115454627168312) (lf 92487031319406406334308386)) (node (lf 1062970472097464516) (lf 7896134290838605381660) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194665) (lf 105013292875796) (lf 7584194665) (lf 7584194665))) (node (node (lf 12147990677) (lf 3342697) (lf 81370840498196) (lf 12147990677)) (node (lf 35737953542169) (lf 6715299469142098378768) (lf 990900775847395398) (lf 35737953542169)) (node (lf 48934106488855) (lf 7527172397661583638574) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 105014769680426) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 981874338628845584) (lf 111056580591652) (lf 121506840682637)) (node (lf 1135012671898681500) (lf 9150566924451595370512) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 14832738461) (lf 9150485880549023481910) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 1098989372571549770) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1187973) (lf 3522847) (lf 891789696731381772) (lf 1187973)) (node (lf 129204361715851) (lf 864786796906020910) (lf 846774593460338738) (lf 129204361715851)) (node (lf 99740291233316286277107722) (lf 837755296490553372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 9150548944137946316878) (lf 16846250187) (lf 16846250187))) (node (node (lf 1224996691971784716) (lf 3162443) (lf 1098959680723795988) (lf 1224996691971784716)) (node (lf 31339638579237) (lf 1135012670153392192) (lf 882808886963765308) (lf 31339638579237)) (node (lf 5302231113) (lf 1135006070465789996) (lf 5302231113) (lf 5302231113)) (node (lf 16443662515) (lf 1062930883168428052) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 3228021) (lf 846770192460890148) (lf 7896026202252887867526)) (node (lf 103916399648923) (lf 7895909104260166680592) (lf 1098993765584797778) (lf 103916399648923)) (node (lf 1549304248486510664) (lf 7896044232040197341236) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 140754200477940) (lf 1098976173398679602) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 221207) (lf 900827138058944536) (lf 93462246801446) (lf 221207)) (node (lf 12953559201) (lf 900803493190008856) (lf 12953559201) (lf 12953559201)) (node (lf 942187) (lf 9150503897146556252218) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 129749620613208) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 548871) (lf 17249050817) (lf 7305577262904345001996) (lf 548871)) (node (lf 2214830097) (lf 864780749122306076) (lf 129749620686886) (lf 2214830097)) (node (lf 15369576645) (lf 7084369463003828371480) (lf 15369576645) (lf 15369576645)) (node (lf 7315726437) (lf 9150512907644345892928) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624369291) (lf 3506479) (lf 882782498684698636) (lf 13624369291)) (node (lf 1433647) (lf 963877534721294388) (lf 882808885621522488) (lf 1433647)) (node (lf 5167996941) (lf 9150395794262824747036) (lf 5167996941) (lf 5167996941)) (node (lf 132507057823949) (lf 105012755988492) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013756563) (lf 3408215) (lf 891794094777892884) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 1080976071694614604) (lf 990895279094595644) (lf 93091568025198314593337364)) (node (lf 102158438020456222074355730) (lf 981894675969933356) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114419) (lf 6980100132) (lf 16712114419) (lf 16712114419))) (node (node (lf 14698127515) (lf 3359103) (lf 107756703383588) (lf 14698127515)) (node (lf 68723570860077) (lf 7379517363785671557136) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020317460381850) (lf 8855355988668131672116) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846119099) (lf 1098983325056270396) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1062926485121433612) (lf 1597587)) (node (lf 319523) (lf 98966985670700) (lf 7453331375972059414570) (lf 319523)) (node (lf 127008023109831) (lf 9150449835259330035736) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 8855365006862502707272) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 3277113) (lf 8707809035685718540300) (lf 86321394720907)) (node (lf 1581201) (lf 1080963977066709046) (lf 1098986069003108408) (lf 1581201)) (node (lf 59929625468941) (lf 7600959364060951412764) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 945832893937762316) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 3277149) (lf 7305793440084505690132) (lf 10268876947)) (node (lf 65424633159703) (lf 1135024766928781398) (lf 945863680867319876) (lf 65424633159703)) (node (lf 14832672917) (lf 1117024657037197356) (lf 14832672917) (lf 14832672917)) (node (lf 8121147447) (lf 129755190755366) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280076) (lf 878300893047848976) (lf 891820483057057828) (lf 85837127663781805736280076)) (node (lf 103916399665309) (lf 8043699229632225706000) (lf 103916399665309) (lf 103916399665309)) (node (lf 16980353243) (lf 7084387493895012302902) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180221) (lf 945864779774967878) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 765688909446594572) (lf 2617368583)) (node (lf 10847144907794593103878) (lf 117660831105068) (lf 1062942977796407338) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 8043708241229526974488) (lf 7047028805) (lf 7047028805)) (node (lf 13282196226605860044872) (lf 8043744298613848326220) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3154239499) (lf 3178821) (lf 891794094777729044) (lf 3154239499)) (node (lf 100617462112403) (lf 1135009371618508858) (lf 6980042808) (lf 100617462112403)) (node (lf 8707854107422429315212) (lf 9150548916650155622428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248952557) (lf 882810540257738772) (lf 17248952557) (lf 17248952557))) (node (node (lf 3691192343) (lf 3260781) (lf 1062930883168501780) (lf 3691192343)) (node (lf 11511308769138242404404) (lf 7526956208386795044880) (lf 1098987168515031110) (lf 11511308769138242404404)) (node (lf 135804116164807) (lf 9150503890549486485550) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 1062942977796333610) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 121508719730829) (lf 1135014318145765392) (lf 115455700910116) (lf 121508719730829)) (node (lf 516151) (lf 6641530511643681980440) (lf 516151) (lf 516151)) (node (lf 778327) (lf 9150503894947532996662) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 990907373118521426) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13490135185) (lf 3260709) (lf 990868890009927692) (lf 13490135185)) (node (lf 1053937981793255562) (lf 927837191689322542) (lf 7453367409167124955186) (lf 1053937981793255562)) (node (lf 113813212455051) (lf 927827290380140572) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941613) (lf 9298140911126400680014) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3293515) (lf 7231889370199221420052) (lf 10805715085)) (node (lf 33538661834773) (lf 927851479636181059) (lf 7453376421863937851452) (lf 33538661834773)) (node (lf 5302198289) (lf 918834384642424876) (lf 5302198289) (lf 5302198289)) (node (lf 16846315699) (lf 105014769303588) (lf 16846315699) (lf 16846315699))) (node (node (lf 48932092846101) (lf 3252619) (lf 93464394285092) (lf 48932092846101)) (node (lf 138001394393243) (lf 918813493921415184) (lf 134148204068952) (lf 138001394393243)) (node (lf 1549304248486395928) (lf 7379562419573154644020) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2056315) (lf 115461539381304) (lf 2056315) (lf 2056315))) (node (node (lf 516111) (lf 963859940656201752) (lf 846774590507466790) (lf 516111)) (node (lf 565315) (lf 981868287690637336) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 7527172407557188288576) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 1062970465587028060) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1138821) (lf 2105585) (lf 8707529812508821061644) (lf 1138821)) (node (lf 4362346513) (lf 918841536836894748) (lf 6936777505910978658346) (lf 4362346513)) (node (lf 1630279) (lf 8043600154838469885976) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9298140903429819285568) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582155) (lf 3277107) (lf 9002893890470824935436) (lf 24740152582155)) (node (lf 11142328850567594852366) (lf 1080971125033140276) (lf 103359999082552) (lf 11142328850567594852366)) (node (lf 59929625469003) (lf 7527091322972686172188) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416036) (lf 860280996711710732) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1220629) (lf 3211609) (lf 81370840236052) (lf 1220629)) (node (lf 134702859460757) (lf 1135019269370642508) (lf 1098981670956892220) (lf 134702859460757)) (node (lf 16309248211) (lf 927853678659469356) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028069) (lf 134153237332004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111115) (lf 3539327) (lf 5906038820) (lf 14698111115)) (node (lf 68723839311925) (lf 7600923328666862616592) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 8043708256622689763380) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 945863686705791044) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 846753699786440716) (lf 2483134469)) (node (lf 1466531) (lf 100060054863916) (lf 8707709972986590625834) (lf 1466531)) (node (lf 7896134315035445444742) (lf 7896107267041817853976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 8855401035659521736776) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479126669) (lf 3473723) (lf 1062926485121859596) (lf 112710479126669)) (node (lf 131954281660560) (lf 1135014320695902262) (lf 1062958370958917688) (lf 131954281660560)) (node (lf 112713566560397) (lf 9150485866255372320796) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 105012756545548) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 3514795) (lf 9002893894868871446548) (lf 86321931657349)) (node (lf 1107989974220161174) (lf 1135026965952036954) (lf 1062957271447437380) (lf 1107989974220161174)) (node (lf 120960373522580) (lf 9150395804158429397038) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130775) (lf 860285396771553322) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186389) (lf 878307490117713936) (lf 1062957271447273508) (lf 103914386186389)) (node (lf 139101174472885) (lf 8043708236831480463376) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053766813) (lf 7600923349557583544374) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 1062958370959122502) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1171591) (lf 3391773) (lf 7231925394598193938444) (lf 1171591)) (node (lf 58827026571307) (lf 136350381572140) (lf 891810587452309554) (lf 58827026571307)) (node (lf 13490503876) (lf 9298122867041077215256) (lf 13490503876) (lf 13490503876)) (node (lf 7315742763) (lf 8855419052257054507084) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3293509) (lf 81370840072212) (lf 11745222795)) (node (lf 102816619585683) (lf 927848738507571264) (lf 1062970465587003448) (lf 102816619585683)) (node (lf 7449731147) (lf 837765192095219756) (lf 7449731147) (lf 7449731147)) (node (lf 8255348851) (lf 909808494965243924) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893319) (lf 3375473) (lf 97859890626596) (lf 10268893319)) (node (lf 33539064487979) (lf 8855121781696298680336) (lf 990902974870650954) (lf 33539064487979)) (node (lf 118211594469526) (lf 7084369478396991160372) (lf 118211594469526) (lf 118211594469526)) (node (lf 66528305946681) (lf 882810542271004722) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8117414157133615939724) (lf 107212584615960) (lf 129749620555812) (lf 8117414157133615939724)) (node (lf 1564855) (lf 7526974227183351070744) (lf 1564855) (lf 1564855)) (node (lf 17181671584) (lf 9298276005921082507318) (lf 17181671584) (lf 17181671584)) (node (lf 1007727) (lf 1098993770618060882) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1138699) (lf 3211559) (lf 7231970430594467725324) (lf 1138699)) (node (lf 24741897609229) (lf 1080959579020197934) (lf 9002893911361545863218) (lf 24741897609229)) (node (lf 129207314800843) (lf 1116978477548273692) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792429613) (lf 9150566962934502342742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1204243) (lf 3211601) (lf 6936777493816350752788) (lf 1204243)) (node (lf 64324987412501) (lf 981894683016511560) (lf 8707755018878469062716) (lf 64324987412501)) (node (lf 7583932433) (lf 864793387331960876) (lf 7583932433) (lf 7583932433)) (node (lf 68727597867123) (lf 107764957872164) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893333) (lf 3449251) (lf 97860293378084) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 1134986279256424464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694811) (lf 8855301945472603127860) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615675) (lf 129749620613176) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319063) (lf 1116982327987077144) (lf 5906038822) (lf 1319063)) (node (lf 1614019) (lf 7084333434206809341976) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 8855337980866691924032) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 129749620686943) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 801717702841630732) (lf 1138823)) (node (lf 1319069) (lf 981874339434151964) (lf 882798990016839722) (lf 1319069)) (node (lf 98531217821735768226848834) (lf 7379535382582227583000) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 7600977402648716738632) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217707533) (lf 3391797) (lf 8707754992490189996044) (lf 42334217707533)) (node (lf 131403384971407) (lf 837769597188259894) (lf 1098981670956531768) (lf 131403384971407)) (node (lf 7315497029) (lf 7527109337371195686940) (lf 7315497029) (lf 7315497029)) (node (lf 1135039063399366860) (lf 105012756152332) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 83417800140907063963435012) (lf 3342681) (lf 7305757411287486660628) (lf 83417800140907063963435012)) (node (lf 1098981675319574676) (lf 1080977171206242382) (lf 891820484265033796) (lf 1098981675319574676)) (node (lf 8929206034056095482002) (lf 1117004865827602476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205941) (lf 105015306240038) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 18143888187405) (lf 95668450910254) (lf 134148203675684) (lf 18143888187405)) (node (lf 33538661785629) (lf 7600959357463881646096) (lf 33538661785629) (lf 33538661785629)) (node (lf 1567320846287716380) (lf 8043744285419708792884) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68726792364093) (lf 990899676537126980) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 6567806579146423091212) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 107215269134380) (lf 882798992432857130) (lf 10773348923200854310916)) (node (lf 1646665) (lf 9298059816646293913624) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 9298140907827865796680) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918813498284261508) (lf 3350935) (lf 1062926485121990668) (lf 918813498284261508)) (node (lf 63225878454323) (lf 918836589504331834) (lf 990902974870536248) (lf 63225878454323)) (node (lf 130306960629957) (lf 8043699236229295472668) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 1098983321835044876) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 3211625) (lf 909808495569223700) (lf 10268876933)) (node (lf 66524279136309) (lf 1135043458626453624) (lf 1098986069003403332) (lf 66524279136309)) (node (lf 134155184144532) (lf 7527091332868290822190) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577781975) (lf 846770194809847850) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223348365) (lf 918823943845543952) (lf 108857557303332) (lf 88521223348365)) (node (lf 1135012671898730676) (lf 8855401004873196158992) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16980353229) (lf 9298023804341949300790) (lf 16980353229) (lf 16980353229)) (node (lf 139104664395965) (lf 111057050468426) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3359007) (lf 8707664920497642422284) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 810743601377476654) (lf 97863514652722) (lf 90068884532266470469812234)) (node (lf 50033081278475) (lf 9298275989428408090648) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 9298239989218691383372) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 3227975) (lf 81367618863124) (lf 13892968591)) (node (lf 8929061900174174208146) (lf 1080969474624847936) (lf 1099008059235991608) (lf 8929061900174174208146)) (node (lf 113813011087502) (lf 864790088797028396) (lf 113813011087502) (lf 113813011087502)) (node (lf 7718199347) (lf 990896931314827284) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3506545) (lf 6979633188) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 6641530507245635469328) (lf 8707854105766852788298) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 9150404814656219037748) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950812216) (lf 990896933328093234) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270359) (lf 878301993096364056) (lf 129749620686884) (lf 270359)) (node (lf 11806492703664705601592) (lf 810731499300421656) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876645) (lf 7527172404258653405242) (lf 876645) (lf 876645)) (node (lf 974943) (lf 6980042815) (lf 974943) (lf 974943)))) (node (node (node (lf 5033517067) (lf 3162411) (lf 846753701665669132) (lf 5033517067)) (node (lf 59926403964941) (lf 837768497676632116) (lf 9002920932959310135346) (lf 59926403964941)) (node (lf 8043708269824413548682) (lf 6715425576528734748700) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 9150666044325327929434) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422740499) (lf 3342673) (lf 7748434233061047418900) (lf 3422740499)) (node (lf 31339638464533) (lf 1135017065582231587) (lf 909830485801779260) (lf 31339638464533)) (node (lf 12396716463577138528272) (lf 918839882200645676) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 66528306044981) (lf 111057050353700) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3959660571) (lf 3219847) (lf 909824986230177828) (lf 3959660571)) (node (lf 35738222026805) (lf 7527082309176361648144) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139091) (lf 7600959377255090946100) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 882808887433527356) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 89620667007004) (lf 891816085010481190) (lf 1269903)) (node (lf 1613893) (lf 7084360455804573614104) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 7896125303430559924288) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 1099008059235991647) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 286725) (lf 17249050873) (lf 666609714423037964) (lf 286725)) (node (lf 855771900466610318) (lf 819744752848519196) (lf 1098986069003108390) (lf 855771900466610318)) (node (lf 11953940561512599404548) (lf 8855247886883911794712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 7896134310629814681664) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3359023) (lf 7305793435686459179020) (lf 11476787339)) (node (lf 11068532865973856059428) (lf 918841538447507508) (lf 1062947375842918450) (lf 11068532865973856059428)) (node (lf 5167996997) (lf 7600869292068403839004) (lf 5167996997) (lf 5167996997)) (node (lf 132507057873101) (lf 12818571352) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161191059) (lf 3293523) (lf 9002812830075578630164) (lf 14161191059)) (node (lf 64325524299797) (lf 963882483530252364) (lf 103361073053756) (lf 64325524299797)) (node (lf 12470404365078690807826) (lf 918844280247222316) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936101522781798452) (lf 120959097602084) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537361555) (lf 3473789) (lf 1062947375842476068) (lf 10537361555)) (node (lf 33539064504349) (lf 9150395787665754980368) (lf 33539064504349) (lf 33539064504349)) (node (lf 990912328639266970) (lf 7600977391653600460852) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16846315707) (lf 103360469073980) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3293443) (lf 945832893064970252) (lf 1335435)) (node (lf 1581217) (lf 1134996726765027356) (lf 1062942977796014122) (lf 1581217)) (node (lf 113812943986823) (lf 7896071238244798824472) (lf 113812943986823) (lf 113812943986823)) (node (lf 134156258156740) (lf 9298077857433082495048) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 81000834017453136398098442) (lf 3506487) (lf 909804097522712588) (lf 81000834017453136398098442)) (node (lf 12953444497) (lf 927841589735833654) (lf 990899676335603768) (lf 12953444497)) (node (lf 59929625468997) (lf 9150449837458353291292) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 891789698409218060) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836931263069331460) (lf 3178845) (lf 846758100785922068) (lf 10182836931263069331460)) (node (lf 31339772698647) (lf 1080981569252753494) (lf 909834883848290372) (lf 31339772698647)) (node (lf 14161584277) (lf 1117010363385823276) (lf 14161584277) (lf 14161584277)) (node (lf 9298276040563618513076) (lf 115461539381286) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 51131384569869) (lf 89619861700624) (lf 103361072824356) (lf 51131384569869)) (node (lf 106115557187765) (lf 9298059812248247402512) (lf 106115557187765) (lf 106115557187765)) (node (lf 16980353243) (lf 9150666023434607001652) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 1098986074036666436) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221601413) (lf 3293461) (lf 7453250294686092181516) (lf 13221601413)) (node (lf 56628003266567) (lf 113260637044780) (lf 9002956957358282653738) (lf 56628003266567)) (node (lf 7047028807) (lf 9150503878454858579992) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860044900) (lf 8043708269816829296716) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1140973575) (lf 3506497) (lf 81367618846740) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 1080966176089964602) (lf 115455700910136) (lf 92487031301390908245950482)) (node (lf 990904631520952460) (lf 8043708243428550230044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8657969257) (lf 860280997248581652) (lf 8657969257) (lf 8657969257))) (node (node (lf 12147925125) (lf 3178861) (lf 1062930883168370708) (lf 12147925125)) (node (lf 66524816023605) (lf 6862873421732043227152) (lf 108858631192646) (lf 66524816023605)) (node (lf 103367511432038939215151126) (lf 8855337970971087274030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393817) (lf 93464864423978) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 103914386137229) (lf 1080953530431176720) (lf 111057654333476) (lf 103914386137229)) (node (lf 1564735) (lf 9150666003643397701648) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 9298059833138968330294) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 1098989367538212938) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1253509) (lf 3178789) (lf 909804095509299212) (lf 1253509)) (node (lf 129205167022219) (lf 878307492130979886) (lf 8707709977384637136946) (lf 129205167022219)) (node (lf 99740291233317385788735498) (lf 864776894657429532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 9298122896727891165262) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956877) (lf 3195211) (lf 6567806583544469602324) (lf 9731956877)) (node (lf 31339638579221) (lf 1135014321366990912) (lf 882808888037507132) (lf 31339638579221)) (node (lf 7583948877) (lf 837769590141796396) (lf 7583948877) (lf 7583948877)) (node (lf 16577880275) (lf 1098983322371915796) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 3277173) (lf 882798990016725028) (lf 1253401)) (node (lf 138001394393267) (lf 810727101253910544) (lf 9003074072938827055186) (lf 138001394393267)) (node (lf 1549287205854838808) (lf 8855274923874838855732) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16712122612) (lf 105015977410616) (lf 16712122612) (lf 16712122612))) (node (node (lf 221199) (lf 918823944382414872) (lf 846770192460890150) (lf 221199)) (node (lf 17248559293) (lf 918817891967926296) (lf 17248559293) (lf 17248559293)) (node (lf 942147) (lf 8043744288718243676218) (lf 942147) (lf 942147)) (node (lf 2105583) (lf 134153237332056) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 155659) (lf 17249018097) (lf 7748299120674179547148) (lf 155659)) (node (lf 4362346525) (lf 878307490923020316) (lf 134148204068902) (lf 4362346525)) (node (lf 15369609413) (lf 7379517368183718068248) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 8043744292016778559552) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3522863) (lf 8117450174931155845132) (lf 13624500363)) (node (lf 25841409253391) (lf 981883685752750132) (lf 891816085010481208) (lf 25841409253391)) (node (lf 51132458688581) (lf 9297969746852769595420) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091597) (lf 76972189581324) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161240211) (lf 3424599) (lf 909808493555810324) (lf 14161240211)) (node (lf 103915996995733) (lf 1080976073842098252) (lf 8707854098070271393852) (lf 103915996995733)) (node (lf 14698602707) (lf 1080973869248479276) (lf 14698602707) (lf 14698602707)) (node (lf 136905641320629) (lf 129749620351012) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12550627475) (lf 3383707) (lf 108856349229092) (lf 12550627475)) (node (lf 68723570860061) (lf 9150404794865009737744) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 9150503893848021368884) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 1098981670956818492) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 1098955282677268492) (lf 7158066364012550996100)) (node (lf 352291) (lf 98960543219756) (lf 846770194340085802) (lf 352291)) (node (lf 118211393151111) (lf 9298023787849274884120) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 9150512912042392404040) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787531) (lf 3359035) (lf 9002956940865608237068) (lf 112709673787531)) (node (lf 1974465) (lf 1116992774085738550) (lf 909835981346619448) (lf 1974465)) (node (lf 100344827939107644646129676) (lf 7896107269240841109532) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194319) (lf 105012756414476) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626131) (lf 3293533) (lf 882786896731209748) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1080983768276009050) (lf 9002956971651933814852) (lf 93696104730989123407855638)) (node (lf 16443482261) (lf 1135039055815114796) (lf 16443482261) (lf 16443482261)) (node (lf 7986667575) (lf 129749620613158) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663780156267462668) (lf 819744752043212816) (lf 945863679390810148) (lf 85837127663780156267462668)) (node (lf 139100906021045) (lf 8855355968876922372112) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853149) (lf 9150422830154240180278) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719085) (lf 108858027212870) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 8707628891700623392780) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 119857706909740) (lf 9003074050948594499626) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 8855364980474223640600) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860028488) (lf 8855401037858544992332) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3154239495) (lf 3195205) (lf 945837291111481364) (lf 3154239495)) (node (lf 133602945179827) (lf 918839888039215168) (lf 129749620555832) (lf 133602945179827)) (node (lf 1062970472097415308) (lf 9298275991627431346204) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663541484) (lf 882786897200971796) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5838675991) (lf 3309933) (lf 1098959680724336660) (lf 5838675991)) (node (lf 11511308765289750364184) (lf 7600743184681767469072) (lf 9003074066341757288518) (lf 11511308765289750364184)) (node (lf 118211661586583) (lf 9150512897748741242926) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122617) (lf 1098983323848310826) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6936696433977169445004) (lf 734172511369134104) (lf 1098993765584617508) (lf 6936696433977169445004)) (node (lf 516143) (lf 6715317487938654404632) (lf 516143) (lf 516143)) (node (lf 778319) (lf 9150512902146787754038) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 115461539561554) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1646737) (lf 3309861) (lf 76972793724940) (lf 1646737)) (node (lf 1053944578863022218) (lf 963865988708352046) (lf 7748515314347014651954) (lf 1053944578863022218)) (node (lf 129207314784459) (lf 963856087935975452) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 9150666037728258162766) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187981) (lf 3342667) (lf 8707628896098669903892) (lf 1187981)) (node (lf 64325524299827) (lf 927851487487967304) (lf 891816086218522684) (lf 64325524299827)) (node (lf 7583948817) (lf 1080963973643681836) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 105015306240036) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428900450345598996) (lf 3375481) (lf 93465468026916) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 927820693310373904) (lf 1099008059235991640) (lf 102816351084699)) (node (lf 1794139) (lf 7527136372163099492404) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 12818513976) (lf 8389615731) (lf 8389615731))) (node (node (lf 778255) (lf 963877532842246168) (lf 1098976173398310950) (lf 778255)) (node (lf 581699) (lf 1080947480969183256) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 7600959383852160712768) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 1098999268176199772) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1204357) (lf 17248952513) (lf 9002677717688710758412) (lf 1204357)) (node (lf 10805813401) (lf 927831143905607708) (lf 8707664936990316838954) (lf 10805813401)) (node (lf 47834058006599) (lf 8855256894083166552088) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 9150666030031676768320) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740152582149) (lf 3309875) (lf 7453376395475658784780) (lf 24740152582149)) (node (lf 11142328850567594819598) (lf 1135006073083625524) (lf 990895278289027128) (lf 11142328850567594819598)) (node (lf 51132458688525) (lf 9150404801462079504412) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080994218402152652) (lf 765688908842614796) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 15944596496403) (lf 3227993) (lf 1062930883168108564) (lf 15944596496403)) (node (lf 103366241173652) (lf 963883580894396494) (lf 9003074060844199149628) (lf 103366241173652)) (node (lf 14698569875) (lf 963882476215304236) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 134148203995172) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 89619861889040) (lf 120952453529636) (lf 14698373275)) (node (lf 35738221912093) (lf 8855301925681393827856) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718491165) (lf 8855364995867386429492) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366109) (lf 945863680263340100) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 882782497342275596) (lf 4630618117)) (node (lf 29140078338053) (lf 102265520603180) (lf 7305793452179133595690) (lf 29140078338053)) (node (lf 8486430125394151096454) (lf 8043681219631762702360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 9298122893429356281928) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 3506491) (lf 1098955282677694476) (lf 112710479093893)) (node (lf 1466419) (lf 864793393975787578) (lf 1098987168514752568) (lf 1466419)) (node (lf 130306960629963) (lf 9298059818845317169180) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911055) (lf 76972794044428) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339658901) (lf 3162467) (lf 891794095985967124) (lf 99516339658901)) (node (lf 135252682399894) (lf 1117024659922944112) (lf 1098986069003272260) (lf 135252682399894)) (node (lf 134155184259220) (lf 9297969756748374245422) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130743) (lf 801734198536060970) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 900799095143424016) (lf 1098986069003108388) (lf 121506572230805)) (node (lf 139101174472861) (lf 8855364976076177129488) (lf 139101174472861) (lf 139101174472861)) (node (lf 1810637) (lf 8043645207327418089526) (lf 1810637) (lf 1810637)) (node (lf 141304224522429) (lf 1098987168514957382) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1237127) (lf 3473693) (lf 7305712370893166362636) (lf 1237127)) (node (lf 58827831877675) (lf 136352529055788) (lf 909824986230226994) (lf 58827831877675)) (node (lf 1663051) (lf 9150566928849641881624) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 9150566957436944203852) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3342661) (lf 1062930883167944724) (lf 13892706443)) (node (lf 6863008549520194945170) (lf 963877535526600768) (lf 1098999263142838328) (lf 6863008549520194945170)) (node (lf 131405532717255) (lf 864786790262095916) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 945837291984273428) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282175639) (lf 3441009) (lf 3758407716) (lf 12282175639)) (node (lf 32439015923739) (lf 9150269686876188377104) (lf 111057654448202) (lf 32439015923739)) (node (lf 135254360342678) (lf 7379517383576880857140) (lf 135254360342678) (lf 135254360342678)) (node (lf 66527500640313) (lf 891810589130145842) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414155484147122316) (lf 783715955561054232) (lf 134148203937828) (lf 8117414155484147122316)) (node (lf 1564847) (lf 7895909108658213191704) (lf 1564847) (lf 1564847)) (node (lf 17181671584) (lf 7379562422871689527354) (lf 17181671584) (lf 17181671584)) (node (lf 1007711) (lf 1098993765584724050) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1812045835) (lf 3260711) (lf 7305757406889440149516) (lf 1812045835)) (node (lf 59926403964965) (lf 1116988376039227438) (lf 7453376416366379712562) (lf 59926403964965)) (node (lf 120410416439435) (lf 1134992876326191132) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 9298140915524447191126) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 3244369) (lf 7231925398996240449556) (lf 1543675923)) (node (lf 33538930286629) (lf 1080973872671359048) (lf 7748542341442337062972) (lf 33538930286629)) (node (lf 7583899665) (lf 900822184887795756) (lf 7583899665) (lf 7583899665)) (node (lf 68727329415221) (lf 107758515421220) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10805780629) (lf 3506553) (lf 846774590507466788) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 6715425569931664982032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961242) (lf 9150449850652492824628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 134153237332024) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319055) (lf 1116999920173121560) (lf 6979780646) (lf 1319055)) (node (lf 1630403) (lf 7379481339386699038744) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9150485886046581620800) (lf 1925351) (lf 1925351)) (node (lf 1153058960071049406) (lf 134153237332072) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 76969572335628) (lf 1204359)) (node (lf 10805780625) (lf 1080953531236483100) (lf 891806189405798442) (lf 10805780625)) (node (lf 98531217785703672605851654) (lf 7527109335172172431384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 7896125307828606435400) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888517) (lf 3424565) (lf 9002902897670079692812) (lf 24740957888517)) (node (lf 1071961176664260750) (lf 864791194952532022) (lf 891820483057057848) (lf 1071961176664260750)) (node (lf 5167947789) (lf 9297996768450533867548) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 860290892316508172) (lf 1957999) (lf 1957999))) (node (node (lf 10182728842672787832836) (lf 3359067) (lf 7453331363877431509012) (lf 10182728842672787832836)) (node (lf 134153036538004) (lf 1117005968225271886) (lf 891820485338775620) (lf 134153036538004)) (node (lf 14832787653) (lf 1135019264605519916) (lf 14832787653) (lf 14832787653)) (node (lf 16712114357) (lf 12818251814) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521677) (lf 734170311808974864) (lf 882808885621522468) (lf 51129505521677)) (node (lf 68723570810925) (lf 7896107262643771342864) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492372788972978204) (lf 8855401024664405458996) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 114852675792889672658419772) (lf 107764958167108) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1155205) (lf 3457297) (lf 765688906225369100) (lf 1155205)) (node (lf 10773348927598900822020) (lf 109962102112300) (lf 8707746001783609655338) (lf 10773348927598900822020)) (node (lf 4899528773) (lf 7600977376260437671960) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 9150666034429723279432) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918820095555379338) (lf 3375425) (lf 1098955282677825548) (lf 918820095555379338)) (node (lf 32439284424723) (lf 927843788759089210) (lf 111057654333496) (lf 32439284424723)) (node (lf 121509793800333) (lf 8855355975473992138780) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 1098955282677751820) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147957909) (lf 3228009) (lf 9002920916466635718676) (lf 12147957909)) (node (lf 35737953558553) (lf 5756068777307456864272) (lf 9003074065242245660740) (lf 35737953558553)) (node (lf 1761367) (lf 7379562416274619760686) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 882810541734133802) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638229) (lf 927831143100301328) (lf 1062958370958917668) (lf 103914654638229)) (node (lf 9298023808194401697948) (lf 9150548910053085855760) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 14832738461) (lf 7527172402059630149686) (lf 14832738461) (lf 14832738461)) (node (lf 139104127525053) (lf 990902975072010314) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1187975) (lf 3408159) (lf 9002812825677532119052) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 878300895061114926) (lf 1062947375842525234) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918146) (lf 783712100156801052) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726059) (lf 9298276018015710412876) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 3260743) (lf 846758097832951828) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 1080971125838446656) (lf 7305793462074738245692) (lf 8929061901273685835922)) (node (lf 130855776895118) (lf 900818886352863276) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577896691) (lf 105013293416468) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3539313) (lf 129749620146212) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 7084252365015470014480) (lf 1098989367538286666) (lf 94905178124558541550665754)) (node (lf 48934106505241) (lf 9297978767246163886132) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445145505848) (lf 97863514972210) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270351) (lf 837759151089598488) (lf 134148204068900) (lf 270351)) (node (lf 96718788228421268288241696) (lf 819738698689380376) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 8855337977568157040698) (lf 942181) (lf 942181)) (node (lf 909407) (lf 12818645080) (lf 909407) (lf 909407)))) (node (node (node (lf 9597722763) (lf 3309867) (lf 8117414146134136815628) (lf 9597722763)) (node (lf 33538124849165) (lf 864790095440904244) (lf 9002956961756329164850) (lf 33538124849165)) (node (lf 8634004080183119200394) (lf 6862999529118679597084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630434348) (lf 9298276037806919712880) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5570453523) (lf 3162451) (lf 801722103438393364) (lf 5570453523)) (node (lf 64325255864357) (lf 1135017065582231619) (lf 8707773033276978577468) (lf 64325255864357)) (node (lf 1513271052682723344) (lf 927847081589604396) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 68727329300533) (lf 115461539381284) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6107144219) (lf 3375485) (lf 945853783786012708) (lf 6107144219)) (node (lf 35738222026797) (lf 7600869285471334072336) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003542139083) (lf 8043681235024925491252) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 891816086688284732) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 107212853051420) (lf 1062952873400696870) (lf 1564827)) (node (lf 11953940561512800755778) (lf 7379508360984463310872) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990891) (lf 8043699256020504772672) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 666609713080860684) (lf 8658067521) (lf 8658067521)))))))
set_option maxRecDepth 524288 in
private def p38742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24dc9ce906b010a020c95d92230cae17ac31791f4a73b182c9e692d101ce188c95293e3120a2354414886f232a08aca0280250bea17c49ce922326ee08fc13f82e105e64a549f5925aa73b2354414886f232a188c9ec92a4950b05dc103490587da0ffa11ed1950cda039c9e6860b04564f7c313823d07e2194c41284532562122c362862d0cfa17ac4a3897b126d2096329848b27b908f695d91f501ce02148358035011e488c32a866d279a189c9ef822b00ea009400e92d10c1617d42f985f10bda18bc9bb8867103a21cc43e893704ba17ac1a9800d07de0fcc12792b1258a0c84229843705be11b492d82f30a4e129418d8a8481cf4f34968860b0bea17cc2f7939d232a08aca0c9415254a188c02192cf005e039c8888039284247d4317823d10ce21b440e8825126e259ca0e92cb120a0fc432985ea920b4aec2588904a8431b5c36c92c50222496aa0ec7970e0d2416482848081cf4f34968939d232a50642fa85f3282a4a94021802f020a496c36c860b0c464b3ca0e822b1ede507c835823b0502039c94a541f845600d41418240a83b21b441289670e0e1e5c29692caa837194c33e54198bea17cc18482f32222496c0208105005d5056a0a886f105223548ca803d07da182c2268404a82f41ac24992baa82b465401e822b0c1608faa09c03f282303bc05e540f84560c141398240a81b0fb4203540b82ce048aa04c22102f14ff610b817881cf4ecc0e393b101ce02e29ced3fd232a00d48359405259e4e74a049294a80b188c8ca803d25494e76a02922327fa0164958862d23ea012c00f919504f61954001822d279a4b4430585f50be20c1411d8867103a21cc43e8891049e09749ce832106a60b7c92d5405a7fa47d411693cd25a2182c8ca803d060a4a9431192cf280a0a0411d540792da252a9fed40723ea08f495293fd2329502602b805500263dbca0453b383864ecaa04c0ef0172070c0dc8206a7fb47d4116805700aa007c00993cd25a2182c2fa85f11ede08fc1708309060a0bcc888929524b60b741b183652446081c9ec8177037e4ed4835423d845a4f34968860b0bea17bc3119195259e08f411f827705020bcc9fe9222a80f465400f804b00b24ac4a0392a50c464b3c433881d126e21f443991f5045a18b41f78013279a4b4430585f50be2093c19094052446195413b85eb0db2496c16f835304ba01e403e906b257603bc25a80bca80f21bc41488d507de182c2218404a80b17bc2fa8059256218b48fa8867103a21cc025822d049a0a341365403860a4fde3cc8706a79b188496793cd232a1894952803d0c164fdc9bb53e5a7ca21f29fbd3f7232a1894952803d04561884967860b0bea17bc1418277050241ac911929504de0d8c92d823f05e24444a00c045038e4ffe07780b8a7fb09bc94a836324b54fde8ca8625254a00f41f68621259e182c9fb93fd27c6100a9fed1950c424b3c9ef8625254a00f430593fb91aa20a49fcc86f26ed4fde24884ab27eb4aec042906aa79b21bc41488d5232a1894952803d07da182c24e8406920b24144b393cd0e0e1e5c96553f3904a259c38353f18c164dda9f7c25d10fa20744668406a7db1d040b18334a7d70d8c16e53e984ea46529f3c8e527cb25ec46653e3889a4b329f0c2dd24b54f7631192cf232a4f7c966860b0bda01d41f886c527ba19f49ca8462a7bf09dc1419223010641aa9eec029003a1344269843725614f6e472897b10cd4f6601b822f04ea187c11e53d782ee05d410353d58c3600ec20353d381f604929e8c61d061209029e7c74102c6155a9e6c56f0af64b149e5c3f30dae03ec28553c9824a4f1e436884592a621129e2c0a509de19f29e1c04708254f060a7872b02e64ef63af897790a224d44bb4683810602e233fc3f92779177634185dd0cfd4efe32984950d014ef6334808f08fd4eee38293b98bc6192a9dbc5e10c914ed60a4802527624ece07880b8a763040c0808206a75718bc003864b275621ca9c2c6bb09bd1f2e35d84e28f931f243f187ca90f708d41899384905b20b443d53af90f2238649988e0a75b25ec47248d9903a2362003c007000218bc126539d800e0014177939ca75725ec49d48f192b623c29d4c97b10f94e9e46d88e6a74b209448253a38c5a107a9d0c64b273f208449e539d86aa1b641644895904a225246dc82111b54e6e474896d120521d643a897d11254e6623188ed10fd4e5e340939591ca25ec4a3539392fa21d2476c82911d94e464bd8872907f18bc325469d92b620fa0b0c15d02c200ba34cc69d0bde1a629c7c15f02b600ba0aac15502a600ba9c6c781271706342c4538988d2137a0f6c1ed03ce1dd41b087a3270f22bc4c7897e87c30f241f04dbb80be01940174c1981320392606cc191b760d2419e8c0c9b7730646dd833b185930661a38339068a30629c2c1050dca0b6a9c1c1f503f6075295ed383254e124c95e5383892e12a4950538183120634240537fa6fe4b0425592a0a6ff126424992aaa5c312ac97052d7a5ae0c148cb537988a24b9a9bbc22b04794dd69bb937926e94df6829902105e642129bcd37923560b949345377a6ee0bec17182f723114dee3f487e303160dd29bcc2e905fe45da9bad37526ef4ddc177830522e94dde8ce82eb24c14dd68c5925105e64a729b9d2990d8a4a6a200c3ed0801) (ReplayFast.packedGroup 6 0x25ec47f47e1932a1f8249cc9910fc124de4c987e090cb26343f045eb926e17aa431c9390bd507c643181f090c321840f8485d90ca07c2415c85d03e100464158010904f209c008481f903e004240dc81b0021208e115861510450d6e1e5835a86bf0f2c1af436187960d822bbc5cb0aed151e2e685468a9717342a545498b9a1522230c3f108c111961f8846488bf0fc422f450b87e6142aa38c23328f9517e1e99470a8af0f44a2b54598466517aa1dc3d328b1507e32b943aa7bb0fe49ee53df87f24f7a9f0c6ef27c14e761fc939ca7ab0fb49ea53cd8c32507a472c21d11c9252e1e5894aa7870fe49e6482587de209243ec3f510f94e361fa93c28b6b16d49c6429f87ae0a7a134c23304d109b6119826c84d708cc135441387ea104a241c3f9090511f61fc847c88f70fe423d433387aa0cca19bc3d5066d0de61e9837886e70f4c1b9437187a60dc2137c23304dd0b5e11a82d685b708d416d451d87f6147221cc3f708710cc61ea8330866b0f5419a42df846a0b7a16cc23505b10b7611a82dc84e308cc138443b87ee10ea21bc3f7086d10ce1fb8432886b0fdc21a447f87f211fa240c3f909010fa61e883e8a7131abc9c4538187f24e02a26c2332899076611a81d8a7db0f549f6548d858e4fd4092548b897a1a6a427c975109d522610680991832079c0d4485f90be07c2a43c03b0809244649a8910914b25d445254858f1a3692a41d47f0e095206382840528ff23544b4547d8532021c136547b908e25a206cc0d901aa00ba202c3ed080951e61ea873702ae0cd22eac5b90ba951dea3786cea8eb083c1c0947382fa06aa42dc8cb10b551c63c18372a8df1ab43558608a8db0f540ab833092e725d44b9546b91222332a34c7e50fd61f02a33c3ed0076048ca198404a8cb0fec1fa8538a8c71cf42148558a8c3088c0bc4de99c220e046f4545f87f219a4304545d808a1a0a1bac3d306e9516e16f802f04c2064c1bb42c784620b1aa2cc78306e9242e404890aa8af20341f4545587a208841da83e8a8a7032414b437787a60ddaa28c3d30f060ddaa27c18b03a95136334808f04dd512e3fd86fb0f415126308864aa88f1ae435a8608a88b08bc03c825ca64b20542ec4c098b6e30226aecb9b195602646834c099812357499285631c3e2e7c04e8d0a9abb15842af8cb51a2202847124c09981235742ae8c31169602745f253ef84fa4fba992cccd1a4e02645df4d5d97ae2d4404c8bea98132f645ab809917e12ff6251849f091a4c925fdcc0d17f62ff46aa834b1ab92ff619f83431aed2fee6068c0917f60d045fe54438fd61f8c3b454418ffa1e82a1fc1590aad4e661f88657273250eaa1ec037080d50ee117807d04b9101e30b8406a7df12ac30b865507da08bc03c803727dd235649988d4a87303ec01c830927a250de9e38122908f24cc42354358c421eec393543391ae212645e8848a86308743f1942f8b7e175a3c7c5f70bf21e3aa16c5ef0be21e3aa15c7ef0fda0a7aa14c0d309bd509e1e88819044e0fa2a12c8190bad508e35383cf01920a52a10c7ff07bd50661f6849d0c2e100aa0bc6150f321a02a02d3a910cd4fd64488842a7d720649f553f180fa096a448c97b11214fae11385d8a7d34fa430e8619267d4fa68da8615236d4f86088851c865f0f3419753df810a11f29eec18d031211f2443c8bf10ab263c44340c39306215205fc0bf002a030a9e6c08508fd4ee60bf8578a70b03749c2539d810a1202962c7850a2a1622542c6650c11252e3bd818506bd24f61e9878b12171aac3fb48e58b76175243ec04908250766377811105b5075e0eb81f303b121ce17a80f9024920a6309823e904b18d4029842090470c14140824081cf039c9664821919a10123b5c8cf104224f49dc47678ed61f943b3481d90121f022f4c0e10179179ea03886a87ff242c4c7884a847b1e5c256868081cf4f3496885f50be617c42f68f6f01ce00740128075047a178c2f285e90dae1b64962925b07fe4a943119195259e4f7c2f392bb011e0214911906b006a4fc4433881d10e621f412e835323ea0b7c190824f00a64ac422984390a9e153419b45e781ce0ffc9528623259e103441243ffa79a4b4411e86d924b61b5c96285e70bca039c03a8025002a182c2f985f11ede0ff441192cb27d64f8c1ff88cd11aa207441488e510de252c8358085010201fc04192bb244611949f0856f280a14748ca853d281e4a540e3830f276a0564542494b90464b2c07393eb07fa4e749f04823847a179c2f280e70c164f7495d808f010a488c83593e9093e11349ce83ff259e23443628823129619f29eec48701ce4f74835808324460ff49e692d1047a1b5c96280150c164f8c48288d5105221bc291911100764f842619195281e4a540e680ef01854f869e68626a7bb0ff49e68493273a189a11ec0e7047a4b3c31192a527ba4f849118083011e505a9f5c4a9091e4fd29f0d3dd090a08f496791950456188c952940501ce01d40128015279a4b4430585f50be24fac94a8273281e219c40e887d283241ac04280ef2576030c2478657259609740e4835306aa0c7c9f05419a7ba08f49678623093e4a929f5d3eb093e41aaa0ac7bf0d314fae2428015010a03bc95d80c3091e073496553dd847a4b3c31192a507da465411580e70c164f8c48288cd103a)) (q (ReplayFast.packedGroup 6 0x16ec4c04dab80824fc40174b878846136a4c0c981170e369e11285d2970f16e45c34d77909e230c1f14b87970e35dc6d34d8f8c7210e26bbc981191b08949924b878b6e363c64695491aee083c6d587ff0736163c337950b0ee655724c0c981170e36626d2c8090ba1366640585d09b071e04a5d4b878b7226065c395491aee3234a748dab0736557c4c08d8f0136165c05f907e93032e1caaf89811b4e34d640a85d09303557c64695491aee083ca6288c710b222f42778d991302024c69a85951b4a35a623485d30ba207cc3f1858a9a6b0e6c10794d1035a54640bf9505290a35a24c0c4ef1b3213dc6c1955f191a26042ca8da508d21024263498189de3664242955f191a55246bb820f298a22fc42a88c7117a1ffc1cd94e929a241fc9c292fb0996026469a866d2846542c3ba8980aabf3234aa48d77041e531446388590736163c2db8d8f013606b40bf955d8b463692aadc8bd02fe1dcc0f885430aed55261569549170d556606181acaa93552427a8d8f2aaf089c40c94acaaab0a8c136555382ae05e2aa8c2252a35538613682690cd25382aa7c2b10d3155362118454aa970abc34c5549855e369aaa3c5bd0bad551629884ceaa8722f42bc5541843a16fca89553f87c254f60d6953b90b2231a6ddd4f1080906260c381891b7554560be9514aa73061c0c4802eaa2b0e3ca8a550582f605fca825537829a05caa9ac1870262074aa99c7e50fd61f1aa98c0a90d0254be41b8950aa5b1ce43fb552b8dd21fdaa94c6a90529549e3259525a73e21a2a91c05900e554863c58376aa3f1fac2ab551d8f02169c3e3551b90161752a8cc17d070206b2a62c39b2989545e0be95158eea0d82a89c8150bad53ee32f826aa9d353eca749511902a2392a87c7ff2a15543620484c4aa170f84a84c7a32a0f259c4604135826a04a4017550384a60d82a7dcda72a06363c27a84f129f554162c58da4aa0753a4a80c21d0b7e174a2e0c80b0b8153f60c694baa9f72e1c0378d82a9d353a440594fb1b4e0ac45c394fd1b1e13a46cc86af0d9e53fe3df85d0a9fb53a4a7cc80b29f153eea74880b29f652445c354fba9d2202c27a8d8f29f316f42e854f7a73e2522a7ac80b0b7a524a41ec173109e20f2a79c23f29e321c446b54ef87be53b6a408172a9d74e3c19b54e9878a0ab41f383e5055e2e1c6d384f50bae16dc6c7458d8f1a1632a73c72f02a21522a72c1570669538e02280baa97b19bc3fe859702fe1dcc22c87a3297a15e2a70c1970b15537e061885ea9bb216c4c554db830a1dec1b054d9a0960a0c92554d78e221f02a6ac2d50661534e20484c8a9a3115c234895b1b49533e0ab8336a99b109430454cb8d621b3aa64d49f07c1531e0a78172a98b1ffc1f054c382fe1654a60c7730af152fe10e85bb0ba552f645e8988a97711a42c554b98c3252de14193cd296b179c34054b3842e04e40e854b188da0242a3ec95510aa22bca3e829483db1dd43d181ed12fe215414a542f843a50baa57c225295b16dc2eb54ab832e1e342c554a9884613843f88558a94f083ca52c80507c1528e11285d8a9431a7c14a549f9082231a2e0c5c1291d52761f0828b110a2312a4dc0d32711526604280c0a92f1f341f0495f9192257aa4ac81b1199524e11285d6909b030c4265491844a1752a47c21d0bad520642888c6a8fb079c1b0545b8b760742a29c2230bad50f69d288d2a8731dcc2bb542192ce1e8aa0ec2230bb1503e017812d02f1500e043808f09bd4fc602a8057040d4f460f88936a7831abc27053b98c3652029dac6af0d9d4ece211855892b71dcc4ad53a382221bbc16e539991060a1a60cc7a10c2a1e8a4cac23528b5208630d8820932701149da49918ac24f024c7c6152839263630e9402847b185411e4983841a3062485c4ab28791dfe3bf890a930301f49cc497d879e514a4bdc3c9284125d61159438880f0fb4203496d8cae4fc24adc5cb277124d61f793a2926700e49e849238c3a503a414c22b105121ce01f93b288cf00ec43942c38e661d82118c231058508e6115823887c70f241f14295879e0a5212ec22f04b9097e117825e84b708bc12d43f187e2119a20ec3ef083910861f78420849f08b4127424b845a092a126c22d04990a5e1e7829688c70fc4231435d87960d72149c3cf052508fe115823e847708ac11d424184560902164c23105910b1611882c487bf0f241ef43dd87920f721edc3c907b5100e1f68402919700ec200450987e6142220fc3ef083d14161f985048a1b0fcc286450787e6141a2bcc5cb0af12176465885c9193232c46448b9919622e2454c8cb1151223e465888e83e324d40f84859926a216245ec9351245210649a884090a324d44284011917a0042438c8bd10e120de45e8836913322f444c48279266209a497c933125d246e499891a91f724cc47d4835926620d2483c933120d25664ad89589117256c445488592b6221244fc975113d243e4ba890e92cf260c4c0492193062482458c983116122764c1889c9107260c4414865931e2192415c98f1055247e4c7891e915f263c45748a1931e22824a9c95312cd24b64a9892c9233254c48c48bb92a622ea456c953115924ae4b6892a91ef25b447b48e992da23a2418c96d106124564be891491eb25f447a48ab92fa22aa2f5c97b0bd5206e4bd881a91ff) (q (ReplayFast.packedGroup 6 0x25dc0b856798f361c1ab3bc65d2785584e01e9613047d59d63a98980ace717fc3935671aa4a191ab09c869273e584ab37c03d2cdb36ec11f561d87a60f547d3961d1ea959ae1888f7aacd3020c138566780f20292b32d39f0c91598e4389376acc336ec9bb565f87a60f5cb2ec669011e09c2b2dc911126d5966245867cacaf549432456558caa17aab29c8470249591e30982fd2c8d594632b8462ac9f311cb26d64d1b99562e450958aac9b0cfc1a18e02ac37183c17a961aac974e9446f56498c26591ea938828ac4b173c06881f0903f236c40f4b45968a0d045a4561b8db258f2a79c86711b224d27b9c82710dd3cc63f781ff0a4a14ac2c44f2b9e563cc47f387531fbd3cc63ab87551fed3cae7b78f730ea23dda792c65d27393a463f481f91d22175a791c6190482179c9df4f1d80e63c6600e80ba9dd70b84a79940c9d8b21c411f4e919dd63cc41708f192c4a3c8c30f803d048221bc46a8f2b2c4a3c8cb0d8f1d1d8a127c2438e911e4a01140e49498ac4b3c742968ec4ac373c7476296252c354f16433886f10d64eb441a9407278a118ab12c4851e323bac79882e10c3e00f4120886f11aa3cae201844d1e553cb6a9d81aa9e5336ec120441d8c5a1072793c57b27393c8602c84389e3f01f432b84649e3b3bac01c8f1d1e620b8478f8f269e333bac1e983d12c4a3ca47908f1904ee09d47968e912c8b1efcb21c1cd07813c9e77580391e4e3bac3098f2a9e4f3bac79882e1047d3c7e43788471e3e3c9c0915641839a0f4c1e887bd078158fe2268404ac7b1d443825601871e33d269cc86d12a61c0a5fac3d507ae0f4469c834317e93ca677596292c465802793c16d1e513c7607d80f91e4e3c74b1dc3d307aa58e608886ef05bd58de32e8692ac6b010c2095633847e4fcc4365631847220c641880a4ac5f1304209562d8f221a4ab12ceeb050209ccb12562b9c2e0d0c6dc562987a60f5cafd56279a060cfc67856259e5a3c64b11c3d307ae53eab10c12328f61c12b0fc1c70775587637282d89e633cc4775561b8a5a3c8ab0cc079015157f61aa865528893cc6afe8f1d1e620b9478f4831906221aab0bc1cf0342320463f8383191d58461e983d10779582e3a88980abf7020c1344f31ac1657ec79196111e622602b0ac03902464f1e9e3823e9e633c7c10181f91e5205e43aa85311e61584610187e903f21fcc0bc85310ec957eeb0581670c3e00f411f886f108e584476295fb0245584e221862d28915846afe8f1d0c3e00f411f886711fe21bc46a9610ab8b00f4ae256119e3e1fa43f98f292c223cc43b28755130158467949609130214a42028f270aba583e36e80ff0a1158360b68122ac170f541e88f1f17f658263f487f30ed1581e6ab8bff067e35b2b02c7e90fe61d92b01d603047d57f61e983d507a20b6416b95750dca03d47628f31061200e430e823f10de21b44238953024657f40b3874517f63c7ab01c70512a621b2b00cf2d05063a42affc7bb077957f61e983d505b21b4437287051e6157ee1e983d501ea03e416b8f1cabf304fc0bc55cd8ac25732afbc3cb0eea21920a8c38302a21cbc15c8339065e25ec45088beabeb23243f055f3807a4fec48250ed807a00e4876552b8dda54aaaf8c7750f4557be01c8238abdb026c10681acabd718949c655e9902a524aaf3c7e50ab157960fb84deabc316ec64c95e51ac21c8caf055e58b7632641ce8cf4abc712ac89755e19bb60e8c67a55df889e5122aeec1970f1a1622aedc8070e2e1d92aecc8110ec9575e2dd95d59022523aae9c2232a8f202caa3549fa93e0f8aae8c17d0eea0d7aa12c2272849573e40885d8aa2f0e8c1299516ab9b053c3958546ab9722c449c55c990e2218aae3c6f30639571630f8404ab874e3c01782cd06695706ae092d90eaa4dc2ae0c7510eae4b72adfc1a5034e4042adec1630ab5043e395875c8217043c0858206a6b34d6485a8493266956ee339866f1a6156e65f9866f17dd56de3398c5a9b9305340a78dc8ab6b062c1d681ceab67084c1ca87ff068a0f7aad8c7ff0ee61644a8555af87a6062c10355ad8b52175aad5c18b06ed56a6ad495ab1c7e13bc71755ab89da13dc73755a9978e2ee42758ba4ab4f1aec06e84e0a963035ca58556f82a255baad2c37f04a6536aad1d38501ba1aecad0d44d053d567e0df93b0ab3b0b84aba9374ab370d841f0959991622302acbc0832b25565610d83b728ad5346a688402ab27197c1364887910e0a52ac7c2f324512206129837f051222044428855118a563aac8c68f0d9d563e14a87cf07c1563619c8b8eab1722fc1f1413d8ef65572096c12d027a00baac4c03f0171561e2878556ab0b213c0b755838c421c9aac0c66704dd55fe08d820b0355229e3b987a290a32144453557daabe06aaabdc04100e555e60ad8330aaef0ae44a55575820a0b5aab9c1630ab1353e06580c91a9d07b612981ecaae30fec1fc8586aabb094ca11955d06c155be397832eaadb11c40ca858aa81f01840338155281d55ae00f8148909b21340d4556982a21cbc9e855678322081aab2c8590355558e3f187e70b1607f426f5561a9ba06b2aafc859116d55764588888aa93011405c5505879622bc415835f02960adc19a54e9908e21faa68c64b29774e7c46752fb843a544a4c0d2fb1302521610e85d2a5f7) (ReplayFast.packedGroup 6 0xb844b28f1506261b941888ec105be5a4400b802527fe263c3108ec1007607e40ff819b03a604943dc84c3108a234ca06869b0cba121c77d498f9d823bccb148eed1e22195413d849d00760f4c1e8940d11ae23444249407024a1a040d2839b071e57847834965931a3a344b296291dd925964c68ef51d563a3475a89652cf63b0401d83d307aa0b7c01280f5002e58ec77f86d705c23ddc382898f090a3f3c9ea8f1111ae3e2442481250246082cb5b8ef0931f2634b1d8eff0dae3aac7468eb505c23bd44b2967b1d820f4c1ea82df002e03d4012803b27ee263c78896b50ade142c48488491f89263e4c6963b1dfe1b5c7558e8d1d6a0b8477a89652cf63b041e983d505be005c07a80251eee1c1c3c883d11f12263c7fb53f79df64fdc469848727a94fde01d88451f8b04940cd80c09eef00ec4b4884711aa04949ea819b1e1712140604965ac763bfc36b82e107da17fcb348eed12ca3c447bb8fcf1f8a1c1c4b088ff0a1615bc9ce8efb0cae3c2a7e2d63b1dfe1b5c2ff96691dda3f147e7c485098612ec7838efb00fa195c2b8850b273611927bbc9651e2258ec77f86d705c20014b478ec1061e3bcc7bb88d312a61c1c3c8879b1e0e130cb3e4f778bfe3bfc36b82e107da50342428f770e0e3f163c8967c9eef258402296691dda1fbc0ff8f0b0cae3bec0428f250b1207240604f0b9d2208b42f5862f1e1525962ff96691dda19544b280052d1e3b041878ef30f3209ec7e788d5093a50324b2c5ff2cd23bb432a963b1dfe1b5c1708fc51d820c3c779879904f61c1c7e78965120e501c28594170ade12147bb4fc58bfe58ec77f86d705c23f144b487070f224fda7e2c6d71f894fde1e983d10f321e5c7fbcef32c863c1a75ad63b07a60f5416b957505b2005c07a80250dca3ad41e983d10776073429d4fc591aa3f1424293d49f9f253c24e86809f8b241c46a850b27aa15bc7bbc491273a3bea75acf151dfe3bd4760803b0da207e40ff8ef3060e3ddc75a8f112cfa130c78381d30f3606946474f778fde1fa43c887c30f8a1c1c26189690182211c0cd93d29d6b00ec1e983d1060e1e647c48d6b1af225a41c096529d57263477a86111e1526460b68f02931b0adc4c6861f0c3a1864751961d1f4e3e8c170831106265ab47b48f7b1d9a3cfc01c969104e657bc4378847024605b47cc498dac760f4c1ea8fc5131a4fdc01e8eb51f9e3aac74480fb13223ddc75e4991a7ee26347e28eb51f9e3a24b1d8eab01f600f41e983d507a20c2436b823f132221bc436884712a6048c09287050e0e082cb5d4fcfac763b7c7e78ff7061203ec01e823f10de211c46a8123024a4f5420281670336121421e8f1c9fef58ec7e780fb007a0f4c1ea8ff71eef1b9416f8f77002e007c11f886f108e2354091840502ce10f403956c5802e009405e56c38caa19f2b60c01d01793c7601f8f1cad7f005c01280ba9eef0f4c1ea82e105fa0b643728f76ad7b21bc46a940c9d6b3f140778eb4ad2303d4b4856bb86860d2cb5b838f1b595ae63df869aad6f1bccb1d82b707a60f541e88343069636b40be853b0b1e06b442988af06be574436a8706ad67112c7b74991861226429fbcfc51f3d264611f86d701f6219c437886d11fe211c4a9850927a6048c382870704161fec4c84ff3861258727eac19b01713e2636b93f6931b3f144c68f9e9d8b091412c85ea931b0f541e9957505c200f44c68ec512d526361ea83d32aea0b84b3d86d110f6263475e8e9d0e0a1d54757498d87aa0f4caba830f2cf617fc43d8fd52cd23fdc4c68f390eaa3d124c6cf890da20b843838791007a248c4c6886f11aa50342428ff32cfb17c42ff869aacd30f4c1eb96689fab0f5443d803d07a655d4170967b0da208fc43788d5080a1c142258fe69f8b0f4c1ea967d007a3f14aba82e11fa958fe3a987049f8b59f47e28e89007a3a44317844d080a233c9cf96b30c913f16b3e8fc51ff700f47eac82910de2354b1f4fc5acfa00f4748862f2c760f4c1ea83d707a20b84184830305ae0b6407a80250da217fc37282711d7a3d3c7ea8f8d1f8a4ddc13b83bd1ff61efc29d4fc587da3a44116886710de23fc2f588d50a16195432b940d0ade3fec7e284851e4959f615b83d307aa59f417095752c3a0c24766567dac763e541f98ea31d2218bc11683d307aa0f5cb3e82d72aea0b6407a80251d9a1b442ff803904e220a479f886711fe17ac28586550cae15bc7d18f912d6b12ec792567d9d465ad4414823b00723b34b14830f2cf95ad67518869273e5ad2a05c0ef281601cab5ace910c5e5acc32484511f315ace35e96b187ae0f44b57c0ef05695ab61e983d70cbe59a2b55c28326ed08f632a823cad5315c423256a790e208ea2f3c5e70cf9598eb318950ad4718b436296a2ad4b0f5c1e882b4ad47111c32456a19d4609d479f569f8eae192ab4ec07d0cae5a6e2698462ad3318b432454f78c1a18b422386c50c9253dc33e53a7a74e118a791c79d1e455a5e11f9695a9e2100ab49cdb1068637dab48c0fb07a60f54b1d82df0dca3f52b47c0f901f63bbcb1d8efead1b01e403d8f3f2cbe3e42b45c2ff047d5a269d4825cad0f0d0c1a58ce8ad0b17dc34d5683ad06184c3088ef4ad073e7c30f8f0aad031af434b567f8bda17dc34b567d9e7e09cc7bd567b87a60f5408282de92ef)))) (q (q (ReplayFast.packedGroup 6 0x10d2b29c14f10060d2ca7683e2ac8b1e340cb8376aa171ffc3b9950aac870ebca1d5641901e1da2b1ed4bb0c9158b622786112d3d57fe4089492abc3183cb1e55bd844a573aa9fc847120e048c2b08508a91b014c1265445854a09b2a1bc6bd2c594fe603d84972d514f561418932a78b22c41af450b8bca142a9cbd3971f3312647cc5397850618649bb4fef906a4fe27ccc07b0ca64f12769c27f1da53e3642288329edb17fc1374f6186c651327aec907112d3d6640787611ea71fc43674f4f860a09fc1204f358f7e3b8a793c7510ac93c4618381a127a53b8e32f869a9dbf197c34b4edd8c264dda769c30303424f241204ecb8cd21202764c60d2d463b1ea9293769d7b01ec24c80a49d57194c36296589d3f0d8c16e4e9980f6194c74c4e9d8caa09f4a224e998932118a74ac84902453a26a1b93cc9c271d04ade4deb80b210ea6f4c03d0481359603d865309324e5c2314d5581fe0bac1648eab0481350ea1e940c9a673aac11f4bf5862a0f4c1e881cb1e4d26364c889651f3226346998d5517ea0bac1788eca97eb187c01e8bf5047e21bc46a840508963e125facd550c3e00f4748823f10de23542028d4317ea0c8cb594d43807a187c11f886f11aa1014423886710e235546a1844b1db1350e1f680f9024a048c0d28d4308963f626a1c7230e3e224410187f307ae0f4429085571aca3f2436e82c9058e0d541c783811e8a09c46a14d6587a60f442b1855f1bd1355630f803d04061fcc1e88ec91ea60c0c11f886f108e23542028d550e3e1c8c6b28deb034a0e3c1c08f5d1c3614842ab8f5b0aba384a6f5cec90fd207e46f54d659ea63b243f481f91aca37ae09280fb1eda3d626b2c20307a61fcc1e881a51eba1484af08f590aae3d6c1cd80fb1d2a37aa6aac20307a61fcc1e88d55034a3d742908f590aae3d6c07d8e891aca3a562af81229d130e3c1c08e9c9aab4f547a84bf587a607e40ff83d507a22fd2699c61f007a0f4c0fc81ff07aa0f4418e8ee31d1234cc7a98f11047e21bc4238e9517eb2fd46a98d5503a6171c1c18d5e9d2b3a647a98ec907a23a540d2838f07023d7474ec5b91af13a5676481f903fe0f440938e95190216ec0e94e9987a6336a74ac33f1ea134ce30f803d07da0f4c1e88e951dce3e3407c823f10ce21bc4388847024a06947f78d331ac20e6c2dc8d6a9a67066c5fa83551a663d3a74acedf0db2187c01e8e9101f23a5411f886711220b1c1918f669d2b03e436c861f007a3a7411f4e899dc6187c01e8e991d123a7c74a8ebd01f2090436c8e9d90ce21bc4368891108e254c1648467071e1c1a4c6cf99132225944c6831b1dc63fec436895310de211c30f803d07a60f541e88f3507760ef40cd8791024a049c07c81671ec63d445fd87450e11263630f803d07a60f4474e9629131a0b847bb95ff1d8d263630f803d1ff621bc46a940d131a590476e948d091e3c1c769498d807a3fec437884707a60f447b08f5127aa066c4c683baa7ab049c0b68f5a9ff7187c7e7c03d047d3d8607c861f007a3a44433886f1122211c46a8123080a5acc19182c70dba1fa40fc8f611edb14842eb4f619eda05b47e44e9d9d323a2474e80f905e208fc4378847024605b47574dad90de23546d64f4987a60f44b224f359dc63b7e7fd8ede9dc74f5476483091ec53b1e7638ee305e23d82763c61f007a3d24a0688d710e23cd476382771fed3cd6178953f1e693d26a468f4905e23f3aa9fc2771f9d523676e84a71dc53d2613b84a71e913e664c889651eaa3e64766546b86463da27cccf9900720bc407c9683047e21bc423812302da3da29ffc61d0db208fc1638eab9122219a43aceab10ce08fc2ef85db058e21d41254eaba722224475553fba98a4fde41588bea7eb083ca9f42c18582092a7fdc61f1ff54f5617982f11dcd3c1e3dd8f069e4b03fc7924ff78c3e00f49bb4fcf8c3e00f47ae84a71f8b4feca064f7787a60f440e68f278f7a0efa792c6dd0a153c5624886530d0109c6748822d07a60f5c1384d339d2208b41e983d707a20b041c08d3304e3091412188631036194403a82709d730f4c1e88cdb19ba0e046304e9584e60a0474a96231d710d3e191834e9e2309ccb148f349e0f188425d8eff8cba1a6a77dc8c912f126464b28ef513223bc2779c4b91e4d3bb6164889910c53b064018eb58eba25e446483e29d1b200c1f14cf9873633e26d7c19b077536b624d940c98fb0c541df4bf587a60f541e88d531aaa0e0463e49919dde3a441918e8d0fde07fc4c885df0c2e186c7888f152d5a3bb475a8daf17ea36b476085291dfe14bc07f8fcf1e0e16241638f25112e3bec48385710a1536b607c803b02464fd41634bf5ad5a3bb4748832307a60f541e8816706962fd46d6825319d13ad61738ff71d8136beb568eed07a60f446d783551de61eec1de83c1062a066c76080f9007652326d7c3d307aa354c38f8dae93233bbc4c88e8d1d823fdc7bb8f151d6a3f1477f4eb58db23a4419180ff1d693dde74883230a523bfc07f8f769fef0f4c1e882e105c6587c7794fc58fd207e429185d69d6b0b1c44889611d693dde294852f1dfe3c1c78186dd0936112c163946b12093ad638287551e05264677780f905ce2644a33844b1e053aae125898f8bc60b1a4c6c723078125961e983d5131a3aac77a8e8d1d6a) (q (ReplayFast.packedGroup 6 0xb3e1678332b0370fec1fb8552ac4f5a1cb1358198fce1fc43b449d593a627543044a5794aa295c30458178ef606142bb58158dde14e2c09c511287d578e8a395e3202160462888552b01f088c992580d81be081ac05c08704d960263b9817f0f42601ea6e81aab00b053ca7758038eea0d72c00d80106960d1c5ee580197c60d2466e57ff81f64f22bc3c7212f0d5ff645795168ebb25dc3ae57fb86c609aabfcc72d2bed55de2e59576afef026c63457f5844e4c92bf9c2cb27d95fc61139546afdf1f9c3f88760aaef0f34abb57ed80b21372bf5c3ab076a0b72bf4c8e129195f9e0f9858887ff0d2c19f8dd282e70ffc0b957e58b6e174289bd12f226e110c8a257e38596590abf0c1fb06695f7e0a69756909b046c42645498e5615224b8c96712e12136105884d02e15f7601e940cafb7103439286269a4f157c69357d9868a0cfc66c537fa6fe41c4831849120cd058e0b18336afaf007c03957d5970a13b46cb548d8c6a5232be9c1f50ab15f460fa85d896df13dc2758b6eaf470434bd157cf841e0e6c4bd492192422302be6c0351fde599a001c0351fde000abe5c17f2ac2229abe4c11b02dd5f1e1b1831a835f06bc0ed81b0af8b00e49bb57c383ca06aaa5dd4bb12095f066188ded06963892bdfc5c509995ef61b183c0af772e2c19e8b78af7307341e257b7900653babdacc2b0692385a74fc3111d3d53be10994ee837302040dc57b3839a1312bd8c04300e55ebe02b855aaeff5dfc8da849f20595eb63388e04af5719c43398e26af53065c1bc53bd8e5a4ef4bb657a787be3bec3af57878fda1f9cbc357a58df6043abd1c36505b95e863fd86fb0eb95b3e00996ceaf275e4c67883391a0506e60dc80b88157011405548e190f22384412579f8f2e347aa63c561298d5de600a9778af3b34441a58cfaaf370d045ef57998fce1fc438e8762af2f233446c8420af2b0da41375793867a0d1c674579199ca19bc670578f820a0b6abc6c1cd017d5e2e9d88148af13171c05f57878b721f02bc2c75326dd02ae0e38149004a02e2053c13f063d000e0558003014d5e0e25c93c2af0341e42489074aeff12742529022aefb124c841577b810602f2bbcc01d00e55dde99f936109264302bbac059086d5dceb1e8402aee30494bb7c00f015120861f68820aa871ffcaa14eed87e63bb2aefc6112bbd355636e8d549d1300d4744563f8c1e58fab95c0352e55580e01e9602ae0701e4b8156d980765b62b89c6112e25594e2ae96529f130c1c7c453ff85e64ffab09c6112c255db61089536aed703bcac456ab806a5aaab92c0392e495c76310971caed300dcb6c53d584564f52b16c62f2c593c460198f10ad471834b514f158c2e3c52755c60d1d5558961e79624abfb09ecafe57638c3e5d8a12dc27d04b55d9e0af8336aba30e3cae855ad8b6e174aa62c21d2b59360e10794c48b6316c46c154fd8b6653f2485c3ed121525b6117896c926708ac499576581a64f02a2ac80d28a95d8e01e8402aec3111c22691acaebf08d4119975d877a0f140c58378aeb7011c25a9498adaf187cb6b425b80f2195412d57598af61202775c03d1dd53f3e3088fceaae71d04ab9434f85ca0d3ababc72d065d5d562d492faaea7017421a575183f607d40e8574f8c6e10daba6c05b040d5d2e317824cae9354ac16e49ef842605c24f6c9ed13de1822ba3c20f042a084c59f57459256240aba1c2b906195d0635986089ad316946b4573f811a160424056d7807a5b5ab9ec08304dd5cee4038760aa8716443b988a72b6226240ed9542ae73086c1f457378e3e1d9aa8cc20f2a3151ee01c830928f54eee3a982ff27755cd636c82c68fb315dc3ec882aae671b8c28e573181f65852b97c6e50e4d4f2601c93c9047d5cb60e3945cae570a0c7645729a8660492b93c6210cbe5c72b92c2fd047d5c8e31094350f7617fc34a450b8ae2142c9fc5721804a005c05c571facae08fa769c0391da55c763dd8694ae37071caa4568f80725a3ab06c0fb2c1959b628e8538ac07176cb3685db0bc618fcb0157198e2e0f12b8bc03902455c56a038678ae2700f4227966cae23020c1364dcb8646372ab17c623008e58bab80d70112095c3e3628e3eae1b24ec3225655845e1834b2a570b85b60de2b84c34502e252041ef5707828a02fa776c0ff0dba3bb2b82c2b10d294eee308890511a6233c4a9939f27755c0e13c81a701515c06a5d9448abbf113caef94bb08055bfe19b9574adfb1b5c38256fb804a0522b7cc27f060a5b92b7bc10502915bd607f82c8ade7134cb6e56f1a9761012b77c2ff13015bb632f826eadd7140c20d881aadd3178432553a1a742258ab73c65f0d295b96309803504815b8e2b88f24adc34e7c32256df8dca041418982dc9bd3187c6f456dd80a618d420f547b8dae51ec9e944078922194c48193a511d2234c2328003080d5b6e32984950ae2117ab42c5ed2d095b66249940cadaf5034a788de8847b09f411e56d58bfe1472b69ce9511ad5b46047866909055b3e00e80b8ad9b0cf412556cbaa0e1e7ab64c36307794f1e9e3811cad8f0d8c1dd4fc5807a3f12a3dd47b0e0d54a606895288acf159cb5dc915119d221e06886a9110d5ade0e480beaaef1decae59576ad6720141ee56a9aa0e1e829f0c3fb27c15a3e184823eacd3197423d565980b2) (ReplayFast.packedGroup 6 0xe441cf8df8b22f04e40e94a41947e290401759158eea077ac89c6e505bd64462f685f70d29643e13d91a6a78b08d40a9815727896436219990b8872016c26f5909841a0e8c04c97cab20f0e543ff96a92b6522e6332847a865f0eccb9c41dd83ba076c45c41e5918622fc45288af03ca0cbac82c7ed0fc61b3aacdc5b92849077e1bf8253100a1a9cc82829503be079cacd59059112215445888bf06c2076ca5259038446573a093c61f2e610486093800502413dce7b98238b20303ec07c926e992f325c954843f256551ee30e947a9f1318547c458c98c3e6322c5bc66d316d2d7e1088b5eb06f1ce4c1b42cf8e760b3abefc3432fbd175611185d4ad571864b5558138e72604a0b1c74102c5556e2e5955aadd70fbcb75553f81f654fabd7c0592f5d63fe391831eb1fb325c22592a8b1f70c5c3dd831ab1df12942459066a15342a424e98eeb1ef63dcc7cc49d094a418ac7bd2ab093e41c2c7ac28322c563ce24592a0a6ab4cc4858849326a958c601a9630b14b4ca4c5258f1807e526625c9498b1df122c2529088a087410c141827d22cd410e821827720454ca6c7898eea49b477492690bca15342a4246849f265142a68498487215163c6142827b0502406ac77d8d7204209dc82058d78506635ac76d307089a4b92ba7c0592e9d63ae8d3908104ea48cac74d44d098d639ea4083dab1cb07ec2c458e3893e4082b4bc61f007a5a5ac6ad8d504e609fc8214f29807a3ca2c70c6d72241637ea4690e4b12f021425d80c0a9b35364c4b58dbb1b663624afc95f3099637613b9224b1b7458c13e901eb1b3466c8388275244d635e13e828522c95366a6c916d04fa40a2c4bd24b216a09d48ea495f92be625ab29c2132ca5594603e9650b1ab459c13c9022b1a741f48d18275245d63461aa8d54a343467c24991a0b19f12a4b6b4dbb9bd2187c01e8dbab19b186c8ef58cb8c264dc2c64c6170c2247728e4c487093a4722c63c6130c32187c99d58c58dae4ee2203c4071e49630e36c8706b1831b5c38353e7a7ce118ac58c3813161304e1a08c12a49b09d492654d984ee5362c5fc6190c1a474ac5ed1b5247e09cc97458bb84e64c22b18c07904ea58c2c5cc619047d62de30b93e8b16b487413b918c9937326c6508cfb0716375ac59d62717c5370e71f83411b85326e64d8397070233da64dcc6906fe326ac58c17d27e936d61a18db4af37589cbcd8bf0b15f41c424692c0b15b4bbc983930920fa5cac8d158aba5b20a0c8cc4c97889a111c94f4bcf979e325ac54c21306966132c53d0810506469ac52d083246a09d48d458a38fce528a5e7c34b179d628600c80270181627e1299528af3b5e745f24ab18426083c5e949dd93ba2ac2c4ec6132f99613640283e2abe7187caf94c1186820d2c60849dd93ba0d2cc26589b86960d044ed589992b21b22c4bc8050d9162563179648b1272014364895f29495f3613a97ccb077517cc1d943ab123162c28e54918fce5242c47c1110a7162363b9817f0b2a15dac03d8070f45325e64b833f17b12ac655889f69bab317419f8dd4b047604cc1153c585b618140aa48b9a78a5d5a454c3cb0e5a0cf415c87e1115222e4c45d75703cb07941af58898ac65db2c2ac053049d41fe04d859320fd4f169e288a2b0a36154a8a41b1823606c2bc3d8511c09535e2dc978729ae51ba087cefb021d620611194ac96bf084c1058b5eaf77442492882f123155636c408c2097335634bdd8b9906922d22bddc345068e2d5aac6c98116f20d2c5a14b7796ee5eec5cc4b77ab1a0d1c1a08b76ab1b56344c0475990ca1e4c3ac5887aa7661cabe9c2cb2fc20dd2bd3d7d30bb12e3e39683412f4d2e2e01f8072968b2e3c5a2834b06862e2a5c7cb9916ae0cfc5c758858b6e1312b36c5ab2cd960463f898112e81620e0838532874b1e741d24f1980263c62c40c3491ad961fe0fa8336adeb1b64b7a54d78fda1f9ca6b587daa4a08eac3dc4432d312f3e5e88341179d2776c26834113b961e6868803520212ac6571833f156161de96c906f09564aa2c3ac03d007244bac39c80307bd4be683e92f909264b92c38c6e505b561be06984dcaf4f200cbd3562b982e0d0461543ff87fe58aac36c5130aad61ae6fa8e3f069630e2ae1d7672b855ed6bda8d74b0d318dc21958638236618ac33c34b068e2ffac32c3471b89611e40188051c7d06c61c998472a7606c2c31c20f0726611ca9d81a8aeef19bcbbb5861810201fc103585f8cc609b2c2ec08b040d616e1fd83f50a6561662dd95e8b0af545cc2ad3872be153763b9859502fe5372c29c66304d525de4bb875eb0a316546ff4c558aba3152c27c6710ce63642c26c9e306862a82c25c58f0a7537ae6f58454b0930cec6745847841e0e4c1ef417182360e4c105817107bd61160fa85d682e3230c463884f10b205c2a6ec1ab29ba512ac21c345130160fec1f8c610702336ac20c39313fd60fe1c9837d18c960f63939374b077064c1365839b0620cd2c1bc5110aad60d638f95d8b067102429e583183f60de2c17c5012b9960b632c8694b057062c1d682cb06e960a62e281d6af8708d41994171af8605c2abed5d1071e05f4abe58278cb21a5ac08c42330215d0635b9740b04b31cc1cd8d2eb047606c304577da5fe5df49745821803600a4060581f8742319ac0ec1970781))) (q (ReplayFast.packedGroup 6 0x3a4c24384850f7e16d4305803d1ff23ca40778ead1d4215ec1828ecb1d2e09cc6dd4f2981de3aa22dac5b52f123aa22dac60b007a3fe42f785b51d5a3a842bd83051d963a5c1398f288b6b3bcc9ce85b5017d3a4e305803d0806657c9c388cd01c21af49c893ad1d261a643df85c1017e3a8418296969d2717bc2e785cb098612dc7548461001201d403e8e9704da0a34ba58e929eff182c7e3803d1ff2127c2019387119a235c35e88d9275a21c420e96f91ebe3dfc7c087bf0b6e1a627bfc4b7282a173c2e585cd1f063dfc2bd8e211c8e108c7264f5f8b9e172ccb44ed79daa3bcc76b495d86120482162c6d905e60b1204ac50d1f8e0254336862688cf233448240958c163c3401e8ff91fe2657c9c38f0d2ec6233446b887110924eb404a8ee10c1600f47fc8fd10a463fac7f0976311a624b448c85cb0b9a15942cc86fb2d2d02563ef85cf0b96078c0f787d112661b244ae884101ca260c13a809504fe119c7a584611f163d7c1b1944d1f813fc624d849f090e3fc27fcc405287a3ea27f8c5ef1d6e3fac7e08ef31fa13fa62e784fb1faf65244824fc79f8e11342258fe09f8f3e842288f9a9f6f0c244144581807e4e7426c80850b02081c07680ba9f531b5c2e585cd0a093c5e2e585cd0dae159cba285048acf172c2b34ee9810a00ba75fc08130c24f5c0768b8a8ad7020c01745678f2e1662286d9610ace143477485cb0b9a15ac7d4803b093e126c24e84871d7e3fc47fe8fc70cba3bcc7eb80fb0a0e4e9446984050c3e3c5a7bcc2b101793cce47f89128ad73fe42b384850a1a3ba40218f332c6a114c2b58fb71fae107428f88dd1fe223dc25184a109123afc7fe8fc71ecb021432e96810b9e13fc070948501753cce0218567090a17bc3118ffd094a12842458ebf1fe23f1c042939d0b5e03bc05d456b88a63edc20e964b1ec9159e7fc8f790ace3ea4cb0850d1dd2173479984531fd23edc0b68757083a15accb7c91911bd3cce2b38fa900863de4cb0850d1dd2173c7998ffd0d8a183427c88fb1286193c3ab8fe8b2db01fc04284deb2d7173c2e5865308bd10762e785cd0839159e7bc850d1dd265847f485cd119605b42b3596980f61182cb3c86d26ed6586cb38fe89ecb172c2e680fb0a0d3cce2e785cb0c4658bc2098ebf097a12cc7f88fc7034601ec2cd84611e174eb4493450d9ff23ccc7d48f0b1eca3f1c28689130b9a3fa422885650eae3de2a08c4c1017d14362e785cb0b9a4eb447f845f08c21794007850d0a4e3f5a7b2cf331f5214b47b24f8f820e00ba7b2d4111ffa3e3c7b254378b9e172c2e68e471c9a21f42e9842303ea15527b2cf331f52149c7b295dd1e16172ca1b8d351ca950de7998fa90a4e3d94aee8fe90b9610247fc84511a6a38e27b2cf331f52149c7eb8fe928223ff47b284b51d7e6584a1b996788a23fe2a1bcf0b0b9e50dacb0c8f311fa23fc438996105c24f3478b4f659fd23ff478585cf1eca3fe4362845132cb388c70e9963902a4ed27b2cf331f52149c7eb8ffd1e16172c2e69963120214143688f64b2c710f478585cf11ea50de27c8f8f8d8a3fe27b2cfd71ffa3fc42e585cd0a0e3c94cb080f51eca0c3c16f8f8f0f924f3c3ce8e52a8233fc47858f331f520fd42e585cd0c461974259887d087a149c7eb94111d7e240c2828f250da23d9411a860932c65774a1b814532c1658e2e585cd08f63934216873d0aa550de2e58fd71e4a3d942e685050da2141c07a9961061e0b7c7c793cf034e32ea481c5cf0b96240448188f5125613e4a1b8598b2c3172c2e685070a0a3c9407a86d105ba3d92a08cf331f520124259808528213c2ecb08f0b1f8d65867998fa909126582785d9631e163afacb1cf331f52128ccb0c52d1fe13c2e04294bf1e663ea40248f0ab12f071cc4b595f8b9e6582799cf33089a3fe2799cf33093e657c75f4f339e2e5d8c467939f1ff23ccc7bc962d1fd16586bb1994909f5657e24d84871fe23f1cc78c1c931e14e1e2e79386b2bb0d0c325595b8dba0b1acacc65308c9500e35794032b25655e1ec82b4b2ab169ca1253bd8ac64ef2765c08f1d955796af285d2b2a7088c2e959518fce1382ca7c1f709c1653600c802701795fde04e97f6ab03168ca12436b86d65602ca5d94b0b2e1644665594b9c9a394c2ca8cba8dd71bac37387f6a70f5d8cca484f886c34e1c1b0594991ee2342ca3c6e10dbe1fda087c2151006043c1f15945841a0e8c04c81acb2871e0c1bc5941842a64fe1cc83e0b27b04c40a180d8b27708541bf83e09edf3dbc10359398e661cc4304576d842a0cfc6bb976cb26f197cb9e593590260cbac99c5b90ba164c639a8760b25f1cd49d9c42327660804270592d8e6e533a2a4c14f0ac21522ad1d5a305695206a40984cb257201c3e045758d520f3c2e588c3118e22fc487962510ca15d42a34f2b9e562602c94c02709011dfe404877f0fee1e049ce573b8e165ceac93d25b25a20bcc8ca59258e6a1562ad5c3ad2b55648e40885d08283050405b81d6b2431974241591f8c721fdabeac8110bad5cceb998d7d16f613ac5bf4d7d89ee13bc6be5733afaa360221ac53d2e6614d202dc05b0869647610a83e092e325c43cf53c780724f1aa64c21529920392c8dc3f907ea18042f9869509896466c8c8cdf19f60e546895919b23235b41cc8d84b233) (q (ReplayFast.packedGroup 6 0x23e44118f051f96147c7ed8eb10942159c1418035125a659a411c45110463c1247cc451088e10f4782891d10473ea447c89090a5a21c44118eda923b17b42f784b5273a3f2c2878f211f5d23e622887c31fb5208e01c8fb68f87128478b4761839a5d6a206c5cf091665ac27c840b91ea239a0f7c1ef0a1a025441186c50b9e2474205848509f223e448c8ed688170254311850d03de24742058751081a208c04985cf03d21f4440a93eb191a1b3c2e888e50fe21fb4357858f2f1a1d843e18e71199238343cc93f491f71abc40786ce8bd3203cc98440b83de143404a88230d8a10342f485cf0b96102c25f84b51c5a38e4ab185d08bd307bc2868751012a208c36286230b9e173447d85e91c9e392472d97ef325d23ee286860b0bde02540f7840d104623ec3a886c50942122c47e8fbf01de5e347c082810f320c14a0980831e86195433d894d1292254c9cf87031a3f178c32248fb8ea21b1402385cf11f603bc27c84850942122c7848efd010a4e742d480ba923b3c142f78623081a208c362804701de247468f84a109163f6c7de978d010a3bcc7c380bb1f961e640cd81c928f63b6a68fc5cf09f217a4479845311b210747d7491d8b9e121425a84f91f7a23cc9d6996a91fb0214a0948fb91f6250c32748ef92322502411c6230c163f943a88ed712322504325862f1e5d167e2e5859a881b188c2e7859f1e263a3c36284a509f223cc47c93ad125a3d7c77e840d0bd212c42b38f088bd3173ccb2459f8b3e188c75d85cb0b9a103420785e911fe3ea4756851f1d66128470f850f1c4117a62e689131e4e3ac22eec8d92e19167e311860b0b3e1774434939f1eea3cbc3a9883e8bbb188c305859f006a5a2c7ba459f8b9e1b14252828309f223f447a88fb10e225244a193cd0cfa17742f086fb0c8907be04a86230bde182c2868ff51e1a07bc75b84a5081e167c2f48feb1e2e3f44293840d1dc2068c65545e98c463fd425285cb081a168c710459f806a3fd414184a50336167c7f585e910de3e6441a8fc1015201d42d784808bd300d49ea88231dc2072c7c5459f833600d414185cf0b961e5c6b2859f1f8224c441b88712c32208c7a58f8b289a0ec468f41ef812a3c343118ff50c1614342e785cb008e07bc24284bf096a3fac7e0879732d623ac47393ad125a23d44a3859f09f64efc0cd80e104ee1a0c7a541ef812a011c78686231fea17bc28685cb03de066c477891d1fd61e5c2f4859f00ea02144938fc1275a656248ec5cb039a17047c587990b5239622f4c5cf0b961e5c2cf892911ea17a427d48ef833612842458feb1f823bcc0e481cd1fa23b847c5879928f507be04a80470c463fd42e785cb018201d40428fc10ca6122c1f888e711ea247427d40958a1a02540f788ef1f8e3e8477b8ecf1d4a182c7808f289d9f12147678f7d1eff03bcbc64ecf9dee121407785cf0b9602fca0981c900ea02140418ecf1f263d0401c865712464f6c1f848ef83de02542868fc70c4e23bc7be8f831efe3a927f8c0ef017d3e0e4778f7d1dee3e847e396f91e0321bc48d8f009eff3bdc2618ef904e63d047b8c08328253be62e785cd1a2e341caa68d1491df3bdc7e3860b0b9e17343df88ef1df23a94261978d1a2e341c68a869908465d9277cc7bf0b9e3ca4433886f275a23ec27c86bd1ebe1a6425b8f9291df1efc77b8fc70b9e23bc7c984b70d321af427c88f311fe3be475282751e8219fc15294029df317bc77c48ef8f7e3bdc7e385ef0c16173c2e588ef1ebe117c2308ea50cae01d42618f4104da5e34155869891df1efc2e788ef11ce21c447a84f90d7a1a642618ea51e5300d4b458f6a9df33bcc77c4f019dae3e6a77ccfa91f2d3b5e2e68f2683df02540f78fa0923b038405f47098caa52d20f7c09503de3e6a2cec045312d07be04a850d03de3f1c2e687510aca245c48a88f71256258c04a8f9d09123e4c2508fa509463a942428ef7010a14347e3860b0b9e172c384859d0f221a6435e84ff01c23b5c29e4709890a066c2cb80c10e1201141848ece83df3e747e3860b0b9e172c2e681ef1f4a3bdc7cd87510aca244c48e891712324eb443888f71256250427d84f90b32166c35e87910d323be475280992dca0bfc7b54ef98b9e172c25d8f932dd2117a76bc085008a02f2761c4bb11b7021405e41ef8b9e1b1427c88f9125a159a04ac50d012a07bc46d483d89363a2c41e4e93893a3f5c2e7849d0d8a13e246dcfc70c16236c24d8f09007a3f6c741c5cd0ea225764ae8404904300f47d8841d11b2208246dc60b1f8e3a2c2c0cf0527763dc20f7c0950a1a3f1c30581ef0b02127c749458183de02542868fc70c163a3c76b8ff91f5200c401d8901274a236c469841d120a121424385f50be617bc7418ec31df23bf402c81c9010a5e0c01781010b013b5e2868fc7012a07bc74785ef0c163c047798efd090e3a4e7828e8b8b9a1d44482895dad76159241ec5cf120a233c47a84f90d8a3f922dacfd709f107be04a850d1f8e189c7bf8e93090e1214305803d1ff217bc2da86990d7a3ca474580bf0336072476b8309007a173c0f181eb03de1014b0188d7119e2124438939f11ea2574b92864509fe03943a8883c9d17182c01e8ff91d5a148c7458309080a580c75888cf0ea25b82794c6bd0c1600f42e780e109fe23d446784048b6b) (ReplayFast.packedGroup 6 0x19747fa459983de16622cfc58127d60fec04a85cb0b9a1744a5188e50bb264cc2c7858d03f216d42cf86af0dd6137c27087c309e6393458487848f871bac1fd85cb0b9a27145dd87858a9a10b454287f68b6b172c0f487d11be638f47108cb117420e6c04d93f48b3f173c2e58e4709e62ed22c6c59f1c721634710459f8b3e2f0c2788bac8b3f13cc27b8e548b333f842258fa08b0307dc2e985d9102a16dc2b3c5cf0b96159c2c08e2b1c42034c2c6c4f5174116062e785cb09e213dc72380d31759159e2e785cb1cd238e472a80d309e62f0a2b2c46b0c11156e100855a8a2b065c2c644ff8f0a1e2430444678d5e137a230c61d0f360c14c60441d8fba078c0f587d112ed103606984e087e3172c7a08f6b1dee09dc695968717d907be28681ef07e21b142e785cd083a1184206846709423c5c7e584510ea213e44b4856488c317347cd8f9708a21d444118564881b10740f780950a1a103421e84512c6a3f2c24284b11f7a3ea49cd996a881b07bc362850d0b9e10342308fcb1f7a12c42968edb1f52240447f88f512c213e427f8f89094a03847c38eb1039a011c04280ba88c314343a8846103dd119e7ed8451107910760f7850d083a1d4422884618d8a183c76b89191282193a20ec50d03de0fc47cd841d0942118220ec50d03de0fc47cd841d1d62118428681ef07e23e6c02386c50c1e02542e787970ace33244948fbd11ea12d427c843d0825107620e8edb0a1a07bc1f88f9b0a3e3f6c2b3893110e24f5478244618a3e3f6a20ec50d03de0fc42938f9a87e3183c2268e9283df14340f7841d07e2183c7d2844d090a3a2c7f243f1883a07bc242850d0c1e173c2e58515098612ec29e804507e23e6c7de8fdb089a24147f488cd11a603849d6892d08c2166c03a8fd487e3183c2e784511d163b5c7c98f9d1226245c9d688f712560fc427d859f1e8203842334515883a07bc22f841d03de121428685151f3611342c0451583de12dc32e841d090a143430780950b9e172c2288e8b1dae3e7448b88f7125613e42cc86bd0f221a5222fc5b7098d10760f784850a1a172c20e845f098212f42598eb11fb63ef47af88eb274a24b42cd8fa903463f2c2938eda88bf3f9420ec1ef083a1144242850d0b9e172c76b8913122e4eb447f88f712563ea427d8fd301c2117c75d8047096a12fc7e18fed07e2166c7a6846783361a0a22fc4850b963d7c7e184b11fda149c2cd81a31dc910762288485012a14342e785cb098212f42598ed71226245c9d688ff11ee24ac7d484f90d7a10747af8fbf1f72166c29381a31da910762e785cb1d663aa42cc845f0f22194434a41ef83de119c2da89030a1a025420e851f0f86237476b891311fe3ea428a8eac91bb1f0c758851588a64e3220ec3f5012a1434021963508a62e1c48a8eb11f5e107446f88dd274a23dc4748fa91f961454ad395971e8e0fc47b28fbc8a2b145424496771f7914562e785cb0a2a391a48ac50d012a58d42298b8700860fd42e785cb0ea23b5c489891511b235944b1841d0a4e3a9c768961b1eae08d408886ef1b32247428796b51c8e12247d54d99ae82136c270808501b600ba48ec5cf0b9a648c732490383de119c2da83f5012a1434b1a8453120624745c3851f0f8735944898ed71f5e1f0c7e54d6591b223fc20e8fa91f592e1e7d88b871fb5247604a85cf0b9617342c784a30a6e14545848e471c9a6044ca785d28a2b173c2e685150a1e2c1472285d32e82653a481c0952c6a114c286852d0a4e20f42519437123a240c7d48fad1f962e1e20e996f1dad25a647b8916923b196c32e8584907b3f6c7e68ed710473ccc7d448218736543a3bfc65d0c111ba62e785cb0846143c72345b59fca119c0f780950a1a17343a885651226236420e8fb508a658d2233c1ef1046119c286860f0b6a3fe401e8f128b6b183c41e8fd30c1e3fb42918ee500763a0c7f244678a1a183c04a8467093e126c24385b50dd2183c3bf8e831f791dfe01e8efc8dd3183c1fc865d2d6a4f0c34b869b0d5e202448e8019006201147fc898d0efe1ba477986eb1e12182431c88208dd316b47e645b59d523a04759865d0d2e1a6c40487910f7e1eac7508b870b6a1ba4483c6cb0fed1ba636886e70dd23ab474d82ef1f521c1c4838968970f202474086ad0fee18e45c384e1011216b42404b878b4e11ea2dac3f928b2182474b8027046a5d647478e9b1d5a00f413998d088cf025428685cf0b9a3be42da8d6509f613e407086bd0d2e609c328865d0b8202fc23380991aba32e45c38cba88cf183c2e785cb1d52117c9d684669acb183c7eb491d810a3de22dac50d0c1e173c34c86bd0b69208e0f78fa510463a9477b850d1e0214343078f2887e3173c2e5807d0cae0fc2411c0950b9e172c41186510cba197c7c98f4100fa0fc447388f5297e173c05f80e109fe1af447cd5510d31208e34b869b0b820ac405f47c3883a237c9d28fa883df113404a843d08a258d47cd40958a1a025431181ef0f863fd42288fe48f8710f430585ed10463c347f084451f663c842078fe10b961f0c7e8851f0a1e3fac25087971b3239623e1c6d70f863ea47f5890911fe14b442489611dc200e418480fb0e0a158c091482388a223e4411891c9993194ccb593950cf124767e5851f1f7a3f6c245996b1e16159a47cc4510c16))))) (q (q (q (ReplayFast.packedGroup 6 0x156c3f3858d2b5a16dc2cf85652bc9159e2c088150b96159c41e81ef1c7120f62c087e5012a20867e385250a5620842ab45678b0220644058969012a1bcc3eb85cb03d2078c3e881ef122e37cc71e85670c4a188449887dd1f4a3c4c7fa883d2e2638841ca88dd12c51f7604a86f30fba078c3e886c511d120f631086250e4a16dc6bf948532a6133c6588c370126618a2b3c58103de172c48b8af10fca606c2ad87e70ace16dcaf285d308d607dc41e86088acf160440585cb03de245c71e88150fce38842b3866f09be58dc7ba49178b021f94c0d881912d2156c3f380950de61f742e581e30fa2245c27884f70c861d6c4bc88c9150a0f8c6ff4a858b6e57942e9846b03ee089441e89c50c1125de0ac822332a605e4291943e92d316044b485cb0b9a204473a49698b02172c40888151cfa07bc71d84f109ee395c5e289418b6e369a495c92b06960d0460a492b98520d0c6db455b8b02206440588111256025437287e50de61f5c2e581e30fa217342ad8e771c1e39d44a099530b1e25a44b1834129ca37424b4c5cb0b9a0dec1cd838319964dec6f349638f42541cc3949418b9a172c73a8e0f18a624542e685cb1cee02540f181eb0e2652fc6ce8ccb2b66046cac288c29263025437987dd03c61f4475a455b8b0220644058815102224ac04a86e30fce1f942ad84230aae4f3ca1f81f50402174c26f85ff012a172c389852b0b6e2fec7e38e210b6a4e74c7c8f749257025437185810fc624a62d1858903e6174a2adc55b09c1245e04a86251f8d16d631086928b0317442c085a30f8616dc2c645818b0203842e8858f0bb24fac47281f503ee245ca5485a30f8616dc2da49178ba202542958fc68b03174404a85cb0a4214ac2d185812946108c7e38ba0922b172c2e68e0f0696314a489c22107d1240e4c588c907c106c61a281b0920312dc77f48eb893e3aea474c3e31df61d6a46fc8dd1f3a12747f648dd893612847d2483d8d6e10b4270477f87f218843bf46e9812a188431283f1907a3f0c2438fa4812b0fc4374809507e2208e3f28822907b122c24e8f929047168cac3882183ea174a0f7c7e70fca4eca04ac3f10b9e173404a81ef102220547328e791ad21e1672884f5177e0894286c5a30ba507be37483f0812b4fac1f881ef0a1a1f7c2e781e903c61f442e680951c0e168c3e199530ba252142e98e671896205466282250696398c1cd8bb307be13dc27a88c71c523914c49885908121e5c0d581150a7902563c283f1012a17346b485a30f86616c2e894850ba6558c40a81f303ee089423a9637258a13844108b051756393c30484f7084a387a410c5cd104213cc27a8e35164e5332410c5cd17822ef45b2866f0b2e3fb23c2c3f10fce1ba62d185d08b331f9c26d4191832200ba2c0c5550aa608043f884e0883b0d0c9de43f18b9617343e183f11cee107473a88110dd110762e685cb0f860fc49f58e0f0b0207bc2c685b732a614cc29b8c530812045420e8e328b1b17342e58e770dd2205473993eb1c1e393427a8bbb297e0894ca587850ba50fc63e193eb0b021f5c2e785cb03c61f442c68557287e07d42e995cf0bb2163c40a88210b760fc47048cc7189a39ac7368e691c8e0d2c1cd866f08f354241ef43f18b1a20842c0855703ea176440a87e72b9e0804c0d8553287e4f3c3e193eb03de0254286842309be3f447d493a511a658dc7fa83f10c0611e40b080312c6a07bc2cc94191f410fc6765939d1d6e58d448583f0904316042ab81f52b5916363e193eb0fca1fc439a85d1294623942ec858f03ee088c2c684df0b6e208a2c6c5810fca17640fa855507ee088c2e8858f11ca528c39e87350e721fc43e193eb012a172c2db88210cba208c21186cf0b19208e2e785cb03d2078c3e88e09198e2ed47238c4d1cd639b41a5839b2bda54ec1ef4821b252182220ec34b0ac610722c0c5cb0b9a160441087c31ced20869f585cd0b96160470781ef0a1a1f7c0f186e9102a39cca5f8ccb073620843cb9892904317342c085cb0dd24fac70781ef1fd61e162e685cb297e332c1cd88151ce61f5c0f185b71c9a19bca8746e9a7d617342e58e0f0ba2528c472858f1776332c1cd86e9018623046c146e98b9617340f495ed2fca39322c0c5810f0a108c2e785cb0dd239b43e1c80b32651ba62e785810a1a07bc3c284230b961ba41118c4d297e331c9f58e090fbe07a40f1839b0f86391c2db97e50812204440a853d1cd639a408a834b30e6624c46387972ac91f0e2e785810f0a108c2e594bf198e4fac704839b0dd208945da81e90fa2026c2cb93f48dd3173c21185cb297e331c9f58e090fae078c2e993252a3656b42c78e691cda1ba433788208f0b173c2e58785264a1764ad687e50fce1564100806f09c22ed473484f51c8d1e16a5f93eb0b9e172c0f481e303ea07dc11282230ab264943f287f10ba264ccbf284e10b1e39b47238e091cd631346638bb507360d2cc4395ec8b3f173c2e585cd03ea07dca318e61084a1adc2704581812a16042cf85b732a617442e987e50fce07d4112878503de3f842cc84450822548c7d9478587f6173c2e585cd1c6638ac57885110ab2137c21685648b3f16041fd81ef012a173c2e585cd0b3e1f9c40a880b0b1a08942e9851f0b3238cc7158af11c7238f4710851128521384337842d0c12) (q (ReplayFast.packedGroup 6 0x1443eb886281fb178c31982c7126e03f40f8400b8ffe1fec1a640059dea0f54002819d00160d3cb468035058a3b341f98f552c3a0c244498cd887e73a441ea82f107e61b4466c42c59dea0d3c01a968d033a002c0028e9107a60f54aba8f5507e61b441628cd88da308b415f82b9048628bc7b943f387aa0f5c66882b919a50d3e0ce800b000a0f4c1e88ea312ca2634b148f551e7e0d54b0f8f7a833b3bd43f481f90fbe20847bd8ea32c523cfc13b8fa31e92175a005c2e1000a3bd47428e91078e0f541eb83d107e63d543688cd319d2002c751898d2c52045479f835506ae0a3c7bd8315038e3e9c631861d0db2083c11d81a910ce214c448882b01fa0b1a005c2e11dea00d411c88672722067400586d111363a420cec86711223bd401a968d07a20f543688ce9146a0f5c66983f31eaa0b840028e91045a3a141e382c710365cd42ef85e30ef21b6c06780511f4e3da47cf834f1e7e0d540ce8f7b062a3b321a7cef5006a0f4ca2696231f223e647d1419d90d24e7c43688ad06ae0a440ce834f0c8e05ac40293d0833b200cb4387e1278e067442e46d187e63d54a358e9087e70b840028ef51d2208b41e983d507ae0f44b1c89651f2a00d41f988a11d9a0c3cb3d83131ed23dec36885ff1f4e09ac30e82391e7e219c436895311ba1c0c7628cd68e070e0c1a0870291bb0b841ea83d119d20e041c18c630e0604dcb438bde91430f541e996391f2a3bd44b282e107a203ecb418f691142589c9e38975034259ac7d348a187aa0b8444983d119d200143f487f30ec60c4438c8f7b070633ca449c3d507a658e47ca83f31dea3a444b280352d1a03ec11683d707a208e4433886f1036211c1218cd71ed20cfcb8b40059dea3a4411683d307aa0f5c00288931d9a263401c968d1042335451c824311420b8411c8867103603e407d8f552c723e52450c893131a20847668ef507a6336c1788ff29127001477a83d307aa224c450957519b60b147aa48a1800a0f4c44983d119ea080c0fc8f69067e57e45f048939d2220844b2946b1ea900161e983d519ce20844b2898d000a3d52410cef501260a0cb5096231f45001600283d507a6339c3ef8f7b1dea3a4441082e1062a08c47d3889327fe4e4c000889b849e18bc7cf482187aa0f4c77a8d53058b0b947b4400587aa0f4c67387df1ef60b147aa80051ed10b1607a83d307aa58e416b830f1f2a03ec76640059dea00141e983d501f20b947668d53062a3e9c30e8d3305891f7e77a828104e63e8cb118f3e8faf1b6c9e847d18c32179cb55478599da33f41a08d1c8e3718bc32446e987b25e6a315c49f093642ea2dac0ef1715167e32a86808acb2414a3f963e8a3718bc191864b12764e44448824f00160b1a23ac22f00f2206a1aecf8d02450c2e082819b029107ae24393e72ec507a601e803b21890796311963683bb12d402380ba83030cf415c872d0eea1fec37d8475113625bc4bf974306165e843ad879f0c1a077445995d106be0d740f4818104ee22a435f862b00724ddc4378869108e4e7c08f85630c91077637d87750ff60ae419e847512fe1e7c3d0858f0e5a25bc3ad81e503ba25ec45297df2eae07ac45486bf284a654c69a8c2a83bb0cf415c81dc88eb2284457988a88df1e7c3ea86c887e3063410e85a903a5078e1d5943a832b1c6c3868608812b02540ca81e307e2174c0f985250b3d0fc62d181e3812a0654295851a832b4fac23a80950de61f5c2e785cb03d2078c3e885cd08de3984704851b032a39b42da85d92b9e1f94735858f27d6382437994bf0a424f3c663943f125615920cac475012a173c2e585bd0f72391c1f893df032916d610e8cc7044a2ed42c7839b0ab616dc04d8e468a37173c23a85cb27d6382404a86f30fae078c3e89953290a17446268cc7102220544058e6b1cd21e14736446f88de14340f982230b4616d42cf446f8a1a07cc3ef85cd0b0211d42e78cc508de146c410857b0b4a1ba465c4821812a11bc23a85cf0b023f1c656845500b218842fa85f30ba2237c3f18cb90b161f74267446f8b023f1c23a85cf0b9a11bc286882103ea088c2da8cc528c632b22dac50f107a4fac23a80950de61f5c2e781e30fa217347038e6718960e6c2d185d1123a20541a585b51cc511be04a846f0dc21b8c49445818b525212237c4750b9e1734410846f0a1e2c5a237c5cd0b9e025423a882107f614340f984ff0c12168c287858b0b0211bc46f8e44907b202c411c5a70ba1208628681f30fbf168c2cfc5890fc617420cac59f11d63e920c8c19503211f7601f8ee88b3f129424e8ea48b1b1eec34d458189fe1dfc2c5455baac21e8223ac55b1ad2160440c880b102a17342c6859f08ea393c6fe8e530b46025437987d703c61f442e69953290a310465d878586960e6c2dac7dd2d9661ca23ac55b1ad2160440588150fc602542d195630ba611d40f985b50b12149446f459f8b1a156c6b48581102a20442e687851cf116362ad88230b0115961cd89628ab716043f280950b9625a42ad880b1032163441085648b1b24542c685678b6e654a2b2c8190fca25dc0f78c37069637ca2adc9690b021f7c2e581e30b9a205440c85671c1e39cc3ee855b1c66190c4af455b92d217342c088150b96159c73988191c1e1f7404a855b0c423dd22adc5cd0b962c8c59285811016) (ReplayFast.packedGroup 6 0xd5467383231edd0146140827304623f8a026c203040a07e40ff8f03009a0c547b780fd1fc6014414182771d5e58a47a240fd9e0607e40ff8203040a01347b7831500a2588c7a2800b000a09d475781c701de5042028c7f30fd21d941ea83d1027e1ba2026c04d1d5e3c0c07e8fe32c463d1413a805081fb3c0c0268eaf05060142026c04d00a30adc101820503f207fc1ea83d11ede05e418d871f0dd10136b148f451e060adc00580051d22080c10281f903fe0f5413b8fe309823d247ec831b0a4a3c1c7988fc91f763dbc2b884891b95002e1fe80fd009a002c757898d062a0472005c00b1fc6013407e87bb00a20b84b08405180163f8cb118f451e0609d402898cf1fb10146781800b1fc60134b118f4504ea187c01e824110de235407e97690f7618844808fba809b03f478180511eb600f430f800b1fc63e14026822d046209fc1aa8d550a423f22026cf0300a23d6c7c2800b1fc603f401e861f07fa0f5c757898d2b2e3d141aa8273009908b67ec8f0300a23d6c175827f319d03f67818fe701fa08b2118d6231e8903f60058fe31fce01447ad82f32c463d1413a80fc845b3c0c0288f5b05e600f430f800b1fc60ff4757898d045a3e147a4859d1fb23eec7fd848f2d7908b60058fe307ae565c7a280511eb61b64179803d0c3e09cc491835510ce21b46aa93a912a63f24a0f8fbb0cba3bccb3c8fd882d70d5466d411d87a60f44b0f40a98f7e5842028c3d307aa01447f380a905c20c24aba8ed8815358ec02883fd07a60f5405495750a7102a61fe896501520c3c7c2827f01fb127cb6b40a9ac7601441fe853880a30ff44b2861f07a60f5437996df0dca3b6416c969106223b4c7c2400b87fa0f4c1ea85731fce002c7ad89650dca3c0c25582d905060b84b6b400b9e060144049800b1e8a185c1fe803d04ee2634054824110da22ec07e819b038e07247c28fd906aa0e9207ec00b1e8a09dc30b803d01520904435940700a2024c1fe898d0ae63f9c07e849d0b3d03f613b879101fa3e141aa804c81fb0f4c1e88c7c8153014404983fd131a002c7a28277007a15cc7f3861707a60f4417082eb1f0a071c7bb83bf1fb21e449bb84a70e1101460058f450caa185c1f68e911d5e12ac01b827d00f23c0c028819b2c3220bc41a93a910de3a7412d816b048101460058f451d5e3c0c0288f8500f209f401b84ab0caa185c1f68e871d22080c10283c703f207fc08e93a91d3a096c1ab8359052205ac9e694b710de20d40548f6f064603f20b5c22d057a0aec2f58247103504761e983d110ce251c120859f05c21e441df4051abfa0bac9d48867279900463c883bc8017002c01b96291d5d002e0058f8507ae0f4cb2e8fbb092215cc7f38617002258a47578f0300f60a1432982eb279a52dc437883501520e3c026c5291aaa3f22008c00b1f0a0f5c1e9965d1f763b6417696290922185c757828500f60684054883510de0904781400b87ae0f4cb2e8fbb092215cc7f386170cda0ff41f68e91045a0f54b148eaf006e01ec2038ed901f2002c3ca87bd099a3f640d18c7b192a5da4121949480170f5c1e9965d1f763a44b148eaf080e3b6400884911d0e080c10283c703f207fc0cd81d11ede0c8c582800b05063c0a005c2e7064603e403d80370922194c30b83ed045a02a44178833106e22449d685eb1036211445689510462119474c87770db60144026811d1e2a0614354816b00164f42008c3d707a659742038ed901f258a47578fbb092215cc7f3866d07fa3a4431887bd0f2a00441248247160900461eb83d32cba3eec03d80370922185c1f68e91045a004446b940c960b0f541eb85bf1a791e561e983d1078118c676c8eaf1d2207e40ff83d507ae13340e88fd9034631ec1228c94880f3eec2b98fe717ea3f642948fc90ae2101a2b9c61707da0f4c1ea83d7162e3d14b2e8fbb0ca61244b148eaf006e242c03d88cd11ae234c9d6884912a6119474c8b051db215cc17082f5060e3d6c7c282d90bfe5fea2b9c8ff0ca63a441168e87078e2c8c7ad963b1f921b5c07d8509318215ccb7585eb0e0a048c39585490f2a18c4b2d4b23912208b436c80f90bd6206c1249734960b21c478183d307aa4f3417082f316092c5e24e8f0307a60f5413b96d705c20c241798ed9160b55d47ad4af185724942567c17d06b52a1636b80fb2c4128e6249840086cb0d9416f4a358c3a3d3a517d8a3285127a61ff8c5892f701047c749778ca6122c340497583f60dd21c4c7ff02fe16549fa4181871206024b7c8132e7125a61348963810e61724afc7370ed123a647490c1093a4252498cad1159e00ba495c9e913ce00ba494c9293086311a494c3470696300248ec2131aed245e31990a8922b128c250909291d703fccad48e9893e129499f48df893e129499d48dd8cba1202450cc231b660cec6b7489b8c0617d434d489390c6418c243906690c7127c24692a0904340b4139904e8fbf131cc9084ce8c57127431547d7850a407a374c6e931651de630f861325511c0e30898cc8da356ec69686771cfd18ce30085f30d250fce2f68438869f08cc14f434d8506341a186c347072a1bec18642cd859a0cc2162d539039d0676821923f236a09d484940fd806a08e443393a904b60a3c32a861910d6501c448939110e208b4be696c3041a1ff407e824f001a))) (q (ReplayFast.packedGroup 6 0x2a840f08a67079e2ed466485cb0fc20a9c42e8c4b15ae053c2b389e29897052c6254b2787f20fec3ba8b269993078453383f707f21a7c35484db15a9331e1fa83f708a90a9e0f08a6707ee0fe406480d1054e26d2662cbb5033631f640885b731022f825dac791176a18cc1558ad515a213a427389b5191a2b7a5dacad103360fd41fc982121510aae1fb83f9162d0a9ec378ad483c333145da8c7d054e2b9c0f08cc705562b7c5918ad50be618041fb83f9147a0f0434a867125ea134c97f41e1998e33145da8c7d054e2b9c1558adf0ffa2c8c56a86a50b9e283c01680230be600a430083f500360fe41fd851515b61dcc2ca94bd126228f434a8671114e25fc26480932f960784105886513c62a84c818ae2998f2ed463e8cc5054e2b9c50783a314790aae1558bb4998b55445da4cb187ea0fe42e184c498fb2ed41558bb5054e31f45918ad515be331430085f30d2a0fd41fc80b52f7d31f65da82a716462b541558adf196231f4662c4e715a132c62f9860107ea0fe434b80b50b92131a63ec3f507f202d42e484cc989b05341e694df2afd312e1fb83fb0aa930a634a84c8982f19c4af84c1583e60fa25fad59501712eee30285f307ea0fec29a8bbb0a652fb633898d8976b0a845da4be1805a0fd400d83fb0a6a14cc38f8148978b026c03c4bc38e6a606a550c3f707f61cb43958aa11c262b5a5dac2a517692f061658318977705143934bb5936a2c8c56a84ef15bd16a62d48b04975b0fdc1fd81590aa92e1e11197d496cb202c2ea4b238d762c8a593cab90ee6145456d4b2387ee0fe406e84e2962f1abc26d4b05831a55c254cd54132351f2e06e87ca830f447c8928571224104be0c3812f03a528d6be3831e931b085cad749238c421a5a489d1b7255a0bf489a47b38f661eac3fb48df8e3a1d9a45dc15711730cdc456c6390e823c82419c7ad2d0920be1c195f08f3718e439a8f208a0b179428247958d5e5d3a32cc6590cb61fda318c61f0c611dde39b95da8ad717bcb39451b8a3615ac19f833b1ae91c2e17e82708db71cd4c3646d9b18e63248da860d236519ee38587150c1118c601e96608b3f474c3a991d68b3b5e149b545739026257a2b5cc07067230aa28dcd5b182e0d146dc44a7920a18bcb1e44658c721cd421d4461893e00dc2014407846601641fb803f0ad50fb62529036878f237c1e390bc874b12741d243c791be127484843a589164c9a1acc07b01490d5e24f906e85df127c80f42bd8c2218bcbb942bba3321d448ce42718c3e59ba12dc03b09525ca420141738ac2053c0b985488493034c233424782b21cd42ab42438db20ba428d42319016175a116c62f2d3d081629790f6824b5fdc5b540fd811e19a413640a98afe22e2051c3091d1101e60be838f035901462ca97ca809b204c4894011867e54da005c0791fb202a47f18f0300163e140088eaf2c523d1413b8619009a0f4c1e884a100a2071c76c8039077a1e44b31859e80f30044757800b1f0a0734028401187a20f5c1028f4500f23c0c01a80a91fc60a0c092822d10de20d405180e107a601340058f8501fa18644359407056a1af4008867a845b3c0c05496ab1fc508160548fe31e060a0c01a861901fa04940058f85009a0f4c1eb83d12cba3eec1de807b09321e44a9840a980163e14026820501523f62102c7e903f2080e2c785d6824b002c7c2804d07a60f446d740fd87a60f5c32a86531e8a59747dd4051809a0f441e9800b07763e12005c00b000a07e40ff837b01fa3b640288203024a06942958fd8840714ac0e94125824a01341e983d118fe32041bf8eb8824b03f476c83031e05014607e8ed9009a0f4c1ea83d71fce0c1c78180390c3a080c11f886710da21c44a981251fc61e647c48d6b1532357c69b8fc92c763d6c07c86d906aa0142092c0fd1db23f9c1838f03007218741018125047e21bc423804d001600141e983d12d5a3d1413982050f363f6428f8fc927a60e6c1c78d60840b013467242039e0603f476c8fe7060e0dec00580050fde1fa43c887c5045a147c7e4412581fa3b641bd804d07a607e40ff83d12c2e3aba07ec00b000a14b41e9804d07aa55d47ad80fd1fce0bbc1bd87ef0fd207e40ff83d11fb21f143cd8d6b1af20d541c08f45191e58a40ea40fd801614c4002405184e23d12026c2e1009a3d6cb1d8fc901fa3f641018f85024a3b641898f031fce118430e896b10e2014411d41259e0601347ad963b1f9203f47ec82031f0a069407d82e100720494422886d00a257ba101c04d1eb658ec07e8311061e14da07ec04d1eb658ec7e482e1040608140fc81ff01fa3f9c36b82311f0a0c3c7818ed91ede187401c823f10da254cb1f8fde846303f47f3804d1eb658ec7e482e1001600141188fe30f3214b476c8f03045b1b5c116423181fa090c118800b000a12fc00580050c4601347ad83d307aa1a6c34c85ff05be0ac4b62424381fa3f9c0268f5b2c763f2400580051d5e14b476c80331e2221144368a351e0508c67f3804d1eb658ec7e4800b000a14b476c86d70f220b84781822d8c3a00e4b19404d809a3c0a07ec00b0a560012026c04d1f0a0b84005800507a60f5c02880fd1e8a588cb2e826b2c523f8c7dd86511d5e186424c8035296e3c8c3cc8fd90a563f9a07ec04d1f0a0144748820307a608140fc81ff07aa) (q (ReplayFast.packedGroup 6 0x49a10fc73717862a341fb821f13b2157c6dd85b72c8209d414186992481087eaa9821f042e26b4502809b01325b5a4b5c3f507ee0fe494f9087235a48dc98c912d02da00d413a812329d2507a0c1c3fb07f21454548837b07ea060c91c908b235e09d4518418395361dcc39b858f07f20fec2259641152a51044b589892326409c8e190cf117a05b401b8a390aee235c0c18e9492d759042f9860107f636ec4b590490d2a09dc856496b8be618041fd8dbb2c8209d4141869524892116188850987ea0fec4b589ff0a8229148bc905521ee494c01a99012c1a210c42288ff10da14242ef9724948b25ac4ff81e90882291413890c4948b11042a083f901f629148ba901d22fa5834a198a38948b110430f840528ce23340b688d9104a47aa4ffc3f507ee0fe493b926b22f643e482b925503d2187cb6c94332c1925ae1fa83f707f649bc8bf927921fa4964220870a9133163c1fa83fb142a2c2c58a8539041e05fc6c181151e59224614191a289c700f430f84e290ff0a0c83545c988aa2bea271c48f1a865b8a21fc1cb0291106e39b833288331f94a5143eb83160dc21aac43f06a908e611c841b087e0fdc1aac44d268d0b2630f976884730fd48d8823906aa138c99b82c905e214bc89742c987ea138c99b8355236208e420d852f07ea08acc3a912f0592219caf742c987f60fd499580ff0dba0fe499183f7263a00a430083eb112223fc164850906a6106440d807d04de48ea271c3f506aa46c430e82f3254a08ec1fd83f526561b7443689532c7e4cca22ec44726650d561fa91b124e20d5499b84e305fe1172271c3f5236249c41aa933707f60fd499586d70c3a4a9427187052d4e25aa271c3f50ea64cca1aac3f5236208e420d843d0a5e61d4897835505c20c4427183f525ca0fec99580fb0046006c7698241211a21bc423940a89c70fd456a435587ea08e4297912f236217245184239883610f4302802307ea006c1fb83f907f621fc1aa807311324c74991932b236215c42998535047205d42aa92a509c60bdc17292e524e25e8cab88a5089c70fdc1fc83fb15222a34ab88585082e07f43f684e31515226620d83f707f222649a0844326ad226620d887f091e22644eac61f1f8922661fb889886ab106c1fa83f706aa46c444cc43f23790d5643f802d07ea006c1fc83fb00d62754991932b0ae214cc29a823902922c14528423985c20c4c18a927125ca3c9436e80ff1212226443882c9047208ec1a98355006a186491d908d326e4cd24eac61f007a36b49bb487f88360fd41fb9331087e4d1220dd4bf0835125e065887f15162c8c52f441b883612144ea802d07ea006c1fc83fb092e14e40a4817713fe290455c8a4515b6515c153984114612b6e2f986010d352ae61fd83f50a6617cc30096b8892f106c242802907ea006c1fd84970a6a030424285f30c020fd41fc8a4114931ee434d4a4587ea0fe497c4a41a6b22ae49918499211912a6014976a892f0fd41fc852f13fe4d542549323092e42324ffc4853041106e20d8a4493330fd41fd85bb0a65106e20d899907ea0fe41fd85c50a6a071c26349998836275401483f507f20fec4cc85c30a661eecbb584cc933318142f983f507f616dc2998c7d0e4d172617e92a488b7496c17992d08837106c1fa845b2be64b9222dc41b13aa116c2e4899905ee57cc22e4999950e170c5028a9b073623b69f582a690ff032406889ad0b522a2a2e4c9d51462116c4ff8393284a0a9a22ec3f52549116e20d83f507f2117422d95f3264511761fa83fb2be64caa22dc41b0b762c1422d857114a1116e1fa95f32661106e4ea80290c020fe41fd91c523962b6c43f916d0836468c5188a4504da09bc0f08515072a0e4c5288a5b13fe15c42e491d088370fd48d889d5005a008c014801b083600dc01d902921a2071caa48a4100da052220dc87f22da2b6c1fb91bd07f6472c1fc91c507ea46c4014860107d62664136826f164614541b18a4914a2460422e845b083521fe56d83f7237a0fec8e583f9238a0fd48d889d50c0a00b41f5822f00fa195c476887f283e0d4c16e918106aa468c56f841b81fe100446693ad11fe206c231841b2c1d2b7e1fa91b1005200dc01d902928024342476c3f9238a195c03e83f7237a23b4b4d4adb87f247141fa8487236127564ea82e107ee0fe46dd91c5237a134c52484db09ba1f9c56bc1f70bb12ae62488ab893ab0fd48d883f513aa2b56309933293ab0fd4170920307ea0fdc98e8635005200b4011801b148218142f986010bf608ec038886710d24ccc95289d527224e7ccae89e295a3078413644a9891e12a48514ab98956428a4bac2cb06660cc43f58974956b121cb4b4aa1838e02e254cc7372c81299e29784cc947b1fac3f18764941f15c478f49e38c6a61524dacab51c262cb242ec2ad054d16a61fb83f930dd0a9e1538ae72aa2078415a82a715ce008c00d802d005216a4498868f196116a64da82ab09d22b52153c2a7141e1e442d485bf153116a61538a0f0b760a9c50785a915b62b442c8821d0f220fdc1fc85d725f61f9c56f863309b619bc9a58ad509a64d72153cb2703c2299c1e78bb5198a2b8c55087fb19920a9c42e89391162545c51e485d8b96173c56d8d6915a90a9e15382092b5a2ed2153cb2707f60fe455c851515b605fc6628ae30ff6) (ReplayFast.packedGroup 6 0x603c48b45738b6e16e42b98b1494130e4c476430d861a18d424987d892bf1dcc30285f328ca257c37987270f420b844c48123117a03ec2bb49ad824e26b4502c5b9165926b61fa83f90f2216dc58389ad138627fe6468916935b26b44ec89dd8b6e2c1a4ecc2ab09d22c62053c12700da0fe40538b2b102216dc2dc85a3160e2cb45928573139a2c6422c94bd20f22ca404d8c8d13852736a5182ab138626b627a8b288ae70e6c4d640a78ae601b42db85b9135a0e6c1c980a7162a2cf42af8811113e528c04d89cc8ae7049c036802d004600a400d830d0c6a1f6424985b70b72168c5888b1516162764379852f0e3e2a1c4af811b1256013411182a72aa62a9419c857292bf0fdc1fd895e93b3168c2dc85b712d725ac4d6d427054d25ae0cd889892bf44742a09120913f00a430083f507f6227c2a09027211636ec1cb827303c209b4824489f805218041fa83f7210e40946dd8273072e2b4482247d987ea0fdc1fd92e30a824b7a31ac3f707f641dc2a0907a8c673cb4c8e43df8792556c1ef45d5998e2792159cb290566270a053c39b07262cf44fd8a9b0e3e029a1efc8c71b050c361fb83f907f64bb42a092f685930fec2aa981b040b07d43f285d8824f606c3f283f707f65f442aa406d87ea0fec03682e1024e2f0c5d6820505921ef429c42c98c0a17cc12ec3f507f61c9c29c412780da0b8430285f3024e1d1412e94650f7a1c9a12ec12700da0b8401683f500360fe429781cb029209742db85b904464c9450a8a290c66288437d977684bb01b42978127061a097430282e1005a0b6c1fa83f707f20fec1ef875523d6494c828925724aa49648ba80530c6a110416485412f2d0f7e30282e1005a0b6c930896b067a2aa212ec2e10036072c0168149022a0dec30283f907f651b416e97eb04ba2cb428a8b2529ba083403589c2877f4674914827520e50c36170801b039600b40a4811506f6163c15383471006083c1ef88c3118e227c42c830d0eee17541df8b348f6f0fe41fd94750eee2b0c28a8b248bab1edc2ea4777841e05fc0d545738b1e14244c2898b114a2324ab797cf0a8716ec50d45098ee61ffc3d043bf87f20fec28a85af077d049e03682e10c0a00b42f986010bf6049c2dd850905b6097459589ed0eee1cdc2a1955304420f122a1c52f2bb1097630282e1005a0b6c2f9825d0f7a1c9c1e283e712bd097630282e1005a0b741b1835305b60f54bd1802907ea006c1fc83fb0a7205249e2825d0ae615049a990af239e491c2a1932e8ae70fd41fb83f92686427c99091c12486150e03d8493006a187c13a86570ae6503212ec2e107ea0fdc1fc825d0a86187417f92af20ca487c94f807b2ed209d432b8573ad1223322a1c0230be600a430083f507ee0fe48d691b922d2409430d807b09264fbc32b9769237e23343df93a9275a097cb28828d09a20f1434a82210566603212ec3f507f20fec2a0825d05fe46bc8e1902722d6186c2499769119a4eb4b4e425d87ea0fe41fd92b9232641a491092a300f6124c13a865704ba11049f297628a1301b41fb83fb0fb215cc284852f12d60bfc2a1496b87ee0fec93f854124f51f6659586010bf6049c2f98605320627b22b9c3f707f61f6428482fd0a8749542a092588a130fdc1fd917f0a8245ea093c06d05c218142f98167040a519437987bd0e4e049caeb82e102ce08142a185090fb216dc2b947d987ee0fec87e854121f115ce1fc816d023641444b592568a870b840b3820528ca18142f987bd0e4e00b416d85038e6e10fe4088768840b00b400d843e824f01b4170858f0c0a00b41fc83fb024e0b6c16e87770a2a2cb45928773320e15cc153412780da0fd4093917924a649d417e8204824f01b40938a1b03961714583849f20a2401417e901c824f059c170802d0036066c08d814921e60d1419d82a70ae62aa2036c37b0b1e18142f986010bf6049c2818115039601b42a1813f0fb227b450d89ad0ece2caa4d6c20b0b1e0fd41fc85b70b4616e45838b25165a05fc3b987fb300e6024422c66d0eaa4dfa3ecc503024e072c2c7806d0a8604fc187811507ea0fdc1fc83fb1c262f0c3ec8845144a2744504834324a6414492b85b712d7124c50a484597860fdc1fd8e1312d62764422926120a21b5c01b93b90ea24972422c9dd074e0ed4422875504e246224b5cbc307ee0fec70983f524a649d44ee8755074e0ed4422c9f7167a2b2c105957c8fb311143ec83f707ea49ac8bd90570c3e124c77547d987ea0fdc1fc926d088249da2a1c02d003605245d68a8c80db0dec302802d00360fe41fd8845061e5bdc50282db05ba1454548806d0aba260424bc7372bb101b64ff817f0b9a04541fa83f707f62a0403689ad041a125c0d588530fb220ac2a1896b263527fe1e483cf03c2297a4b5c3f707f642644b591ba8fb3247c2e685410a8a1f62422c8450a120fdc4ec854122f6495493d803d0eaa63124ecc3fb04e245fa4b5c0991b75211628483f707f20fec2ae844124ee45ec93c905724f6187c36b94832ed114261fa83f707f649bc2a0926a8a07049ca32421fab3257420c1c09927e9049e302802d0be61bcc3de852f108a1c9c28482db05ba0d8c1fd83f90a2a2a441a98bc3151a0fdc0c185410a0625ac093918f219a05b4c9689d8824f2f0c546854107ee087c832900d02da)))) (q (q (ReplayFast.packedGroup 6 0x1726aab8a6a83c308d411981e1074e17220f0c235046607842e4495f8b6e14da0f0ca5d046a08cc0f083ab2aae28ac53c8a01046a08cc53598a1113619dc05098d920ba0b9481645f3832e17ca4adc723046a0c62495c23504660ebca2f4917844a163c2e948ed8d6a0a7a3d3c21d28b51e963d387cd0f4922ae12986a728fa1b221bac7eb0fca0e9c60a8374913f14c4293936691330dd41b886672e21217600d880f28ed211692e92610ea2496a3b1c1c9010a538a302c62f0c26192a300c395198517ce11a82330f1a0de22eac20f041a26ca2dec01b0402035c06d897b02f116a6ba383da87ef13d42738b4e86c3084ca4089ee8053186c2024023a32a4b3c13b922280370fdc21e802300360d84014807286c30fdc1b085a900d627ac15884eb13e50fe62de8b8687ef0d8466389e50053640c01443f5901e1d8a1b0c3610be618041fa83f707f203bcc3785d505621814a7a8c288c0b17cc30083f507f21a5c8548aeb161e13ac58145d580de0d866638360883b22ac43443fb8fda1f121b0c02302ce227a164c3c902fe4fea155c737066d0a9e06494df328909761d4973884734af483641db83b60d820b8c8010c861072060c213309901b6336950e805b23fcb0740298f86030452d82ab01822a6c59e817113f60d242ea86050be61c9c03683f507f600a41538803005a084c1c88a292e1204542dd853a83c30ea41f54029805218041ec81e104da17cc15794270d2a0dec12e82c882e30aac0608b3d0c0a17cc39380290c0205c41ec81e1055e09b434a8999059105c654d806d07ea0fec1538347047214e41c88139078a4a52016c06d005a0fd400d83fb033605c40a4984a8f6f1bec1df425d8c0a17cc155872700da0fd41fd82390a7214cc12e81cb31a5030615586050be61c9c2f9801b00da00a430083f507f20fec29989990b4616dc34d80c114820b245438a1504da0e8444c81e0855701b42f980290c020fd400d83f907f60aac09f82390a6a14e42c785a30b7616dc379869b018229041648b1516222c2c50a826d0ff61dcc1d181e12d52360a31ac06b05690aae155806f108a18d2155c7b710ba0aac170806d0be61804476843d04721a5448b8671108a288248bc06d07ea475413893348557205448b82ab11ca2692155ccc7102a0aacc2c94af143228442728a14922f331c07088ed8046227e00d807290bb1edc51488458b762eea3ecc34b2f6d1ede0cd83f507ee115431ac0230be600a4300801b00e6323434a9555059113362db84cc8bf70e3ca3945d587ee0fec0a7814d136917261b8837303e61f8c1f442c980da08e4014976b29b101b61fb83fb00da0b24c0d856d8aaa150e3f2984485930b241fd806d07ea14d409f85330c0a17cc11197d52a361c9a164c06d05921704aea8bba859301b41649425054e18042fd85f30c0a27b401683f500360fe41fd8a1b0a6614d45f0814916561c8c18a831306962cb41cd928d2522494494b918b09c64a4a164c06d0a862f8416485610abe331c57d42c9859227da2a1c06d0a8617045dd454380da5752254c39b071101b6254806d0052504a254c5bf095201b212ec6050be607242e3825c882f15b4b5d84008567114498f41278de61d9a051c7170ecd01b603680a300e201b40518127056615742db990316210ace2db8aea824f01b4093980f0145049e2dc8485024d028e1fb83f905660aac6468cc70b7616dc2d185d50146157c4e889f113d6268420b84590136425a051c2b3198e16dc2ea85a3191a0aac57a80a315de26ec22c809b0b910ace2a182b31022331c2db85d50c6a157c57c94a309ea26ea31ac9f3294613d44d045d5805a008c014801b15d6157c49545c987ee0fe41fd90970a8242822a1c561059315742ea42b387ea0fdc4fb855f0b91049e1fa83f9122d01b61fb82c900d9029e1028554814716ec508406d80da028c0538b2b165a1fec1bd858f07ea0fe42dd85b70b46286c5838b250ee605fc09389c3041a026c02888450ab5049e58383f507f227fa053c06d01462cb41bd858f0b76204463e85a314362c1c59289cd02fe2c6422c94bd12b62ca44928c8d10b657b44e140a387ea0fe43df85c321522c1a036c8ed13ba16ec50d80a7165616e4596812700da163c05185a31649028e1cd820f10060adc05197cf0eaa0d1cc048a8d022a0c5a051c77302fe0e6c10783f507f2231c460885912ce1edc0d688a70f4203e405191a0824f0e6c10788030b1e0d2cbe785b70b46231c4608b07164a216445e896702fe06b44ad8499114d029e2dd8a1b00da163c05382a7140a0adc30285f30c0217ec1cd8127151a0acc554947913da046cad9953b0f6d0ace3ff839b07f20fec15c833915865f3c28a88c711822c9442c89670ee61ddc17a87a0824f1c7c18c40a78b76204c2dc8b2d024e305405341278ffa2ca41598c7d13b22c1a053c5bb14360f642dc8b2d03c229c403682b70b1e00a43008a4d04da0e8c1b8932930ae2b0a036c12700da150c03680a68ae7085c0e7830d83f605e2053c5b70b7616e405389d10abe331c50840a7944a2852036c573014e26b403686350fb200dc186855d0802235c42485610e8a163c2db85b90b462c5458587fb02fe257c297896a8ae7029c4d6855d0ac201b4504889f0ae6026c2dc8a3113f626841cd885c94631214512c3f507f2) (q (ReplayFast.packedGroup 6 0x27b686b82e7230d27ae11a814b06520cc451949e5b2860eea4eec7ff32812766404959093af26cc4d88381134527460a281d0939b0e0c51b49c39386287c59c8389165d270e40289c3144e2ccc0bf93f4938719c44fe8389149d26ee4dd89fd070228da4ddc37f072e282a4dac2153099095e51d8ae5071a2ada026c9b5046601343f3829f03ee56b412b49b5afca095a4d4c5a50905268627684f7163926760fb94ac863b02641d1838884af013418e82a504ad2276100829e84af0a8c12b889c93130e0cc8e489d913a25ae27384f5137d22764e384e916390c7602682a3137a0134119831d161a1ac414f834f83ee4c9218ec04d04ae13bc580425781ba1aec1a7404d809a0c7412b82b514ea29ac278898884af227412b831d11361efc6d2489d902a0c745358c8d135213a49da8a6c863b53e418e43cb80de0ad218ed501009a280453c8257078217cc5398a2b009a299418e87ff02fe16540c189a9113a542c33883ca913b0134532820f2a0228021c7c0b52a820ad2160d5410d29095e013801912d6095c05c89b53141095e0268a6512d62804107838f0cda0c7451589bb056a26a435e809904ae1a3c53c87ff1b0601444638a73108222742768d6914d9095e515896b14020c744dd89a1135202641c7804d056a420430990350c5e08d4829823320821af44ce8603045229ac44d84f330761924531893b04ae4e4416085ea93770e3c2fa8603133226d60268a6512d62804107838f0cda0c742fa8603122e53d453c86952a1657a42d28a7292d70e3c2fa860312d61704b82499985621a5a4c4c06f14d125ae2e0838f009a0ad4451d541113522768109035210218bc3098649127603949c880c70499172615880b887970ac453a438f863a08cc51598a5009a0e3c35e96ae871f08cc18e8a2b314a009c00c8a75056202e4aa0994c863b28ac0268a6506fe0e641c88a6314f224ac52e41e1846a051418b41278b2a1422026ca2b071e298402689d7004e180c11985c914ee0d0c4b5812714ba0ed41d983cb14f20abcb8e8a752ed62fb2093c96b071e298402689d70b9229dc1a1831d024e078453182b903025f7c53c88a3076e2274500811b2e8525ae1c78a61009a275c2e48a7706860c740f08a63046a21345788a5c909b08d42fa860304660c64157918b24361c8c13b8695253517261c78a61063a08d4013801910260ab44d485c92e72280405c85fb813240d4830832320a5172615689a9055e29d41c78a61009a275c11a85f5004e180c00c85c9067629741da993514f21a5450080b90ce2026481d832320b9172615682af071e29840f08a63046a17ec52e82b90b9245d22fdc2af14ea0ab42fa80270c0608cc00c83b5326a29e434a80b917d90f2e02689d7063a0ed41d98a7912d628021c7c04d13ae08d49f68a6f029e0c740f08a63005608cc00c841b06660cc453b87290fca1fc40fa82010ac20fa41c78a792b2a0ed4500814914ba28ac0be811b0692431c426827521d10e3e53b831d024e078453187750ff60abc53a838f137628aa1c7c04d13ae17340f08a63079626144bf890f10ca1524352841509c229b2026c235009a51b4530404d84420c7409381e114c60e3c0268a5d28aa266453c8a0114561dd40be82ad135217ec42c8989136a26ee3fe86710f3d17eeca2858f2fa901361c7804d03c2298c15c8127046a009c3018233003228ac15782ad14ea17248c491612e3a461c338827d14f22fd480e45c994ea28ac09382350bea009c30182330032172417e89bb0bf61a54b8e9595243202e413a905e937728ac11a8027046609dc338828321ce29e481e95952a9117ee11a80270466441490b82752e3641722e4c2350c0608cc93092132e3a09dc92f438f863a049c0f08a630c0e08d41198a770b92297415c833d24c249449099175286a0e3c92f45c9933228040f08a6328aa29e43ba8a77055e29d4400831d024e17d43018a2b0d2a19c43cf897f115e57442e4915f0646466a2e4c31d14ee0abc53a8801024e0784531945514f21dd451586710f3e25fc45785f50c061a544cc85fb0b91266611a813707660c5a2fdca2b03c2298c013801914025744a8a832304ea266481d45c9804e08cc94d98d907665daa1c7c27714550c761bd81e114c608d42e48a5d06320c5c3918a79071e26ea093c12706f61bcc0f08a63046a17ec52e831d14560e2c4ddc145140117ee09385c983c2298c1c28a2a824f172452e812714f21bec53b81e114c608d42fa86030836298415c8a2b055e29d434a867124be0bfc8c34127824e565450045c9824e280437982350766051418e41278de608d42e48a79024e17ec52e49a18336009c00c89a90172026481041279342275c0938a77033600ac00c82e10692046c0a489ad846a43cc17990c69343049c53b85c914f2066c0f08a63046a009c119801928aa2974a368a6114560cf415c9175242609d48288999855a02e22fdc3b5063117260f08a63134226644eb820b135a045451585c90bf621644c489a5136b0abc53a49ad8de60784531823508360c6c5308a5d06760ae408d90f2933326843c886f3133126963fe8c16933301340f0819b078608d44cc49a18de608d453b86fb14ba25ac4eb8999827e0c6a4b5c96b0b93165c2e4496b841629dc3fd81e114c61dd40be82350636045451598070cee) (ReplayFast.packedGroup 6 0x8d411981c928be0134013801927da02e4411882f0cea173479e8ac104a6292a417c1c9101620bc4268a4f1496169c0a7895ba8a6274a426c20d009a0324119809926522202417c1c9101608d4119945f158a2b042d3814f28a6277a411c1c9101608d4119945f02fa208c5624675809a03241e78235105607c445f888d323a1f3c4018295083627fc56445c99016547212bc04d01c2095a1f5c0e1046a08cc0e4945f156e01340138019017228ec0f0c25303c10e3ea13838f07020e2c51d438f846a08cc0e4945f284e26ec55b4389a8da2782195cab702fa2832160c23504660724a2f89f112b60722147c04d04af0a3415a42558a62131a101c23322ca08d490a81c924360b9450187230631078611a82330716479c90a9041013226cc4fd89af06460ae442689aa83b702844de41c98bea180c0f0823304ae006401381c9071202e4c5286950d9a5f940e4825703c208ccc5089f28393076c02681e10392094c12b82331136629491a828f329907260e4820304aa076c55e85910b022b120edc5f50c060b040f0804d284e095c1468233071e62920e4c20304aa07840ed81c9065619c433b8ac72a822af2195c1e104ae009c119832b1136504cc52432b83b6095c2fa86030b7e0b0498741c983b6095c12a81e1009a17d4301823304a628048b29231039248d434a889b097a1af4242922b0c3e48cc317844d2c7a5d8a0e4c23304ae01340f0825322ca08d490a819b04aa4ca433a81c921d60a4607c82f127910a3e11981e104aa19dc9948671016a09261588b0c83b7080c12b825503c2509c0268027046600641248a0d1416094c3ba81df143e076c2e4932883b71dd43ff882f03b6543a124c28f0406095c12a81e1284e0134119832b156e094c0be9517246222dc45a88af10b2222c4bf9945134a26cc56e824905210cae147825704aa078402682331b0622fc4608855115e220ca8b832b07d64ca413b98a10b5646921f5c1e1009a09546c188bf118222bca8b8967118e21641018257046a009c00c87a50de60e2405c89f714424df453e438984ae07842fa860304660ac434a80ef3149092612b81e1046600640698249271252644f9432b851e080c12b81e1009a17d43018233246254a455f832b246a0a2434a889b293627da195c20304aa07840138233003219c49948ac701725264124428fa84e078412a825704060a3c0268a0d143a282c3b982532b4a06140ef88b7116a22bc50f88bd111622fc2bc952913ea115c1248a16851f080c12b825503c2509c0268233051e2b6456287ff04a66144c58828322c90a3e101825704aa0784a13804d0ee605fc1478ab704a6545c45b88b5115e216445e888b12fe65142bc89a51366115c56e8249052354a4569428f82fe095c12a81e104661ffc107828f27e9080e12b825503c208d411985f306e228240c5829104062aac503820f0b2a0e24147d8d72a15080e101823504660dcc3f1828f0b1e524a147c23504660dc40c5828f0126080c14882550ffe05ec1b9876d0be6095c9fa832b0562270a195c7ff2a1e1e8c109898b139e2324c8183dd0682288a147c28f0407078414882550ffe08d4119837103e60dcc3f1876d0316095c0138019017227d499488c112ce080c3d14291846a08cc1b8817b031628242f9825704aa0784a13804d079e009c00c8ad9153e28342e58595052226cc05c85d501320a9c81a832920a50a46a13823504660dc40c58a0d04aa17cc56c85950b96282454f83730eda095c0f0828f07d6281412b825503c2509c1198291246a19c41588adc8523509c026825704aa07841e7823505220ac456e87fd0ce21e8c933832b12fd0fae11a823306e2062cc5081f306e61f8c26185d6851f095c0f085f50c0608ccb8298a484af09540f09427046a08cc1cc83a304ae0fac506425583c2509c11a823315ca09541bf8397159a0fac513425583c20134a138ae5046a08cc4fc8253159a17cc1b88a0903162ccc0bd8ab3144e172c1078255152e0ce414788c707b5095611a804d03c227e4129825506321c7c11a8319062e2b3429482e114122acca138ae5009a08a459d83410a6249448c591f125264a34122861f1dd927e6a138ae5046a08cc8f3921524360c8c5598a1128da2cec1a589f894534fdc1ed4a25953a2844564437d86fa28aa147c04d079e08d4119833924a247c490d8329051e07c24fac7ff323a360c4d149cd867e0d044fa41e1a84e08d451d8a590ffe27340f089fd041e360c46388c110b2259c5128a2d062e0c6408a86f3024e293c2f98a370eea05f4a3a879f0352163c2cb866d012655145214a25a84e28ec52c89cd03c227f46c188c112ce08d49ba8a250de6106c0938a33149e28ac2f98a3683c328a451b942714b2273451d823503c228b45128a2b083628ca515c33915e128a611a823307d5273651d8235046627341cd8371031627f2195c32b10c9289630382350bea0b84c1e4a21846a06bc3d281152b8d27364e68a3a9437085cc8b4a198b9a1cac4324a15902a5f92508c2350835282611a823306e60dc43f597e0940b479c8ac827723fd2806026823304a60e348f34181945a29540c08a3693ff094c52a49fb846a0ccc19887e507d307d41f449f7941602644d849f3913662924f8c9f113e628dc1ce8a0a93e70e141c389fc93e328b453e838b1405))) (q (ReplayFast.packedGroup 6 0x8d4119899f0676484c12989a694b71c9c3b34a478b6e60ca50bc561300906060e483b7075206024dfc811285d268610b94b302720c324b5c59514b51c9e393804d12630a343fcd3eb05691c9e39382e1063a203c9da81c90f7659043f582af105d1c9e17081c90c0e08d42fa82330e4e1ef42e0951b284a07cc4f245d590222b5c26f45cf8902137a196c9af09ee2a8a18ec5d5063a0cb43fc85ce910f08d486c883da20e0b9488c47f9942a1fe49f58ad28ff3009c0158021003213a49f589308b9f2c7456e84e9110d0c7618e82e10baa0cb4303802b0bea00642e78b1d13422bdc2748b0d297e16dcbf288230812654c4058727029214f22e7d511063a08cc11a83d905c207241e283bb328607cca8d431d8baa0cb40e48235046625ac18e8a93151213a45419541078a0eecaa381f332850c764b5828f12d601342ea80c90392009c00c831d12560ee405c85cf142e2b4c55f8a47041a0264129888129f2009c301823308fe2c0424590468b9f009c00c88090baa00ac01084e90ff220f42e797e51261173e2ea82150b9d20f640497e515791fe640497e51485173e0e4837b009a173c12987cd2a52222445895032b4a05f441e8a1c863b25ac2ea81c9063a0eb44df8b2115ca2b3452c84e9042a173c58987f9285d26fe02685d5137e2b4c55f8a4712b622fc45795a52eaa2c6a4dfc5d500560084013801909d22054a178931157a290c10a87ff0b9d0c762ea831d142e13a450a8a12863b175418e8b2109d22854589431d92d617540e4802b0042009c00c89bf09d2285449883c10be62c2418e8a42937f26fc2ea4a73841a165c5e249bf83920f042f98a47142e2c84569831d163525ae2ea832d12d60abc58e496b89d20abc443d557161917562ea832d055e271a2eac5d5065a54444e345d593661f0c4e589bf03920dec02689a30baa269c1e085f313ea271445f8595095229cca8545cf83920dec0268253110e0f82196c96b0b9e26fc4de832d29f2272a196c04d0d4e1ff4aab8235046652fcbf295ad13461f8c0f9832d06f226c22e7c04d0d4e02542778b0129f22c843fe85cf2aae2b4a2e7c1c906f6647445f94f91642173c4118b1e8b9f08d411997e52b5a1f943f181f303ea0cd41bc8aa72ff22afa196c17d009a03442e781c906f608d42ea89b307c2231c45f962510aa57dc0a582970e520cb419a89ae950328dc2f98a4e8e5f181c2fa86030bfa1cac3978a5714f32844519418194b206045194a77855e0f1253ac09b095129ce42a827d2a5129c60268233161a2b1c59c8677013a094c8274a6fa84a0ad2536c819285d29ae02e974c94d31654c844a6594120742531ca4503a1298690a917704ee499a52fc0db005d29761a09872943716bc0c68a1a94b705fca1c89212f9d1ce62a995730e720b6a470c085008e12d405e86230cba2662327c5a30bae07d4ac3464d91c2278a2edc64f0bb61932528c637323d19ee9d7948c8037006c33d497b803625ea0cac01b03291f7600d87dc89ff006c27f419180360642162c01b0589293600d993c948b006ca9c4a41803664e251cc01b29d528c600d94d68313006c0c44a2b8036570a514c01b2e8104d600d8134825b006c0964a218036511a504c01b1b55281600d940e9403006ca374995803626524ffc01b271d055600d815482c3006c0b0402f803600ba304c01b0c1127eea8387a493f312dcb344389846a0e2454f49f3876a29624f8c44d08c1275e11a946c939f09dc14190309387072454e8aad0756270a4e6d01904fa454a4e1c671156526ee8f482752075269611998da93171cd4b204989842a0f8a4adc7ff1311049e1cd8126909b184cb45482faebe0722411c8112fc90d9608683648e07187c38146758c265c920eec08503b90b360ad82cc83cb12cc0f245fb89865e322e4c7312e75169e041836a81b3006c146804d01b115e6b36853c87d71654c04438f87b22f3a0d8c21303610b061a1988884af013453e8253145904f60c2813c83b7085441c869d10aa23144be87cf07c507260ed85c10391080ec4d89cd155d076e160823504660724a2f81db141601344fe825304050786015801916ca05220edc257046a08cc0e4945f009a0a34013801903c20e3c4d389d7136202e4c528253056a410434781da871f078411a82330392517c1c78a3b1376083c11a82330392517c51b817d29ea290c2fa860305621a5c52985c9100a529452788c70ef6164c45e8579091a4fd21c7c1c929ea62840f082350466517c2fa8603071e2adc4dd899931490e3e1199329009a17d430182530716266491a41e187b20ab412b823504660724a2f804d004e00644d389b10172078212bd427071e038411a82330392517c013801904ae169c05c83eb146e62943478abd0b7241fa1f5c5a707d60e3c417817f0b96013410680c9046a08cc0e4945f079e17ec41581f10cea22fc44688b7146664741ed894b0f9e0c8c4be45fb846a208c51993ed1496053c2fd4823829a17ee5b289d28b4f0fac1c780e10392202c0138019104602e42fd884d131628cc527814d0b4e256a2fdc1c9046a08cca2f8a9d0bf628da4c5c3eb105e05f44118257009a0e3c10680c901c207241e78235004e006405c8a33149e17243478a430136414c81a8ea1064628a2417c0e1004e006405c884c90470fac1c7820d01c2) (q (ReplayFast.packedGroup 6 0x13406481c906f60f3c2e587730dee294c4fe8a370d4e08340bf86fd12960cb442a882b13d625f2196c1c906f608d4429832c8dfb07241bd8235116e22bc42c832d92fe06aca20811506591bde02686f714d205fc3389945158e5ff442946f783920dec0268a1f027a282a349c1c906f601345978ac5149e1a9c33881ec8d031e440e48a93145a0f0c50187fd0ce217cc5348a8e87f3163ca12402b80560a3a1f5c4df03fa07dc4e8432d8de60c6a015c6bd03c2121418e84d103920decaa08d69065a28ec4fe8a4f042a1ffc1f084a90b2a1dcc46388c12a1e22f44b394c3183200aa196c8151ad25504357832d141a2b640bf8595328a214c48f94c308ae267426f432d83921e441e0881506f608d411982150ffe0f844608967065a287415c8183071205ec3b68378871309143d142b9902a0ae2196c21503920dec40a82452a160ae62c785d0848b19b49da41e18f220c7412281e1051e097644d996283c30abc3c884f503c109163c8802103920dec0268a831486091415783a70766078455e8a130eea05f4aae42458f22013414682b51136658c18e41e180422a4c2fa86030d26013414681c914a6653415a83a714e100861708021048a078212cc5c10779091640b824483c3008418e93b503c217044518020848b1f8c404882e83c30b840e48021055e0f141dd88090c06009c18e85f3046608d4ca181fd276a1abc34785ce80573a649ca941a804300840158727039208d414783e703c209741db824524c246741fc82f1065a221a122c02b046a091419689ad05ea0c248ba42458bea180c34a872700562114010804d046a08a41c48a33146e266c52c82b904b21bdc37f917520a247ac92f82452b925aaa0f0c1c9004200ac3938027003202e41f583ab07f2078451b89f7150e407a1fcc235046649841df8a33057228da1f5c027003202e4393802b108a0b840e485f50c061a541e1835307d6467496e90731d3a5014b5543eb85c207241e183530bea180c34a8027003202e4010802b07120fac5194389950e26920f0c84505c20724026823506a6094c1e18a3305720784930917503030c248794021864200ac0108727009a181c11a85f50c0617f41198a1114ae2114199833104a61fac0fd8379144900ae01087b7063a07241bd804d0c0e08d42fa80270c0617f4119801900560c8420d833306622cdc3f581fb06f2289452b813d07122cc4ca694fd017100ae01081c90bea009c301801900560cec1a28a9f14660fe451283a9075602e434a818087f300ac19d8a33155a059c39382e10392013411a823304a60e2411e80ab05d20c04873402b80421c9c0158a5b009a181c11a85f50c0617f41198aaf14ae0ae4129823d05fe45821c4c7b70e4e07241bd804d04a60604a11823d0cda222417f9398805700ac1c483eb804201343db80c90e4e07241e7828d056a29545298a3715020f9c35383a90756172c4fe8a59041a05fc3fe87732ad264c452543898f6e013414681c9056a0f9c1c4825d158e277c03884f715750e26026828d056a00840e485f5004e180c00c80b903021a5c34a83ab15920fe44ef4181846a08cc0c082ff05d240748b0827d230d0606393823d030209d413e91e083031c9c11a83eb20bd00ae01087b70e4e013414681c90bea009c3018019144a0e2415a818113860ea41d5802b01721a5486043898f6e08d417f82e906024314196901d146600ae026828d0392026415a83a9140d00863db81c9009a08d41198021068e0cf41a4838907ce060401586fb05fe0ba41809161218a094c19686811512407404c8a068057008419e834903021c9c026823d04a61a04556833d0692276c01580710c862a8a340c23504660ccca3683310fd660c44ef43eb8e4e0b9c17290d9065a40ba11ec235046648641729172830308d4519946d13a500ae11a928905ca477a010ca8b0e4e08d42fa8603108a00ac37d86fd051e008418489ad065a08f40c0432d8392009c00c8aa0804300ac0e48235004e00648ba82f5135a0084550901e804300ac14786fd0df62a2c2fa86030042466c11ed5570d2d008611a917505ea26b48ab8727108a008400c823d128e253c9d4939111aa3a7448582b9231a278c8c7845300e622ec1968aac847b195411e8681232e12ac296918c83030bcc92f9051094a1c24b55402b8e4e2a2c3db804d051a08d4930919d05e2446415a82e1046a00ac00c8181029251b40e4837b14a628cc4fe88010572083451b8a8107d60eac52c41818e8a072411a83b7030229649f6946d0662274c525872f0ff6052c10885610eb92a2e39381c9046a009c1198019151649848ce83bf05e202e40e391189517013439381c9051a0ad4422825307ce17d4013860300321bec5438a890172407c4d289f707561a52544c1c904ba0edc5664a878e4e21140e48235004e006413a82f30612414455089ac908b08d411992132b1e458a3dbc1c906f601341e782350466271c3538a5b1392200442289c50b961edc4d7833306621ca43f581fb06f226c43bd8185134e572ca8147b7908a27144e38a5b1392200402686a70e4e07241bd828d004e08cc00c833d0e5a55dc4d882b5134e0ea41d580b90f6e272a422ca5b139217cc4d88727046a21144cf8a87069226bc9f689c10ac2649a422c727046a51b44d7833d05722112543c2b9009a) (ReplayFast.packedGroup 6 0xd7475e48498502211613f90b4907f40948df827d22d120ee0c9818f005d15469cf85da826b15446c740bb808a05d40bb9861026a02ec0d993f0905f174c2e881f52bcd209e19f834b1b99205e095813b01b103fe16583a701fd04d600c9861008a04d405d47b7844605640bc475d81b20a7a359c1fd27ba4e0435984e08e73183c41f472f81e6081a393c61b290d1c760d982068e33123c507470f80825e2a384c78307561f1237fc8192945086e10783452f91073e10d818b0752073a37ec6fd1a1e341c3378d128dfb5eac71186771c8111fe23f847d0cca162237bc7350ed11a763f88639285210da349ca410ec91a068c0832322b5181e53584368be7183c9d087048bbf00d401990c68bab03f4a5545cd8bca178c2318009083d16ce30884048b631b9474f454b87fa1152285c8312dc90fe60e6976a87d700d441843e9897e4e321dbc43d04e10ed614184ab2be50e26150826886eb004cab5435f808201c4b7b435ba75a23fc285432d806a08fa195c16d00765b4c465432982da519a192c541051e592cb0742578c3e0bf412b431d8082052212dc1a304b50afeb6a8482852f1844b80428f8a82209212ec61d05e6630a11dc305050208ec436886b12a6501c38385e5282d095ebee94f11ff50916012851c846321244a842299ff6187ca7897dc83e324442a541ed9252380c61183491add07861588b6c83870abc65141b18bfe17c434b418380265b02036c06d0d9d03fe1ba97d3066a1f8c1f440db8d9a241a067c6870d1a1822066c6890d222902061c7ff0b2e026c0d8409f8e3a1c3c304407983861a0a015c0d701b604b2010c73902ba155200cc02103920dec026802b00f2272c4d583b512560ee44d989b11346269c107817d003222dc46394972a05006602680c3019a033c03c80211356072401589cb0772268c49589b102fa269c12983b51366083c01380190172265c1bd8235045208cc42c89110306078404f82bf01fe26bc9f689d7142227044cf95cd1391078603c802b1396072401089ab134e0ee44d180a1137a0ed4026892b1362094c14682350466458415a82830d1e485a04fc22900f200ac4e581c9004226ac4d383b9134608cc11a837b132e009c00c80b9076a26cc107804d125626c4129817d0186033c0668183013e209c44b88791036219c05089bd03c207c411f85df058e07b4c6c832323d107b601080791356072401589cb076a013414681ec83e3008403c89ab039200ac4e583b5134e013449589b104a60a34119917103db1a3c15a41e1846619b41419153134a0c8c4c7824e8307406c81e81a9022a00e407c98fb1036413c43398b8818701e401089ab039200ac4e583b9134624ac4d8817d076a269c196804d04a626cc10783cf046a08cc06189af0306478c79b81ec830701341e7823303060d6c0f8418384663c6c1918f3a818701e401089ab039200ac4e583b9134624ac4d8817d076a269c19689b3041e01341e7823527da0cc44e0814b0b9a07c203cc02b00420c7402683cf039208d401382330032032403c8a2d152e030c53f83ab076e095c53e8a03017205f41068099065a40f474b81f1207e052c192833114f5030e0e480270c060f64061880510062a4c4c086af0b8227641dd85d50be61202061c3d9145a07241bd82350466170450183bb328605ec0f981830b1e08c203cc02100560134064831d03920dec013801901860ed449583b90172078403c825d13fa282c129828f323a22fc42a88af28460a54ad28a1f0faa2874404950302f616c4509809d048a2202147c1c90772200c51187190ecd0976010802b0392030c1da892b0772009c00c80b900f2078402680c906f6181c2fa86030bfa097451b817d051e223445b88c7323a0f6c3e687cf10060d7c14b8a57064629e2147c1c9076a0ee40f0828f013653e4521428f9082013406480e484bb008401581c901860ed449583b9004e006405c807903c20a3c194825d118d0ca60e4837b323a0f6c4018ac9144a640c19f89de84bb0134064825c851f0134064817d065a0976420898280f3078402680c9079e08d411980790656283455b809904a60cb474b903d206207c4194814b06622a7a0f0c215041a2832061c02b0392030c10a820d15ca0ecc51340c3805607240f08acd0be60eb41d38a2714b2013406489831666289c0bf8a5901322b940e4837b10761a7406188c5035a64742c988031626208c59d41e18056296402680c9063a0724129825d02fa06145138b3307662b9414781e110721a7442a88c5052a1f3cc9d41e1809a032435780e501260274589846903c10976026825301920cb404a804d079e08d40f8814b04ba0cc4559425d846609741adc32506524792196c04d04a607241bd888d116e0a543ea950284bb07241bd804d079e08d4119835b23c622dc0f6c1f1064e484a03cc1c9145a27cc51d402b805601e4026828d056a01e44e389a70ce21ff402686a7004226ac0e4837b074e26c41fc81ec80f31e4418e807904b907862d983ea80f30abc4d987ff063a07241bd95411ad220544d189f5138a23043b9859512ce0e22015c1e100420c740e4837b009a00ac157807907660ea45498a2d14fa04f46b48a8e80f30abc0f08021063a072402683f90d020e9c19687fd14a6287c563820d0132545caaf8078865b0cb46b48692865b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb441b84479841e1ffc23c4b35aa7606ba58cc1610aad2a3658c8bfd15192ccec008bf13086340a52bca570fed2cb66728b2d19b90e561ca981f1a092cc652086930f521fda241c36705b111f6046847c8167120c30440ad815a02cc0174b2b96562f8a597cc75073634c21c0c38119f12cb61cd8c608f8f1fb43e34b2b97e60e6c5e54b299a260e6c6344395872a0e4c63b43dd90060f7209dc13b025600ba4f2c9e507892c9e83584a5259d142e01a850a95b7291456d4b258d561ab4591c09f2fdd217622580048e2b3d6438a885c9643344c67d8c690952343258fc4b31dfd2c765f38cfd1a2e347458dc21302e528b636786ad14592c665fe908e83ab07240ea81d70082291258ac1910b0d2c4e94a919504fe41aa588c1fb012227fa587caab19020e64647438b8716320244cc2cb11312c360028271132122067b38f3904e63bc21bfc37f072e31fa22ec68b0d0a1b3452086930f52036a1b6c377031e22041b94365b1a60d94825827320510d9613c827f22d90d562518489093642220b2c36502c906361b683c1031a50b2159c2b306aa117498e42b3889611141594ad98c222b62585c03b1ffd2c2622593e2960f0244522819307812c1690e906304ea4632581c6232c692c061e9820695c32b841408ae104ee48ca51dc1c714760f1257dc7e90fea1b3a566cacd22bd2b5656a82770502479a57cd21b231609dc94d49bb9376457a57ac45129b12bc63f28f5295df0f041e282cb06f12bae24590a695cf00f415e4ae584ee0a0c8264ae387325272570d90f22dd2b7e4e2818b15592b76188972e94770c3c51d4821b14a208413c827f22e12126814884920f92b6e41d83c095b352ec32244fdb176492a205c4d309fa102cb284ad38cae2b4a56ad15304f64562569c07d09a64e9cb794ad1a44e09cc94d4acda3d209cc8ff4acb82aa00bc9d88178956721f429684ca955f2abc5598c99071a32a2422d309108a4752564d8ef315d2b1e13f9070958b0a04141906095870a0c9554abb95765e02560c62508252afe14191d2957b40ac13e916e957712649704ab9a5364184255928c956f636455b827d31e92ade80f8277207d21fe967887f23292ace1bf8399193d2abe1cb83a30716376a556caad1bf20e346eb4aad87320dfc6f14aa9955230ec607834118412aae1c8839d073e32a216ac2d507792aa6b49833f06963712553cc3d18422f4c2548c36954b593c4138c111845209e413964c9547197426f4aa181165e5254fc4cf0b4a5b4254ec36305b217fcb9e4a9b804a09a254bc08b04dd1d7e400875e952b186c30f98b723c11e2e1bc87870f152a4e1a08d3a9523098c1e04a5985960f02335c0850cd524f649e8a58826704cc0174a8fa4a64ab4b7a8a0b9eba583a4b4ca0b12d12a3624390a49517196434a4a898f1a5ea2543c6210ad61a52541d9472b05180e30185f50d2928b63558a2c94770de41e043b987721a3c05f4833947620cc21b4a81a1661d4c85b4a7f8432074253ec73f0fed0bd68ce917505ea431a53dc819283929e60098a3a944b466c512911694e3463c269919094d74ec4504402183b2008252dc65b14b31e1c3044a57aa5a1cf43044a559b0a30f419d8dc694a74cdc95292712666090c90149d993b2386a527c6231dc51e2e3c586088b3b57042ce4a4ba12a1d4c8484a49a0d61d448374827904e0d0c6d941cd839a1a0a521c6772b6d28ee52884368e7f1cfc39d860886d30a3402683d704c20da40aa8206946f17fc16f4a33837e4fc2516c1952fdd199633287f6944f254cb1f4a2585e2497a511c65f0c11287e2048698943b40a40b68ffe94231efc1e24a0f8fee0de4a958742941b0da404596ec94170da41034a079b620cf46fb416582ca081a09ac3a3185d017602e813494074a34227929493d327a450193150eaa4c1a501c7530eae4c2a4e1c037138527de4fb92e708924b7a4fbc441089e4bca3bec69b0efa18224fad715127d27ce050809d16c127ae04c8ca093d34a7494c87512529090e3a9860f0485278632c87b30d35277e041889904d1276e04080b893b336f41a18c2e936726cc84049c593b2271465049d987320e5c65b41bb838a06ec10345cd91b24eb42e685ea93af0bf4b0a49d38c4229224e8c62f23f9272e94e83092211263601f8b8b2b1205544c649c98f5e651a4e3c047098202f24e2c3a31bf1270e308977293831844b1e8460937b0c048d549b38ea642124d8cd3f17ee0d2c6a449afb0c202f24d6d6410ece188452049aba0561d4c81749a7948a081a4d2c105005d03c607880e9040d156e0bf87730ab5268e02a97ec933f062c0e8499d8e3e5c624cdc15527f9265e5c68ba506822e424c7c2d504ce00ba4a7d79319b23374495c341130124a61e297bd0635247e45b886e922306442c4420384062b844f08343153d13fe27f8584920f0bf418091d6919703e443ac32310e922de0198847106a5dc20b2c10902c90ffe1ff962b13d1228e706833f1b9d141e30e968e801f15042b8800e8a0b15c428293f8801f4eb447f9959001e141a1acc0351fde0d6244dc1610aa90d6601a8358912f0a0c32987d0911b023404493d691130d2c61948879bde13bc6fa4483a58a120a440d52b05b521e61de89d1078120fe41f8879213a09d4920487984ee0a0c8224853a74652ac9f0435d8066) (ReplayFast.packedGroup 6 0x39041cd8cb29d33638c8cf4a5f90f6076429a447580a611d206bc0d714bd3a5e27080d711b90fee3f383fa9d2b1f9c31d4e939d02155a0e0d27d0926417a0dbc1c1036e081a748cd8116f613d46bd4e8f81220582745c1a121713a26381861d0c264cf2743cba709ea3902742c7e50fd61fc452b4e83a75e278a740c7eb0fe21fcc52b4cf19302300c1a58d7097bb2f7419d834919e139f617182f71ddd39e66f68e25068e35ea73bce2f06823702649cc93068232d2739c7550eae42fa383c6770e0d39c66df8ded068238926abca071aae2602736c0052d2e26426abcd57068235b2735cce11a3a0d1c67e4d5d816e02c40aa4bc3b0c2552228aca8901fa1452092c1251ab904d609a8bc317a104d61cb813499ef22741554b29a0e6127c95649f3955a33ec67b83831a2527164e28b28824b27cc092445d88ba1c5cb024765ac0e1d94610833b1b6114ee0ec853a85d73bc41758f5093d727ac5c84bf197960cfc63149d18c5a27425edcdf9187a0cfc6e34bc387322f6a2f3c6550bcd2da65b49867178626025eecbdf17e20cf45ee4401919a100233dc67b2db939a65d2834b1695324604c838f871e32445e88343194d2da6ac68df6951f2a3c951408981121202588c33306621cfc100865d162129361d1839713b11e0e5b48b7306962d020e8c1f7149a07421ddc7830775399e15280fc9ccb30bc1a48e1a9b6f145c9c54af9b16a4aaa563cac71b6e2be2390d18b2d2e4a32388c7110e4218222f3c6190bce0902235c46b09bd2cf659e98f32555398695295f3232921f62f6887c9cb34afc3a892c29caf239405f4e558ece1076295992286a30d4420e823e9ca73114727cb4d09de30fa726c80b29fd391ec55906e9c8b1f9ca0e4e29898602fa707c8152995382657894ce94cf14c45334e0785c20f126fdc30f2d8d37a651e992a84cb099414f47cb8d761f2c06e95a09bcf102468d4ddb8d8a176a6e8c73f066d10ce0b184332ea618e419b4dcfab260d926d6c6bb1b9d0176199805d066113f66d684fd050209dc9174dad9b5a47526e7c0dd053d37362e281450a79372e55984c89b8b1cfc1994db784f60a048b14da58c22185c96c4ad1988a19c46244ac795a2466a3ebc7d71b4a2b1c8cd4ac5987219c461e4a69af5a380216fcb3b05bd1f5e6d28ac50fad292633887fd14d104ce0a381329327292483940e981d2264a6d7c29b30bd36b68b6827b2345043608683769397272c8c54dab96760b726d2d06123160a0c94d4d999452136a2bdc5390af614f26cbd3ab3129363e13f90bc957f42cc55f936a9aef629c989444b88a2112c608d09123660a0c99d48918bfe3042424d8ed08964de223cc39b08f12116422889110912a7e54f84c88c9b15043264915a6121b14983462b8c56245499c84a5211d35ae309862f2e3d3596317824a88fb2e4c2778dfa8323064423e4d5f9bfa308c2b08e029aab19cc6794891850a224236ed1cb0dba46026a9c61d26e1208699488209a874024246911e9a7b392c7228561187d34ee87590df223a2b4c88f43a1874235bc642839b1b2134de36291b29a674dc414190be8c032cec4ca43a18c0238141d08ca28c030e4c3004d278b6e133a53ec7af0f5229f267ccecb270933ce050828880a31fec0284ced884a11ac3044a45846a2912674c3031bd1339e24295f299cb00bc59dc1091675323e2a78454991b033c356863a84734af411c8c8d091e419a5f5cc8f17d6349c5f84beb8aba158c5f54cdba22a4664178925c99b3188432c87a90d29335e309952726ed1986330847a960361c4372810d02122c0416c4cd5a74614ca669cc451c9e158472d46658b4a57fa330c6610cc91f7e29087de96ff334c27a84e716fd334e5c284e91b2d334630286131d8d332eb2c8f210d6e50a2664c34b3085331e1d183971af13316082988e99631ee45434c9f87aa1cdc32c4c8f9a162f942b08d10985330a407e4c8da57a418a60bc03d182d31fe403869296532ca467d4a7d87aa29f263ed2a90ea24ab2626d0b10342450a625d8150af12b662f18ad89853569c33f4a59863e296418d4b0b806e2c2a60bc0350072402a378c7f10fda1bc45144c1581fa13224d4c9a9099d2cc64038b30982317c434a4c0f8efe131a2bec5830afa131a5fec623096658d25f9c6210f5e196434b480d900620325d5c73f14712aae5a68bb10ac22eaa50bd879006640a24e0c44d1381263e119898e901b0d2c50b45bd83ee16f2164c20f05911d8e03f8bf2858b072416246edb09e5e421bfc37f307d0e56555839486ff0e441bf44838dda120a384c15b29a91b6e4068708819f2ff406744b989721d8a0aec15d0db52ff6158801897eb01a4031806f003200ba153c20d054d18ce106863287bf16541ef45cb841631322b2c61b0ac90b262e582c897e7007475f47d185061f425f6d81d15dd2f86952848725752f3e835848d25750d5e1ab92a8860b0c0c1829118978b2cbc6814b3d893a121c9604a8d978a2cf24d4c9a90991021e043808b27ad0d561aa8a8c978b126c25092aa85df0bbc8c64a39af8628e25e1c34518752eee7218c3d069637e2503ca07067261925dad1950c624a925d6c34b0682306a3b2d60706720d14607401b80361d9259ed2d5093a4a9a59dc10d040d2ce675e952f28352cde01281932e1504ae095817886e3)) (q (ReplayFast.packedGroup 6 0x2b5c637814f0542319c1098bf1021a15841528c7329da0302086cc7510220a8456b8c6f087e1d9c28194430e621ccc38f8c6318ce084c1eb89fd18c226740ca871718ee04340a8826318c904366308c631de204341b6837d18c92fc61508c6702ce0d2c5f8850318e92b5e56b8c73102a528c5ad8ef918d22b5c6398ef103de31b450a8ef695af3bc477c8c6903de31b477a84e718d507be21181ef15ae138277acef918d25f944a081ef1dea2d6a77ccef918e60ac450a8b5b09e631aa77cc4f709e22d6c4a08c6a9de33bc463687e72fca528c63584e916b53bde2748c6a9deb13bc6364ef18fce3bc4a518b5a9de31abc35d80e132ae3bba6e7c4231b9d3bbe9f58c669b9f1f9c3f897a6924719744914c8f991e14ca561cdcf10890fb68c68ac320c50dae1f6920482870dac0a14eedae4e23b4b8e4b0ba006405413b8ffe843f305c58540cd843e360a00dc807019a1a2400d4bdd85c22f726acc33f068a3562775c7ff0f451f1e3f387c68c9f168c287864f0bae1facbf34ee9806a4dda772cba5013232d2770ce23173613bc70e40df80aa037a428c2c110a25f7a76dc1f30b1533362af8ccc822707f40894ca9879a0f246d845918b2232a276cc42d0e7d32be296942494d329a433b8cae81d301ac07446678cce09b2626ced92b7e313276cd12320fa068c98243f387e6104a70dd9112dce296a653cb2f1c360e8c6534ed7895234a276accb51bee38ec2548e429c3337d46598e39095239020a9c1530a7132be3398e188bab17545444ad18da2397c3388e5a948701ac1588a4300d60ac45684387996a32bc2b08bd2870b6094680437f86fe0e141c3838a9a0b580468246e78c5e093a0a9c54d0c721b9c3a1412b82a604aa3e9c7d30eb53b4e8e986c523a93b4652884389d8b01eccac4eb59c8637e41a08dc6952b2a549f44a5b8392296a754d273267e4cec902824325551e2e81b824320a90dbe188878a8117022c1b78f6d1b5509161ca82449ba7374c634839319f5374e1c8839d19412cb619c83471ba524ae4958d5a848b09145964cf5860259d21c3ccf5070e319a74ac29f1b5a61a255dcabb2ef9336615180fc999f1fac3f18cd8870b0e141c5473dacb25dd439e943e965f2cbc1cc8397199d28de1b18a372ff51c0630787008f131e248ee861523bd1e26309860f0c1a47822c2d5dd289a09bc3c4858495cb0a148154abda49a2af4572924c9aa708fcc5c8d528e031d443804d159a0e346c2758d148227080408980d69c9b09dc9154cc7a29a12ac80949afa1c612ac8004513804a144c58c4021aae600820e2c0bf038a26ba587ce4d27d61a64a8083c4890318444824245998e2c3a0dac245090105260da81489d1363548cf4bd1ae8e2f42609cc13184936f67448aa48b5716acab6433b867636f273ec7572bbd37363f28e949b6f4a64946906123e218bc4e049bd842a527c0724087810e04b240bc1f70402205c0bc42fb9d6a26f417d82f723b5326664c85549b6b184cc3e864a914736d4451423b8f3208ea39fc73f30452c1eace830495ef3c6475442eb9cfa0baa2d7c5af1b6d198e40886f684cb1ffcc9f40d581aa099214ec6630539269611a89a4944708cc511424984920062507c01905622bda4edc01d160d1d663fd8758931b0f4c50746db80322632153c3cf054d156e2ca855a8477185411d43df841e0f7a1dcc2b107711a8635086a30bd5051e75c8409028d11c6a7d86db2dcd051e9f58ed106320c7c7478eb9020a14cc6e681472c761bbc23884c72d9e0ad406c89db03ea17443f287e3066e26524edd45d1786323c0a389db28563b12238c6ef056a03640318bf5011e11c414f93e10fda058c4ca4ed19d1e3a9c75c98332a020c72767d22b04ea41d2766c3052dee4dd2747c5b71d7135866b08304949b29341c74db5869636d264cc1fb04023a3a0d3cebd034e06948034385873a0dfc1c28c98913b227419b4ec7802a5bea0a1cdaf0fed04c60a18131005d043616d810d05b13b1625d972131213afe32f94709d7b442494b81a320c13aee32f983b29f533e667c8dac9d731f0c34c4d61af1e4dd21c5c37f1ac20e2c66e4eb781323382759c09d16b93a068318271203d0a7614e980a93971d7415a47398ea61ce24ded1a505fe4c42182c305060f3acc18389bd21910c1e17d82f921b10c164e58305233a0c1c863473f8fca3a0231dc33117f5109639f86091452109431d4eb5a5ae4a5a52dca5b06ed3ace17e82f705fe44aa2a1c3330a860cc2758c7f10eb9396672c92ba9d132d1404d838e9cdf27a44c04cc59aea0d2c603447d88fa3802654d7871945164666285911951393e2778e4a87ef0fdc7274e6389be137435b84389c2b28a426f4bbd96c232cc2778cac92d714044b54bb3976615845dccbb909ea13a47374bb9978e139c5dc4bb3976613d42748e6297672ef42738bb2998b164c2cb8e14994b029c28f882e814f029c2a945918b223292625ccc5189506fe0df81b527e12ede00b97d68e073a2438191b70c1e46ca272c4f109ca13cc5db4c01930236242b08c008a2f145c5fa4eaf81ae1382168c2d117e918de31b8f209d5b035c3ee84dc9d530064b5f87dc8a3b14cc28e8ea7b10614f2752c0050c622642751c5b70a793a860fb95ce9d3f157c7284bd78ac615745eb4e9d8ac615745a84e9b9bea) (q (ReplayFast.packedGroup 6 0xad24e0c06b003200fc6ae977a92ff062cad5897e933b01ac00c8a08853b136c14e84dc92ff2c041bc47f3af6613221fac7f307ea5a924aac1fb03fe25a20a4c103029122ae4558283050240d2455d1ff04fe40ea418c03504ea599a3d5d819166111c632e84708efb1b148cc474d806a0a0c41896aa846b08d4b2f808f19c91cbe01a8cd08e1f0c144c046b3ab821812349c3170a620c622fac83b28a10e3604a867110021a9c1c687750bea1d34455467f8156098416587f10fda60e22fac775100257dc4aa897f0d921d4c3cf45cf8c12288406a4341900a0f241a0872d2bea26d211ec8150562006411e85cf0d161ee434286928b9f08f440a93eb301e23942ec81f70ece5a14b3e82b11c5200644e9852b0efe327c23386972e6e04944e2899d0eca418211ec5f5102a17640fc82b1003208f434586850f561b2c52b423d85622054472823d024a4fac2d18ed5102a23942d193eb047a5a14b3e82b11c5217d42ec81f70412603c00c85cf0a421dfc05384672ee9173e33682b1024a271402885cf154d01466fc8df300a232822e7c34b132508f62fa867f0b465a1440a85d903ee603c11e86cb0b9d08f6b4288150bb207e40fb82b100321a6c11e865d08ce1a5c2098a7919491a5ebba82b28b9f0ac42f7862305665dd4bbc85ce8cff17d440a85d903f20ac400c868b0d0a1eac74280da8beb20542ec820911ca603c9f5858f056219b43e185a317d630242fa867f026a158c2af8b2f1c2119fe34b85630abe19fc72846978d2e1acca858c5518b91ace613855d18591a5e629855d18ad19fe2b1855f1cea3844ad88e7a8beb271476a8aa70ac2387c7198e372b6237c220fce972cd10ee67428552847b196c3be41dd83ee08040bc40df877228ea055c025002a09843ae401f806a0bfc5ad85e52971001e9448c652312007c01e803524ea417c00385f52515001e8c4801f006a417c01c9107007a49d40008031047a00648f792890c5e184c7b186c50c9224ec46c9391000e0a3405580bb24f65bcc20f927d09a2021425a81dd01be1acc0de8a6a8177016422980728157007c8c4803520be00e4883803d24ea08f47b180bb097e654a00fc23d23de4a2431791890c26007c82f867f25161b14324894510e202ac414467f803e417c01f9189251208f43098ec324fa17d493a8ab5090e5a5405545f5847a1186a5f9410803f462494491ef0c5e08f43098f6308c219244e0893b128a49d446c887100863b7441496ab04ea09fc945921924d2197c550947124c25c9488393d7003e149c039927f08a649ec147928288e3188c259869688c34a24930918923de184c238927508c21c3c4674471a5121b149459261231219fc17e910726ea0b8435e823d00323d8c31185f50e5e3b7413a92190cbe2a84a3896e71b8a4f5c63f8bfb054211c2397d1892512184c8f788690e1f4e7c11692828cff49848f792890c5e46243979648847b47bc944862f2312184c0708c6324f6014c223823d0e1e20a4433886f10d203bc46c88d5273e417c20f96f308c21924b5184d124fa49d4273928b096658c433f92188e1f1c3c8c4423da31208f4387c03501de417a11ec2e12512318c93d844723de014c03580e12312184c7b180eb01de03cc82f926126ea0bf412791072de6010438793b1029249f40e5928509465f3490c823d011e2992631cc6718c649d2633d189251247bc317844d0c2603bc82f8461119e4e7ca24872f24c1318e9448c6318cb11449414c6380d6318422982ad24c20c6c5b4841b0ec931862968da698bf1344b6d4a33851a03f2055c03f05c246247b1926126ea19d40dc910701565c6c03f93d6825301ac094972081d3071c07480aa905b1304b8345fb8bf6130c3df954e8e5f1d5c94145f58f7e12f434c453b897a2c0a00fd26105c2007c0098f6326ea462417e910706ea052451941c181d61cba083c2fd05ca0bdc17085f50be217bc29d8c5f18c64fb49ba8f63220e20b455094710082024c14191ef27ae4a24945862f0c46319493a843d020e00bc04781c125061d5c14b4107808200949d8810716320f9439a8c0c8a770b8413b8275105a31848a8912b202e188c07781630bf614ea416c2e126ea3d8c883905f01de02ac038882c98cb0b842f7962318c64fb493a9375220e2834a38804127ae01cc156844d0ec9318e2f88c6122560d8c0b182d898c304142f8816305b5317e90c90f102c65e3a5f9c4b5271920b601f81b92e3601fc9eb9778849f18bc47188d9105a21c449d824f047e0cf4302480990121b3a3fac21501c91f1e5c984f71c010fee3f887f507f62fcc3e34bf19a122dac5e5c4ef1a1d2d6e30e82ff1a7208fa398c1e701c606b21b2c3650e6106661d3819895af09d491242bb85761d5c3aa91de93fb28d4b764887848a27a2398c1d7189a04320f7cdcf03dd1ac6358982c8aeb221c5c8410d821a2f2c0358b5b0aea31cc27a856718d515d6086980f17950df6297942486db115ca69415184261584395834b1d8104360868ef918d104360378b5b021a317c56b8c6f029e3bc41088151102a34d499293eb0d9e1f0c2c785a303ee319c3368c7718e2542c3ff82452e6e31d42b0872b069626244618575121e31b42a4841527810546639815118ea2044bf284f518d505466398ad718de3bbc1a585610422053ca7698a8821b) (ReplayFast.packedGroup 6 0x10c05d421f87fa087a0c7c18f06e1217638e977a81ab1ad406a471d8562217205cc045017218060de80050e390f5e1eb860093b700544ed4a09807e3ab2503c005178504d609a8b2a93cb188453e49c99d065b724e0c4f509d238b24c8c773174125fe11185a30bad259609c899a91eb082c106820f169122065548b4509ee0ffa42ec94111f1069ec9b98e88343069c75e906d0342444a41ed62313921b9414d8eba8757509c156954b1a0e2e6c1bd83ab1bba0a841578d451c4604f4caa8e20905b20b4744844d04f120b641698d504e609fc226904c905b63ac2268ece8fdf23342404279a05645bc13c98ea8f6b10ccab9476595ae46620ccc3b3033115562ab85550c7210da10dc2130726639c10d46b78c462c7a2e6d11b098f113489344ab895620143ff8e5c895738043fe8e04892709dc914448f827655ea221c80b0f66175a1ead6350086159c03943d18d6e50a426f938503ee4c943fc42d78c421a520e2c03f01de3b0a083c107226a07141e882d6820f041c2e643d38d8a134c2458eab069a2522083c3d107aa4544581809307a644fc8a784ab020d0f561e9913f21b200d48a7861305063e6476e43d3a29e071423891510d8a129486c828307a6452c2588d1a87a7453c36290d90946184cb5587d110d217849cf84ab0c91093e02180bb0f6e59620e2c3d1056207141e9824f22690f4e35e84c721b2124c8a741c5838a0f5489a41c5890a07141e99016838b12141588183090a58d42f785ed16064544021914f21b2184c15886bd0b6a0714790913b0c5a12848a5851f2292450422485412d3224ec4a288d910e210840008442838b45442428ee7038a452c29b84950a1e4e7489f41c582b20ac40e243d5a29e436430983fd07aa44ec226848f090a436401e914f00b20ac435e8ee7007e2e2c24d914b088621a49cf86490c5210e40ac81c4888720a4bc6830487ab436489a914f0c261af422183d530f5123e24f9016869b23d427c42d7898e43648a782d7090a5d8c46b8837069a03840779017106243c42479151020e336489f448f8d8a0a0c687434d85ae131c1a6848f0fdd0d3616b84c7069a041c247913e869b0ff4261853c85af131c8a782d7069a388c36291510d3217040af8125202d0b5e26390d901de03cc80b849f05ae341c8a8827f0d3244ac3da87bf0bad131e226914e87eb184c36284a5276e1f421e9c4a5093e45445819134820f436480b8035090a0f448a7845721ca0fd488c83d322761d941279135098e2b9caf996970d7a09d418290f10f7e197cc888695020e10e23b2d11921b2453c1e880e100d60a8c1568ccb313a058c8788765146a53ea1e9c61307a50fd602c805f07ea44ea3f7d13f090a454432990e5229e1b1486c8ae70fa244d42e6d01701de093a247d0d9229e093c89a844d090a5a5caf9848f22a21b14249cae721c9123e86c84bb202e09d413f90f1225651341b1883c87eb43648a7824f226a11342429763119e4e7c466939111b257ccb51915107ea44fc25d901704ea43c407e828d31bd093e1e8914f21b2184c115848f090a124c89d83ef0c5a111c12790172c5e12d48a8913f0ca65a8c26985cd1275093e8a7913b088e010c86c80352e564544259913f09a6159c8a790d90c2601cc025911921ca093c49a4493891e010c05d8493202e654c24290d9229e12f42589151227e1b1444b4493a29e124c255c4512291124e8a783d12c5e4544362848f096a44fc872862f008602ec00c90d90c26192449f94071d5609dc878808313361a0a247c04307a2104c58185ed22a2123c89d805901761edc21c448fa1b2453c223972b2d46405c49d82eb11b244fc1fad6f321c90f4621e806f00320f4489a8453229244ec1fa893b11b24e44031807122321d9c87296f3104a0a3c4f1948d227e14fc8a0832106460a3400380fd02224f84b1c81d908121f74b2283ad074e36f480b43f5a29e0f4489a8453227618b486c843d2292184c325875722310f564a188d52b890f4621e90e507a2405c8a4914f0c5e436488c803d0eae625439795df060a0b9413a8493000e43c47b0913e87a3453c872862f00d2436403783d122a2446401e843d1d8644fc8a48757312a577c182848f0bf6452a1e9c053049e5bca1e8c43d21b2453c24e9763119e4e7c88c90e52c5a45221a6c485093e121c80b913f05d700fc46d42d789560d320ffc2e5000d06ee5c58f1d00aa015c0dd41c79af60d1461841958a5a34d20b5c0bf0306011409c807282bf170405f41379dca3b5202dcdad00b63a5208ec2712519037e2778b908017057c1984005ad620ac41e983d501262bec002810512ca20b416b400595f60ac400283f507a60f54005811d160e3caa005d629000a1fbc0ff83d101be0c62002c005087a0f5443d809300e2582400582e10a622c32005d62907a60f541e8897f17f63d447b38f3911020bac0b54005801614c4049885d032a0f5443d8531000a1214b1483d12c1203bca0980bf2ef204dc0e38d57110100160498991000a58a4af98e6d05c225fc1ea83d12c12281c440497fac5207fc1e881c713c9073e3a28604832b14c4752417980d60ac45628be482ab019c10b813902f2554c3b39443040225fc0e796410e6601ac00c815504ce06520e7c0670272085c0bc95530ece510c100897f138215cc0e7806b06d2)))) (q (q (ReplayFast.packedGroup 6 0x113c3854381955e0e02008c21300210e0608683811a09236e35a8b2291431fac49e489789ee32aa42ec20d041e308c0358b928f9b3564450473f83f2258c565464783f2085c4d345f584462812263c4f709d62ea21f9c81512fd0dbe260885c853b0dbc1e041bbab4e03f414e40818102449a0c3c4b511b5020686484292236020489483f3090a1b140c384b1097e447c44b9008830f10a488d818708120fca0c3c3f3090a020489490c90c3210a488d9125030e402425a911f0ca61b140dd81070f2e19e44a4939f129a254c3239122837710a488d83f3224a061c8048043219206ec0409129098e09dc875851faa021a0a263c4292236448c228852522420fcc0c39009096a447c04091290d8a1214864861903760f4ca0d911d128e02ec39e93ad18bd061e04091290d8a0fcc24290c90c3200d414193770fa221a42f0939f030e19221f9c08122521b14214911b008606ec8918451098e016422980bb07e6104c0b3853f0c4a041c3a885db11de15a2263c08122524474b51862d07de020489486c521921864214911b127624fca0384c721d6093cb2a84a1224a14ac28f98e1020d131e214911b008643240dd808122525cacbbd9008875712741d54429898e432486f80812252127489383ab8d8a2b9a127c2772d8506ee0378081225206ec0779009050643220ddc2b1010244a489386c51a1e061e2289122810306ec04084851606446c0c381c51541061e04084851606061c88d41bb810206ec1278a3b1a85093e040848500de073ea5f80be837710f404090c9223600f488489d3223602040c3c49f201102060fc91272192184c0409009006a073c21e818722360eac20195f32d2e44244668275060a0b949c890eb0c42333c87a96e70dca1ebc0dd8a22830f073c2048186839f061c040900903921c740e7862317fa447cc1484290d0e093c58b83d101761cfc790424fa24e1734127911c8b9b111c2698b9d1a1202646564429830e02040e7862330522ff488f871d20124324893842921d610ac88e829d088e134c5de8d0901322e72215c05907a910a613a88f5313a219c9d6965109da2f2a0e7c1cf0757446c8648081201200d489386bd0b9a0af486f41cfa21207e488d90c90102402401a91270c2607242e684032be65a5c4668275060e4e448758621199e197cb7385f50c121ebc0ddc62921be29444b0911d067a278a0c3d109030e449c86491090102402401a843d21be18bc0dd827521d6073c88d969713860c1c35e86211dbd073e32f86230f861a6a0ddc43d19a21d5c8914187a24e43240409009006a184c581911b0b9a100cb4b83ab119e0b8473c939f039e437a040c1f92192449c01f81c501de447c04084c32826217403a90eb0cae44240c3962f0376446c2e687cd09a207aa0c3c43d1a76114c88d9123007a39f431790de8103071488f91272192184c04084c12236173401e8403119a4e449d68187085243acb2884d109a6447402c84370c52442473e9122885303bc89399370106565c75f90df051a1b6c025974a830f020426085cd224e4324309911b007a100c467939f11ae21c446693ad2722071401f91091f9e0b8418382e50c4243d437281872b2e288c86f828d0c525b343024187a23e07248758f1f2ca215bc0c384d327464f8488e842b085220ec52d408181de071401f90c9224e504c42e80bf0102074c10b9779087a437c69d91090c5e02ec88d9123007a39f24e9c485224e126c2439125223e19744e98ef3020e44843a986d7060e4ee216bc9e505ad2a86243911e94fb0d1467d4a79824a01ac5e98c3101422f92535d00920420bf48304a659ba6337c6b683971905012602496f6850b299414291ab05064c5a142c27f050a4782532d02f21820a0484242e385ee0b8c17c90c48b53302c1cd8bcc8aef066c1a2811b166a16a21aec5950ee605fc10788c71182216445e89670eee06b4a6085771dd6512c07d867106b91e7e6218c4517aa2d345248c48808b012402284ce8e031c043cf4a5786925e92521d2e526120ed48d1459f8576167c8ca49ef8ea6041a48ec91d13dd228e4518c1318a128ee3e186b691eb184c13a8ee88fd323d45af8bd083f31fa40fc85d893e30184033802e92c31844a684955ac5a113cb78493397f601ac5bb490b8c2227c2484c2830c3e00f49bb886f11aa242a429c29f1b5a5d3a40dd763080618448cc427b84f662f208fd76f023d100640d84008fa71264a0d41a58fa606940d190808fa73a2c98647cd80d6603c77044a78c22129a13dc27b0502393213dd16704f6467a380c7cd0fa5191e3a887010bc6191a3b1c62d0892192a383c4bf2f191856252902b094242e438384a121721d8c4849013074a19b424286150ade3b2c55e885312652426250852d2171214e30c895521651d8e29590be8e0f147c85543a589160e92010c02110a50e961d284a126b61c1c296913c8e0f1d8c9ab80ef1475185618486150dae4f2c48488ff10e2258438389329477122c8e383a5008e122c250935b090a28ec13b82812f1a5dec9164a3b8072122c1d284a126b614ac9af83090c2a09044aa851f26a12556436895310de00e418486d72a7e5bf241ec485148601ac15895b88ec7129457545f58f7620f22e7c1c90be9009e01385ce8ccf07f44aa4513802e144a002c0050ec50dc633394e08177) (q (ReplayFast.packedGroup 6 0x37641658a88820355641ab40ff85620abc5c940c180da03041a793c08183082c20a817280db0404651816f00da200c07f80c11976084c1f181c39186213ca63410181fe01b40608cbb14f62f542b0810d055e32fcacd8cc30d3219c496740ff80da0aa46518209192a070c65f810117aa0d2464282a101fe31ec64e810d071a566c661410185520402104c2a9194601b41a182088387070c154c06d069605be5ea807119560b7cc078cbe818303040b18c94820329ec65140c1820203040b78bd4818332ac0368343055232fc2b1872d0c861d7c4bc88c90182328c0b882ad16c50aa6036814d079a0ac45b182c10422214442582b710aa17243e788030ff6328c66182a918f60434064829505de0944129817b328632722e4c06d05622d8c2b1976d0385082653d8bd482031f0c66185e9021901b6660810105622d8c0368cab041213b465c42099022284c99281f708ce4ed432e89ac82bb18bc426406d942634d403685c90d0a1a2c3658a410f6501b6086806d198504066608cbf32062f549f58ca310221bdc2818cbb192a0cfc06088c3114a55bc15b80a319861a64b9b8c8502020574512406d8bd232ec15893251a6a20545b18209044e163c2d18ca3197a0f243ff839913ba1dcca8588bf118219b44b385090de601b47ac869f143233022f4c6ff197e0ac4c0797f5264a34d440a8b630fd2328c0fa858f0b4627741e487ff073232f446388bf11821dcc45e89670f421bcc2f48cc12896321438081530d3e01b2380c5e91982163c394872d0aae325428098172fe6327237fc1ef19721bfc65180710e022f5237fc1ef19721bfc2778b628e0319c4109839909de2d8c6d3858f0b46542c65e446f8ffa11bc4b987010eb6261c3ed989888df1ff44ab898508dd0b7e03584f716c505bec078cbf00d62d8c0b781ef112d05be03582de82bb19c408641018ece14bc08094251945040608a8c8517aa0d1406088c3109e084c18e816f020205741558dc8861b07cc186407f808203a4077971b037201fc4f249479016514a3eccd750fb2301a49cc2212aa524de3a880390612141cb24886d0bc6254caf04911904656a2478ccdf1b0a19c46c048a994fa2f92289c6390862144c0174885910a5f0205cd779015255ec02a80b8914302ec7574885910a158c74f4885988e15746204865802a0074446807290c305dc39f455f9d3a2d5c2af8bbe8bcb21b42f293f28cc320542d185b70cc108c6158801911422632091c2310245217ebbc803f171606e443989c290af0bf44a3482b929a337a3f0d7af17151ef614d8aa7004a160c56247b18fae2b1c3acc0832b111a6e56a8acc8b971ef43d885d08b070a641344341851a0134510429b8536614a04ac095068115fe04a93d0854f025415344e1812a1d62257c0950b9511ee04a88a888ef0254afb4423812a54121abc09510bd0cd604a886085df0254415428b812a1f820dac095127106be04a893682a7025443240a980ae55ea04bd2d50d8a4b4a014c2b10d6e197422a805900521634b42801900d2025c23d843b191e02a42c1854d01b502a6a8f8910812f1adc32e84550b1a5a14b3e8423012e3a9c59d409788ee1472044ca4b04e226aa014c5bb055e1adc32e84550b1a1d9c014973f01b6399c1e083c506f22bbc18781528053163c15882eb0d6e197434d967d0b1a10f4365866d06f6115c3f587e30afe50b40548a3d1d9602241b384e1082a108c0da980f11ca4c949f583c503ea14e41708335022a06bc0738e8105162c745558765077e2c1404b875100510a2e74082ef06ae2ca401a82710ea262548f941af871e2a943748b1f035e215c44288f1051609c42574b3b97ea3c822c6c6210b192cc61588019135a1a1caeb80be8dc31b8406d49998cba3b0c25d8998965f0a04674464f8c421ebc3448a510c11143e32787e50a1d15b62b685528a1f1f8c287491f813a04323b5c27f06065b922d9c44f0b65180602b80550c01186e0d193d50612247a014c61b00521dac9dc4afb924e166a1b5cafb06d51bb63768ce31b1a19dc6d4425d8f2e0972595d01f094a466a40ed905103921363a9967110991c5689684492261191e035801900ce018432345c98b921c52591cbd7070d0eee1dd87c8963f1ba46488b4484fb2c2c13e828321852c5e4148d528f83453486a828320250bd68a39011050643420c0c2f50302041c178800683030bcc0c043bb87761f02586cccd17b12c1e1e88f21162d2bee24f849d20752bae86a803b23650b7e5b18cb909de32fa0fcc1f905bd26760fc899c8f5707e43d5444383f2110a446c1f9111906fe0fc81be81d307e4074496383f2258a0e0c1f903810ee60fc83b8828707e40a14ad783f23b42045c1f90115021e0fc8086836f07e40db4acb83f236aa562c1f916752a2e0fc8a8a956b07e4667466183f219824b4c1f912d105960fc8164955f07e45654a8383f22a0a419c1f9106527860fc89e081e307e4078460783f2181a528c1f914a1036e0fc80da8cb307e432c47b383f21eca553c1f92e911bae0fc86ea954307e4ca34a0583f2559a4f2c1f927ad274e0fc959e821707e408549c383f24fc24d3c1f927611fde0fc87f6840f07e4103450fab0e143cc72498fa1d20bc4909497f85ca0bf4881494d9a220d245f2494785fe041a49ec98f2a4105560aa83bc91df) (ReplayFast.packedGroup 6 0x1154c07821d03ee07cc36588151a6a00a4060967d2d0a38a435e80190c421dfc4f08ee314b6119c2328381087636dc0b185e88183051c992822700de01a429c980f1a6a08747148029087a1d9c2c182e101820e044ba83530b3e09c42eb827f01123a022ebc7670dd231f45da4353994e2f12060c06f0032051c992822706a6018c014980f063e04cc17087670a7234d410e8e2903ee07cc35e89e91b6e0304a0194fb12ea17a2060c101087a02444fc84d101823a641388ecf23f64b9c39790748183030462345838ece09147668e6e8a73051c9928227043a34d4014852b0a5a1f0c3b38523860a0c7c443898086a70a940a3c06f0052509c0348071056a0e44747806f00321744a4287e71016051c1e982318d3264444488c0e805301bc00c93eb0b061efc2eb86992d0a4c940f9821d142200a43108f35053900a62c187bf27d6175c34c9325043a0f0450881f30d962054b4287670052188c229852d149e329452c823080531d9c2c187bf00de4fac2eb8699264a08741e0835314220b8401481f708ce603cb4285fb003210f422a8deb00b214fcbf985230a7204cc18789db1dc6177c2f4caa50bc32d1427488a28bbf1c0c0738e81151e00dc13882bb12b9148e291854d06360d9c06d45d78b6e160e03793eb003234d415a8063161e17442e994850fce202c0fb83c1053e3bb40558133125115de40587b90ba1144e53c8b2089f3061c5d98cd31a7a13bc55541879ca60fdc62784e916a9011e023818687a75c84341875c823f20d442381a3095a047a1d5ca0b11d507460fe81d08727203c51640f1939e26ea052c0a501e10e463e18a1e81e315dc80384f92216445c1c884a1222614ac08380f122210e4688a91170c1a1b142bb900709f2442c1d58625020e0e4425a84bf221e444c32987970cf225249cf9115222e1834362839321b90e4686391170aee401c1c882771ee243a21c8d11509f2442c1d586250aee401c08391170d8a0e4468d9113103a5e7a1d5c577200e13e488583ab07a50e4e1c9871a875713e48858577200e12fc25a910f222a543486391170c1a1b1402380ef003243741c9871b127624fc46c940707565bcc12784d1221a43a4b2c97750106144a1e9c3d3271915de86380a5222e129488a860d0d8a5aac3e888690bc20e4cb3244f9a22a029488b90c7073a43721d5c8f709f10e4e1c99114873b11341d540a5a1ba431c052910b0aee160cbb188cf273e234c49695f32d2e00f488a82bd0c0a1af41ce4583889a4452052d115014a0e4e2289110814b431c3118043014a160c229910d0812175c803836f11c243a4887827322120e4c56990dc8baf09d487485c98f863b8a2c1c0a5218e4454311962f17fa401c887827504fe43a4884871d141a10ac88681bb0f4e1732052c5831606121486391150c26160cb1790071dd221bc41a886711b22ff4887807b0bbe188c05280e121ba5bcc215910c8b07431c88a861300de160c7748461200d160e229910d218e4454309886710d223649cf96990d7a11c488796f321b90e76888874505c21d440838cb12e462a1c88991090f220e742d04577890e127c88781c5200d0f4e88b843d222a010c229806f221a431c1e99007094a0a0c2bb43d3aef60bac874910f04ee0f4a2bbd111222a445c3628d1b15e2590468e8751020e0f8e2958d3487b70d8c0c043cd9cbe207472d43918de644443b387511a3a03c607886f3060a0c7c1c840f189161d84887401786c65cf40418a9d0bfe160c16e97a31596005c0ad80f100f10e4e244848d222617ec80343918de644543b3960a82ab05541e24357878a04944e280bf20fa42041529061206a40843ab86050c262514438972501020e4c1e683570ffe35141c88b9a879b361472183391532371a1c9d07d210241843ab8df71ada2a643b382e510f6414a1abc7ff06ae2d8463c8391819253221abc597166a360a133c1a100d907e62ff81fb040205840fc826706ed0d3e6918be9069633fa1a1c21504222f8a16fc63906650b061a48e0c85730ac400c87130e4a2802154c33917bd086e38b8de883ab172ca3440ad843254d40e480ad03a905be35e8be70ce201b46118d831182220c1d1816f169a02642778289187e0ad4104c2511b5905be5f3867100da217461183a3122e543ca858c430ffe360c46089672be2307c3b687910d7a1a642d18225261e52ac2eb82a301fa20445f68aa525a904062d18d348183392c0f780c11ca103feada83ad1131030615c816f01fe03040a782b100da0abc10488fb054a500c08082a919fa086c67042a9855e053c15880991726086c5be4101856201b416082a902022e4a160c16719fa33841c9857682030a94036820b029e0aa46a08d6f079e03241ce810102fe648c2d18dfe855301b4105816705620e5c1ed8577118e21640d6951902fe358c6c587c3078a5912104c1671762260468e8e03072202642bb416f81fe0304036820b05620abcb9b8bb11a3a380c1cb83db118e21644208731130503fe060806d055e059c07f81ed15321f3207fc2a501fe5cdc41340ff8416053c1588a991c062ec46a683c90192347404c8397020205ec0be8de52fc6397c3ff94c88183205403680c1069603fc0a782af0e8a059c67e81ed104e082c9da82a5280635041e780c902de05ce1778839130505be0bf817d1bfe))) (q (ReplayFast.packedGroup 6 0x7e60e48e130aaa154c1dc81f50fd654cc2b581f9062d02be2b980af32c64fac22995a707950e2e229840900de15cc02193072612468c9778039315a142c764401fa60a4c2483e91a3261627a40118797095a007a076c2fd2ffd02be0e4858309ba03b4057840f01de17ca057c04317e60fa451489a3015e14dc28c851101ae398a057cbf313464e343f880430a4e1bc405781050c6e2822076c58332da137402181c9071658d42f784db00b20fd401781610be6034ca1480ed140a4e722f9c16b0911136e0e484db081a3abc9ce8af714362eda1c5c043096a268ca14838a89bb160c02181c90a62149431295eb17e6268c26e83d11e4202bc3f8869d0717137c1c58072815f50fc58c80af0fc117360fb99508b07160c31285cd0a5a12222e6c0430392654c2e88da7176e1f9c45045838b06172602185670825160e02184130b9212c46d381c90086104c2e484b1176e02ec2c18eae86b301841ac45c98086104c2b98dcb099614ac24443d592820f522b9c573005214ec2c1c7e70ba115ce0148573160614ec31180432aae1f0cca989412dce2edc4e545738052285458145519772396a28fc551129106f60e4945d010606cc0de89a5005e277c14c89a68a175dec27e44dd9b32137437186e50225122618f848889ab26046038d75101a367a244c9e90ece1c3a23dd30508924bc223ac099108a116e84090612042184c22d85310a4a0204535907b02da5cc222dd08120c21d5c842876708b65bba230c28d2919116e170908120424184b8990750de60c7c4d9845b206a18bc2f986d70a4e41ea22dc451210110ae04097bb05fa0b9c8bb440b9aee102c6c791dc88170a0457243eb839215cc01f899a871700ac0ee436f82da275a14ac33511160a521acc88d02590886110893903ba2c02175c09b123d097e01280ab05b9069e0368eb30219039e0118b0908a24aa205ec43d2eea325a03dc081014a0b8c1c54023a59a008c95284d5259a47d431780bd00464a9423d93e300f6039c8ca8e61007a5d8c573969712c2235c27782e10e8a21c412f906b16264f64b91922308b63b7cb7383630f7e069a12fc023254a11ec9f19763119a4eb4073803f13321d7c95d9651244502f635e8023254a11ec96693e30f3e4652011d1950046010c37b825f0dfe02f4ac489c72576160c967425f81664b34073906b04be4b3c17584532e564ac212fc0b301ce097c175ca152c69097e0598035259a184c0118453256218b41f7843d0d7a2fd4152864901ea564c8fa893b08ea488a011c0b30d7a1bdc966825f2ef202ec21e92b10c5a4654309864912762364175802323ea5bcc51d92ba85d746548fa86f704be02ec9589779087a02cc35e92cd0c261c6c49d894511b221c4b798ee920d61bfc95d402390fe020c011425fb01e02ce37b80b304be36b43fc425f81ce02cc12f86f7085606ea059c0e704be58d437b8019259a4fac1ea95010b6e007402a80592d9e17442e992b120d61f9c6e681f30b9a0ad495d829f0cd202ca12fc0430052097c37b887f0a3e008a12fd2cd00524b3c36282eb1bcd01ee37b92cd04be4a941f591950c2601ec23892bb08c241ac5e783590dee097c95283eb00f61184835919501ce09d49118edf29f25b9a03dc3eb232a097c95280430d7a01ec28592bb0b9258bc1b7843d08a6488c958827308164a5424485fb2595172603d83eb232a097c95280e720d609d491185c90b5b12f469a450b87d6097c380407b87d61b2c12f92a50dee01ec5fe86ff09661adc229906b16da107c25185ad259501ee1f586cd0d96465412f92a50dee006496692bb0eb6121426086870d1e41ac4d68b7500f62dcc28582e10df62a0c968475b87d6097c95280e7005258d21f5c3eb05d74b3c37b848509162c9c17592ba87d7097c95283eb0dfe4aec8ca92cf00861bdc3ad86832ef6020c2c1c4bf2596010c00c840912ca02e442f80a50b064a523add2cd259e097c95286c50dee008c5b68b71097e34d21f5d195259a4b3c362860d0dee41ac43f8b710fa20facbe6865100ea5114911425fa59a097c26ad2cf232a0e748fa425f88f6097c8ca447b87fa1bdc2428be1093e0bac835425f8dee4b34073875b20d600fc4cc92bb0ec2488c3d086bd0d8e24c49f1803d103623349d6965109aa4b3432b8f1f00fa233c9cf9391275225b412f82730ef647d4302862f2d2e11ec12547a1a7c64b343cfcae723e91d863ad906b0ebf1bdc01f851f8a3e5dea3add3e3007a206c46b8871106e4b3430883fd01ce024c41892230cbe47d45738ee92d2e1af458996e71dbe5c743df845b06c6069a37bc71d232a03bc835803501c24b34967860d0d8a2c9c43f8b3925760a8cbe686f68e53139c277989c8e0328ec95246ff81ce011c0378bf28def03f4911468b8a620292342c4f5168919e63cf8be68a1f168c287461b90061ffc73f45ff8f8e37b213ec27d1616435c13a90ee870f2c8c586838687d70facb5545e989e613c45e445e79db6544a2efc4590baf37bc2748b9088b3175c5ce8ba1174e2d84254845907361294aa145d789d232b47158a751c6116163fb8367154d160e01c828106063c8a232c08f0b0a3b2a1fad6350bda3c82133c2770bcd08e6141861a83ff5aaca9283f4828f08e413340c185fe07fa014c7c3028e34d42db8147264a089c03780630a72) (q (ReplayFast.packedGroup 6 0x231c45e84a90b2a542ca6180930cda115c24c816f1a3511762878d2885d714049e742e985d6026468d41a7834e117428641818302160c17f82e8883f1b4420f45558c5a184c2aa42a782fe0a9a1f8c11506f60fc2357c58f32a51a766c189212985086e2e1821a8d2f165cbe7839b2a790d4e4e281350ac60d4a33cc62f27562582334ca4320f91676ae0859d00450af6226849d0579199e68d8b6d09ee341a325d0950f164242127c619049d17f6399876889bb13cc4e042fb802a137210fc21f05f5035e2fe80d687eb114c1fa461b8b962b72300c1f30ccd022e0fe808a869b111c1a645fb85960cca247c019091d17ce21e86968bd3083439845dd85c235822e4c5e91d0d022e0f9808a810f08cc043459985960cc21edc3db06090d9e1e283c106ce0c6a174c2e9060243122c1c107000e0b9c0c0456d8d621d722afc6df0dc11556b2b86748aa71df48cd454195421dfa286ceb716f911760d382eb01422d9a20fcad11a390e5e1d394268573115c049816f8b6e132a065d4bf00da0ae43e180cb0d322d340b78c4518922f9c33c80bf0ce202641c5c5a321750ae6ade82b9188d05be3e18c49297e163ca1280cb02de311215cd4bf00da1f0c62493eb18460e6c6c180cb188a03846d3835d0b46310a14dc773051505760658c4509ee2d341568c2302ba0926a5f806c82bb032c62284f7169a56f462382250f8631246c1839b06ba143462140cb855e032c61f996300520ac45a680cb187e0a945fc80c932c6142c5f394031846057462388031862092414d818317150a6e416837b299109260658c3f32c6142c5f382a5280619b41588b4d184608540498099105a01b41bd92fb0b825d542c78c492a16310a065c2b1169a032c611815d188e200c5f3951100da02641cb94c882bb09244f38393054a0572124c9e700520e4a0aec2b1169a30c40ae84ed187e2cc45fc80c9055e500c5f380ad06f62f9c61182b1169a30c42768c3f0d5e279c22e866318925a1458387ff1e42107ca649755013201b20aec2b1169a30c42768c3f1662142c35e89e7089a111ca018be7071611743318b052cfa5a14583877f1e424c84381920102ba5d820f0c39701320a220cac2b1102a395cc07850b102a0abc15286bd049239540f0829b05722a9436799052a2206545188aef03e64c9215cc1e105360abc15286bd0492142c55b8195902a1b3ca8886ab14620f14bfd82b9032a0c6a0f0c2af0a821af472a8be71a3a078467e834306963a34461884f298e329468b429b902a0abc72a850b0fae20840f68aa50aa60a6c367455397820b2c29883168a830ac4c0780ba8a334acc3a892b68a231664472450b80522c0a284c06f1605137601280830eb9136e06487f4898f332462e8347181512b60528303253510a617e82f7085106ce18082ff21ad04a6058899b042e06cc094899c837b00fc3ac972d0c0206f2244c61112a911eebda8cc9180e0d1c62c4421843a16fca2743cd842a0844615433d879a36e46ba833d1c2d0f36596892a87730f84a52861a86ab18acb1b835481af17b42fb8dc4815305d4054408d81ae00bc04684de87170e1c169c7670a5e648a0b2c45b14b20c6c18f816505a60f021c3c475077200a410f82fb07721d9c1c58453087a1d1429283868773087c17d803107721d9a1c5c21f05f61d9c1c58031077318944118412871700e401a821f05f600043a2843d08a640343b390130c5a184c325893b11b210842a08525201d0e1e000838b07720f341c385410c1a1b1431685dd084111d6c3c8039142d0eee1dd83c488b709141e2801e879b40b401990d68773433c019902687174354019902a870f409401990cc85f7305c81180332195081eb8d80192b1200fc4cd885e811b023410342798e6e28e2139cee1098e39242768bae80270074009887301de06e44e141d1856a0a7c0fe81d1053907e6069976700ca058c51c846d1cc507860f08d1a834b200c4008d00825b1ffc481850881db1714b1a40af843a16fc0e940adb1d609e4139827f2099007e72a80ed0a5a34d42b980af01da14c429689e9003e1024056845300de149cca9856d09f102b698493052616245425087970799007e0d280af01da14c44f4852d0a4e15cc021812d2af602b4077801f08b607e42aa81fb03ea15b4303894110f907e61c38beb1282509405088850fad0696021857301da14c4293852d13d204b402b805500be07e405c81a483f305144c0937511ca08743f295af2dfd069605781c9008603b42938059003a226c02f85730a6214b44f4812d034a03b429889e90ae6211422d83871dca11d42af41a596e634442768d22825b1f240e48175027e04e40308359025a021c0028981162a208417d810d1a56165469840ed815e010c076845300b212241dc85250e7a01ca076c0ed0086069420986250911069604080af00de01c4244838b0a56329469a84f881db010c20480ed0772069403994bf2d9d069624486250b9103b6244862508120f2c2b984890a4a14ac0768061034903b604093092346008c9808c4d317e03b20d2d829008615cc05784890c4a1494295840903f202041c38ebd08f606920fcc1c9113600740fc447b8eae02040b6840908b660a4244852b095a01841c38c3b034611ea256c40909120fa631283cb80860f5420943b98912189402189410825) (ReplayFast.packedGroup 6 0x11c458742ed88560b8e17180a506060bb48ba4471890210742384481a6ea142c347954105c229da238c6cd0d960b8454182558d1e142a0f4d185097253e401481e90902180cc888255096611c48bc44b3a2ea001c3a984b90c4612f4259852709fe460c8be917f23021d9c2b884511c7511c60039175089a183c23885ad120909560f482548b5b233c9cf873922a909560039175218a0c6c3b38cf483d312e4238848122ea188412a901d098212ec26196e722f245f48c19161089a16b438c917f0a5243140f485de8b5b11349d687ee84ab16b4862852f0bfa16b4862809304aa12e22fec6210902197434a45ad8b5a45e4226803308e245d42efd1810eae105e0b684168b5b12e423884bd0966177c8c1917d06b614948bf44b989023ae2253c0ef039d11c624084a7203a127c246917908e245f2253c485094e01bc0af44a7890a58bc8bc8699093616e48c144818902460c2d6850b094e45e2240d18108a21af48ba87570bb6250c46a82b10bfa14ac8bc8611121640742408405090e07a425c917c8bfb001c2fe9179005214ea2fed18108a21af48ba87570bb6250c46a85ad0562242c393901d2d6e4312253c44d0d7a126c25345ad8b5a17f480e86cd0d9645d48bc861112161134467939f0d7a176c32487530c52001c55080ce8bfb13048bc8485089a1af4253c4a722a9177e26084bd203a068c8c143578ece5cdc051870d0bbe0ac440785fd019e4facc9185bb06ad177e9f595bd1046648c2dd87c304e6168c2ef43ab893a472424d977f23b212e486b41d78c3a075a14dc2b121520eac7118a2f1c3a1a946f6806b0196084ca5288c9100a0f243998e1f2b7a38946d395510f6a389c6df85a30e5a0a6c7104733a1520eac6f6806b01962034ade8e24875742a45178371844a0acc03595cf01ce0eacb2c426186e22a220a1c26102851cc612882888e3f0eb4a27470f863628d454d8a368e1738bc4448dee8a470f1429141a5900a06946814703856223e2078c9bb01e227320dec0ef03791366298876683775b4426c81ba8b9b172cb64446bb0263b64514846a8227044c70a44a38ba217342e944a18942129425192d4894341c4250906c8e030d1c62846ff8fae1d5c20542c1858233c237bc2b10dfa107c2b1806b107a032a378c9ed23351b8e17e82e522091b8618f831b074e58e22afc06b0032037439f8dac8a27265c04d8c931941021ea138139048a157c36f85290a5e14c4035817702ea281c020801902ce01840388359010e299c55d8b151042144c7358a032531157e36f95830abe2a1a36fc52f02ee5f52066c0cd18791a163428aa48daf17442e987e530fd132e265852b09911b468c582292519037e06f8df48d632ee40c384e709ea0d2c5ca4675806a4e5a1a0d7990681199634e988d0ae2542a0afc15f0d31033661080cd183917c6317896089bb137413945838c46522a249c05915ad0db6360879305150b0e24992dc8437024c1b6401b8e2e201c10d82c3003514366fb839b196912d65b780c288bb24a418f43ab82c62a921adc0fb0ae20d6c57d4385968a0ffc27788a2863b2114b9e84fc837f2edcabd81bf06390ba6228970e85bb0c8c1d54275a6e24dbc22891e108ba430401a838526e20ba496e859d24221cbcc4a828504ea0b8442b80c1249e04141b182dd289a17c4559445d870a117428682e901de48448f081d726e24dbc96e859d0ece08b4712893b097e12d446c93612de64d3cca980ba8a1b4dc4228936e88bb4dc417480ef242218bc8f0936f090a05ac083845100724dc496e859d2c8d0e168f082e9267e0e14077850d08ba12140b581070e164b72286d36f089e4dc222ed1e1267e00f454a936f0806233c9cf92dd26e208b49084385a6e223a49b7933f089e478401e8a950806233c9cf92112c5a4b72174d1e100e24dc4174933f007a4b74908848926dd0ba696e806f087a02ec9b7859d269e4dc40eb87631276251446c88710cea041c908828f113d075e30c98ca828f075c0a341279c7e0d2c6fa41158ece2602061c6b117de030c08a8d2d06960e1208ac0c30d622fbc9f58d01068a0cfc6718cef0e3e125a061c7c3024e066c08a850d16e20ba405f845d1a4a1ac45f780c31a5a158468d8d2f0b2e42c42d18d2909520e12286c0c300de34b43588bef08ba349468796530a19030e69787670e3e338cade81270d622fbc08d81151a362dc40618d01284a14bc0524385a7d63402093d4bf02190456a7c8d2f024e34b44df93eb324604341c28d010b4a04546944127824e555c6804127a9f234bc3fd845d1a4a1ac45f78561024e343c0a7815106961bcc48e81ab8812160a093c45d1a4a1ac45f781ab024e5fc46809653104634b20d5c6b117de117469289bf1a5a594c5368d00824f34bc3588bef08ba349408695571a020e14b298d2d022a34a46b486650da104563ff86b117de082c1f088c112ce231c45e885902fe1654093988d03561bcc280811512bd1b465b884ed1a411ac69f58d0116ca34bca5f810d00d62dc42b3995305d2168c76b445d88ba2fbc35886d10a4e14b4a1f87e528a51b4622e87b717dd1ac622e8bef00d62dc4a5f810d041a2d942878d2f1a5205fc2ca93eb1a020e143ff84a9025a18cc17486f30b070454751450d855a340222ed4bf021a082c3e18d2f27d634041c2845d1b06))))) (q (q (q (ReplayFast.packedGroup 6 0x371207fc23d009a033400a82a32ef1038ea8d83c0802b0b340ab94cf04461fc4071801512c61d72071c2cd13e1033611e8b69299e51b43f8873b04be17d2044c23d019a0222070c0b519f5022604482b101c25f0405a99630bad038605a80e11be230840a782b1172208445b48089047a0a94aa09905136232841e780c92f3a05ccaa08ca102f605fc0be8df31bae1694165837901fa179a070c163047903360448e08816b0f2411e825506ae02d41a58803187a03845a580ff183a0e0c3ba895b117e22bc09b8bf702c6038c61a82b70e5603344a5980308ee2f4c61b82510d3e53143f2889c826f215411e813718721a9c0a9872b02c630d209bc2e31866627cbce40ff86ae2da411e82cb01c70cc4102833281c30d2c61e8b69047a0ac411282a3187226c435380e1183a5fcc1658c352f3a05e4395839901c62ac40c5814501fd038e401834b07920f84c4988bf11821d4c0a989670f4a1dcc2c785d5186d03861a582b118720a8c4d899152f3902d61ab82551c8603845d282b1054638fc4d880b52f82139c71780e31bc2645468840e381a60ac471f866f16d208f41518c3b04265fcc165800b2f3a398c1cc80fd2b622a2471d40b596d208f415189b1056238fc3ff8c3b042602d42868cb507c2231c45f88bd01c63784165979d0ce2199471d85a50f1a55b413040e3915e545c68840b596d20a8c4d882b11c7e089405a85bf0e3e5e74c8a8de081c3095472180e107323442070c35718760c9cbe080e104aa390c3ff821316d208f41f088bf115e04dcad48d691c761dcc071942f28621f943f3982b1bc2536c0c282510846227406489b081c738ec72187ff04260f8445f83c9196a3b540bf859501c618cc0b482ee826f22bc42a80e11c8608f404482a5102a550417199050d9e26c465a979d1a9e5284a8b813704a237840cb8aef06ed0c9e27a84e9064e049a1abc06b06b60d5c5d2435b84aa159c40194bf00d60d6c5d38b6117360e6c6c1820f0b2e23044b3836705c62e8c33787a30f4a1f543a9989286cf52fc0358459173a139c1f98ba286b752fc1b386af06b50d9e03684f509d232cc1718cac86b752fc4e28215100652fc03583e1118e216442085e9024a1fd21abc3570ace38921abc4f509d238fc193ce2f05c70224cb1425584aa2d94aa88e6884ab09545b294f92f8213d4c35429d987213bc619425581c2022400c8a31101108f6554806b132e08f412a880b2ba639c427a84e91b8639dc04493b484ab2aa40358997047a3ad412a829d019252fc6498d83118e21041718e710a261fd2171c56715510a765498d4884ab08f41528dc3155201ac4cb84f50ace39c211ec23d1a7e095414e42d58b2e0e2a14ec2a51be908f6a5f823d16ca2aa211ecca1155201ac4cb81e504aa37d40448df71b621cb46548eb50ff6658c6f786a9047a0fcc6f94255a97e095467d423d8ee605fc11e425599422aa4035899709ea39c412a8eb509de29246f78d691be50956554806b132e13d4ae98e70847b0324145857f111e0c9c4be420d8c42033c3dd972732220a72067c02901131b3406785d903ee4f0410683570111083669a80cf0a760aca044c6cd283a34d415885b90bb207cc4728e29055e271404486870cb6197c11e8125004641f45778aa88113033c36685d903ee4f04a0e8d35056207d44728e290112008c50a823c811334d415885b90b060abc067820d16d21a3431082e1047a04948599029211a426c0449612841b00646e8818c83cb083410a8ca0831f26445d3418d9552228c2768b44819f00a406782b100321b2c36682a5031a07943478687135a095479080592cb2124c2fc9403160e11b425b84690f1e1474541848f031e10d212ac1e50d1e063436586b7321a0f44b2c41e5831a3c843e19684831b033c0b1898b054a1b341578a150562073c69a941d047a5de40118ac30dd1033e01480ce81b70b3416a9578819f1b3406780db00b220cc158980f0bb2143cbbc81f711ba119a067c0db019e1b3415880190d1a1a1cbe88e9281b71b3402c8ad72cb23c843d68b072d0a12dc2e840cf8a9a1f0c06796850bee153c158818d0982160c29380bb0a4a2684a04836701b506362a687c3019e0abc218842d2d0a0ac406d980f17165de40f2857d0fbd033e2a6854f0562006402c87952eea1b3415780db0dd6196406786090b1a063412a957b11ca0d9a12ac5bd0c8e27941b341e58fc61fac347942f078a0f041b3878700520ac464680592ef2123a0d0c7c3012309549f5845b0d32208c2b393eb082212f424286232dce6444c168255143e58bc0f280190ba617440f981f70fca024426f8a2b12222204011835305c606844c987650ea20efa0d0c5310a4a0a7405281a125264a5c830835b25210b8e25a8bf084ab540434c4113822653e4581839104aa044e171811306360abca8887670a450b8e34c84bd1b4e287c089831b05c65ccc34c84bd03ca4e1453741138a720f8c08941d1822614ac18b86cb0d9a0744c918a8283a31a3c58141138f86188cb73852508560064295962f083a6444c168a870d26074434986230032079444886990822044cc8896e72c5e0f9c1f28a8b08e2181c64c8b110e8511c600c81fb061a0cc405d8c990e8510ae2958da685c712040c082e108e20b8c21587bb0a565c9c55a94252eb91206298937505c2) (q (ReplayFast.packedGroup 6 0x3bcaa882ad0162017c037806b1b4e528ca5f853b0fca1f8c22d8135003e0f04295852d00d6296451a86e915ea2af2058c05f00de01ac156808a815f16940cc405f815e0ab4056805e815f554403782b10166369c29d85b70dee4b62056c4510045017e63080ef00be01ac037808b015a029402182b1015e066c10c80b11a1e28fc67d8d11034a062453180ed0c161894037806b17ca084c1f088c3114a203468581c102c6052c67594ef2eae0a4415d40b1816201ac02182190546007c037808b056203ac55b823312d2298c0a580ed0bde18941358a3507620f6c4788d851b022ffc6b689810ffa5704a7740b1808601bc089853b148a29fa057c0f300d601bc04580ad015e01ac07582a300de554422d80b107d20592058c1631282369c284852b01e22ada057c06b00de022c05282b11a1e2f9467d8d11034a043410983e1101a046c4618d0b19be22940b18ceb029a5d5c15b8da70a560c6a056c05f01e60dec021806f058a2714c7f8a648117002c5b44045898a133c042853d1d4e14cc022802f084e0afa03ec01f25ce469c04592990852007c973807d2102127c11491a68117007c973807d2102469c056808b076a4c4a056c01f1091022e03e80ad003e4b9c840849f2be6469a03ec197031a4c4c03e8e29261a00a40ce407d831a4c4c044807d0b821a6203ec18d2626071497e808b2466195c03e801f25ce121c94c803f234e00f430f81970392130c058930d033a10f420181eb119a134c9d692f30e320164981802f260e25ec07a808108520caa045c18d262600fc0cb808b2ef664dc0c580ae831b071c00f92e7234e127457081bd031a02020e3c01f1092469c00f92e71fee21bc46a803d283257cc9898487038a4bf20dac48502bd068630a80470749065e38e80ef032d067600f92e709364a6400291a704ae020208ac31913d20452056c08b0159065e8d3801f2626420497388490769022e8d381bd019e1c740d092e72102127c75f808b10925a5a045c041019e1c740d0865f2532072417082e505fe499498a808b0a5e21ec31089e504622eac2e08ec6831b095c94c4185a30a416c141928682fb0d8c3de4179856200640678392826b0dec1c08245026a5f4c526962682e7010443040bf889a391a05ec19d089a2af2044c2b10032033c1c9817902e6205406782b132c61b3c35580892a8202f4b67980f171502f606782b11352603cbbc40898112033c0b99963102a1b3c35680bd1c1e05e405f82af056237b45cd8d451c4a341c0e788030192262455b88bf04a22154a50408982fa05e40b982af102a033c36787950566208c044417d82f205cc05f82af102a0ac400c80cf0d9e1e541598ded01122c94c8181c682f305e40b988150562006406793251a6a07d40318af10d9e115435686ab087660dc2ab86090a42189a0b9c0bf032a1024c0780bf032a55041578815019e0ac4bd8977901760b8c02b96cf15e21b3c19b96411b5e06342ac8172817f121440a80cf15e25904cb182af0562603c99288e51a6a07d419b80bf0bc219845644179902a033c9da417380462adc5f54153957a5364224883e81e31c3c18f40e3833a2af4a6c848901e102e6033822300c22aba002c0b9027202a4002958881bf0c44b6440d98c4a186a05ac0cf0d31026e067971c809b38fc0358ba30136083c1ec80b51d1a01344638d471082136a026c3d9141e013400a80cc809b01ac5d1809b308e083c06c81e7009903660358ba3013626f2026c69716ca3902005c015011218d400a823d13625e7407f86a702a601345dd85c101b2037c05a8321184232841058dd704a605f400582b7159e22cc45a890f11160a4ca9489c902c615246f8400b84a64fb40058df1029e038c6f7816901922e44a48840d05be10e20b4c3cf0529038e1e780d1313e222c19a40d9809a2eec11e82cb2c8607ec06c404d81fe0054bce8153100226c435383cf009a08f43c8838d0ce202d46108dd72fe60b2cc158df1194227143958561029e038c6f987730b2a50840da40e3af3a054c3958515032e2a24280825101fa151c2c5890d0b4a220c67997c0809b005411e87eb009a17ec0714153816a37da07fc08930d5038e4d883cf2f3a1db4044823d01c6037c07f812706961a9c4008dd704a60e345dd87811be6536c45881b50e56058c6f840ff9bee38fc6a481df1bc1038e6108c3903be307206fcc9b0b822ab206cc0d9047a106419b40d9802a022415a404d802a022431a4015847a013406c80df01c625d4137801481bf0a3407f40d9859a0a8c0548041066e166406c87f1053e09bc54b89e52ef1013611e82cd0546058c146804d011217dc35a80d501be27c405480411e4202e4bce83310b321d7418783130f965bb4142840b0ea656a200ac23d051a013400a80df059a0a8cabd80411d625d9a06fc23d01c60a3407f804d002a0a8c0b180df016a308206fc089024e08f44ba80df0e161aec6d687cb04de51342fb990a81bf022406f84ef1cd1038e11e828d01fe013400a82a301c65ec4021885f2ece002c02a87f105960a7cb76944d04de17bc0b78412826f0a745a540e3851a03fc026823d002a0a8c42f81370596054c0b4833703f607d407141698fe20a7c0fe81f701c71e9c0714153adda513485484cd2f8104de199833106361fc40fd82010e4a1c8c3d3829f1522) (ReplayFast.packedGroup 6 0x41416d80cf04460424aa381b08213033c4484105820a042401494610655119e483885721a1116622087c30169012629980490a6d11062db86d688730a7c1354433932639cc5404431819e1a54c168aa2885b0d9c688442b90ae244c18090ca80331ae400c4429803e467a213c9ef0149109606784a10329108e2049884883b01341f9827309ce073a02fc4f309e2071201ec05f0079106602f85748033006446d40ef80be03ba022c0190089068602f81a0831f017c0c743ab80be0eaa066c0190199024602f80908827017cb99420d803208320b9c01902e502e600c80b8826f017c09b4411803211aa206c05f0d09100e02f86b087f7017c3e343f780be13921f9c05f09b90fc602f97b082bf017c0af401b8032006a118c019046106fe02f81be870b017c1c243e380be199a1f0c05f09690f6e02f855082530064094420780be081a1acc01906b1023600c808c87a7017c2ff404780be011a1e8c05f11010f3e02f84f8834f017c0d343bf80be0f4a1d9c05f0f610ec602f8864800b017c002416b80be05aa1d2c05f10bd02a602f80a88727017c58f418780be061a1c8c05f0fd10e3600c85f484e7017c139438b80be1c1a1c1c05f091d0de602f8bbc86ef017cabd437180321eaa09dc019027502ee02f80ba86cf017c772435b80be5ada098c01902610d5e00c842486a700646e2433580be2ee2195c05f176d0c9e02f83f68647017c23e431980323aba189c05f1d210bce02f8e9c85c7017c2e44133803204ca092c05f02490b7e02f972085af017c4f542c5803233b2161c05f0f050b0600c87108307017c0c142bf80be5b3a0c8c01903210af600c889a856b017c5bf42b180322aba0e6c05f03990abe02f86da813f006404f402b803200aa156c05f2ef501e602f8078854700643ee429d80321dfa14dc01914810a5e02f95a2852b017c5cc41b980be06e2149c05f2ef10a4602f95a8850b017c341426f803227fa135c05f0569098602f8b5484ab017c4dc425380be26da11ec05f171108d602f8b788467017c5bd422f80be2e02116c05f168501ce02f8072805f0064017422580be2d0210cc05f16e5082e02f8b46840b017c5a7420380be2d620fcc05f172107ae02f8ba683cb017c5a541df80be2daa0e7c05f1739072602f8b96838f017c5d841c580be2e120e1c05f1749070602f8b7c836b017c5ae419d80be2d420cbc05f16ad064e02f8b3e831b017c5b0418b80be2f1a0c4c05f169105be02f8b9282cb017c5c1416180be2d4a00cc05f003105763628614826b27ecb59412799e20d14160411d8586467208dd2bf0d8a4b02089c96b0aad043651286e30de103fe89b87150882113c89c403d971a13bc6e0403780761222000c0010a52007c02f807d006e10f44fb844f140602a417288b901fd00de1708041003e00dc0678621007a4a4c94691f12b8a23344678ab511b223fc9cf828f0c0a4a3c3a2805919622a1c94b87af14a2043492886e52dbe288c2e7410d8392583c271853f252210ec26b8540807b1884020801f0eae0b94086803d022612248f641138082072443d86e52dbe04140b195c5119e4e7ca24862913a22cec3048059032624f2086c621019e184c0e492e323f6498c116887b0dca5b7c297893b06424e4432686e725be012c41d8e1b127a2ad432783fb05ad00de00f92e923fe00f4244929a800300dc03e801f08a2047430987572e2647ec1169895127600049c886e706420c8c07fc87b24c500de03e801f00be46a48cf9159019e113c317918b09121d5c01b8297036a4082079c491089e57ca078c2f324bd03be5a58561173d03b68cc9697255103aea5f81e4817b08ac117828681670224026c0bd27d637d4a5f8cb3009a38e42ca80b301a630e42b38e2281a7083c254869d07361264a85404d809a02f63e18e40809b013461c80eb0a1e38d405e879101da575c71f87fb0ac2034c6fa942707520ecc1bd8ddf1b021bf43ba86fb12e2295a069cc391c7e15843fd814f07b20d2c06983f1123903b60268c3927d602cc6fa404d81d6388c2d18b872b0252fc0268df481d752fca7c8e4127d63a6c2b380bd27d6143c71a882301a738fc3fd8c39042237d407f81c3323902ce06983d90f22386410987ff1d360f84461884f0a1e168c71a99230165034e10987ff0f220f6474d83e1118e22f4659809301a638e4a61866508ae1234336816f1c45034e06980eb104638fa075c79107b23a6c406850f1c69034e6598e230142030a05ec05f174502ce71f8127298d01360268cb281630a0413f909280df1b142ed860d13e901ae36282bc80cb1e6c3b4405fab7a2504032805f016201bc159843300d60ac407393eb07fe13c41b840b1928201ac03782ad0116017c0119551297e1c0c1a980ef05460a6c07e80b080cb019415680ef05462504035806f0116017caa880b101fa28ba058c2b10dfa1a648cd92ab31ee2adcaf9406581de02c402f806b0562019415682a3016603ac10180bd07fe13c455240bd80de0acc02c80d3056253d405e80ed0e3a3052076c2b300b220b456d81c12962058205ece63087203f4c8880bc81d702cc069822500ca01bc02f82b300b20ac4456816300ba07e45178439046a59fc05e40b3855a02c402f82b300de01ac15880c30dd213c4456816303f2345c0ae8d1d2ca633f2058c0e700bf))) (q (ReplayFast.packedGroup 6 0x354430a8ddb03fe24ec83288d92dba24d40ed804f01c9034600184b100ee102405940778046114403b400380de008c2b986c502ba391c83796ab23ee219c46c80fd0962000c03bc44502064aca001c0230ae6025c362815d23ee41bcb55886711b221bc41a93910d82186408192b3104a5234b6e854501a213bc418874d000601dc0cf81688207654c05d40fd9caa071c27784f72dba389422992b280df00240118573232201bc24288fd165501be8cc84511bb624ec9c8806e811f065472d406f8ae6154c8cc84510166114c8c7806f0caa458c328808f04da0a34a46915680df46642b994f7008e2adc8ab846101f9002601185730ca6122c037855323321834228810308a2115c538918f0c5a0d3432288e71276118c46c8009126903c60ca8e5b1c9e071a037c0230ae603c4141806f1c8e1b142288ddb127640cc46c96f320ca040e22980b280df03c4140801f04ee008c0818e5500dd040e0219225055a020c204820680df122c32986c508a201bc05987910812065456840f18916008c078813b20de040c96d87670476007c00981711a39040e01180f1027641bc30c848b08ae010c08189770a564b4c3ce801f0372004c29292c70b0e15c468c817188120ac209dc6190ce9040e30c895110e25f1434540f18d8a114428f8eaa80f70c2405240758ae64b64011845100f64b048cd80750206016405d80f102e20292078c0430ae603c2081c57323f2010c95a810300c205d405280f18a6213641d8813b134a09d42ce80f1130105d62b992d9004611448fc92b5020601840b8c93707d209d2081c57325b2008c22886130656040c31285310a4a14ac5f980a525924b54838864d064a03ec0d1832124be4f240b7c2e130e101d6031857308a64ad496c802308a201ec960919b008647e408186250a62029401c807509a25b7447188d910e224ec4148605095a04343a2861a80eb466c0528039256a47e402983ef25b2008c228822b081214ac2928191259211fc14780fb00ea207a081c57325b2008c228861304ea167449b8763014a24ec46c828f02dd01ee2b9919b0206114c03d84d32569040e2b992d9004611448fc862f08ae466c0448171017605d413a87670b3a24dc14880a516ca00ac9f595011ad2040c76a41758176016402185310a4a189456081dd0e7a104473141718ae647e496c802308a2466c95a96f311c62364438893b0c0a1d142ce862502e214c441484ad0c36043203dc57325b247e4317802308a2184c22992b52de619ec46c828d1276192435e807a82e300e4345416f8a4e4b22081c03506ce335a046c4991d8900ae04689e5011200ac0c0408da83a088c020817502061f9c080831900b20232080c089030103262d1995280371f0c0b880c9054a350400d8dfd301e032c67e814f020201b4702816f1bfe16441534171aa22032612483d3016a066c064801b02de33f47f88a69013242d40388d5e819303240bc826a81930a947008cfd10221744aeb806d02de1f0c2d18e05149237fa00dc01b279e1404a5f806d02de143c3e18dff0b2238140bf988d124a216c1dd401b803608740648ded03de4c9419140c9803610f4a8883d280370324700806d02de0dc467e8ff1264a34d404c81f50aae143c3e1801b0a4210cc70140c98d7a0c8c1fd83ae803701b46ff817f0b221cd4408816f003635040648db3306a08d41d084af01962e1c12385213261006e0b782a51c02006c4058e05297e01b428783eb1bfd006e152832311ca01b41528e011b6605bc0f78ded0036380c0b880cb0a1e37fc5b283eb1c09006e00d850f1bfd006e0f78ded02de006c702806d054a38041f5ca4919f90eeeca28cfc875f07bc6f64235875e08d404484ef1ae90ebea5f80891aea08d46b884f51ade35a46b98c810f8635e45248cdc86eb1aec06e829f270a0a5c047870917e9006e2e0801b07aa012440387170775006e00d843d06ea0fcc1ea83af06ea0a5a1ddc5b907750dd638b837487ab1c5c4038a3d0b721f12179c03f2ed60a1433540d38b26034a077c2f301dd069635e81a482530d2c58d40b7816e04a21bfc13907d50dd60678f5886e7033cb7341e983d2461a1b8c0cf15e10d96067972686bb033cc88435585c20122186c39b06b90ac620783d48463033c1184273890a0d5208fc033023d095e0678eec83f718649e685e52971076635d86b90be507469c2808f056106c601187510b3e08a49564091819e02420c0c27307ee10720afc8010d91007600e838d2bae0dd208acea111d901260248105819e01ee9f5826a809301ec0248029020a4dd40c081bf02724fac1e28a11128d0416082802927d615cc03d87670092033c07382b300ba0cf427b8932820b057c32f807b00524fac02480cf28e22c3c08a831308266464348810482bf00a40678dad08250416a7c843080f74fac01481050f72170403d8947028f0dd41bb407b809204143dd81b10b8218841768147090a1a2403d86d101ce299203dc04905da0dc44c0815f28760dfc03d807d0eae468c12b92e482bf07ec186863a828f012408287bb05da06c43d487b90b8218840678edf1246057c0d38373028e0d941bf807b00fa40844779074836314c40e84105819e2a1c41180b4809311ac22c810505b6033c4488459020a0b6cc3881b103b2170c2e080488363033c0d8446b88b2) (q (ReplayFast.packedGroup 6 0x672152c0091b4a521c052429981f20ca2147c53f189509f62e09501050108460528107084e1d548a24201869e13bc16141eb956e0bf413e41719a6e46d20acc28f02e213a40ac41e7881a068a0d9d5a70315003e3b1893b092a003a0d4c3012c7e1d4c68f419f8696032a018c0290061052e2e28534827b080c33881808233031c33880b2818f031461e81b3018d045e146818a818f159c71340c582ce03140638117284e0e9c6c28a550692140c7214117818e03140b38df917762f6c1a28d850596106a063c0c502ce031c6fc8bbb17b60d1439b98351b09031e063942707860a8409e8d4a818f03140638819065e36141a495d71c85031e6f180c502ce07ac0598df917762f6c402834510221cdc6c28d1313e6062cc9d8117066e0b3c46082010682220c14f942f018d045e049873703d602747138337083616fc9c1830f2ea1031e0cf8730818b4fac06295010366389a062ccb703d602cc6fc89b5118e216445f821115fe2bf4689809909de38c40c5814b0532079c06280c70352046408b800909ea100214cc3c905de06cc0bf93851c4e11a471e413d83d602cca138d1306f60e9c6f1813d036638f4a1285a51c4d052e0a5814d029e371c71b8741066d06a665b89c5035102268d891d31da611340594035811200d2027c089009d017e044805e852f02241ba42918112106209bc089026d0a3e04484028503022420f427f81120ba2139c089070909ae04483e281870224061426181120f6a12ec0890771096604483cc8493022423d42478112135211dc089067908e604483d0845702241e7421981121f62107c0890dd9061e044818683b702241bc41d3811234520e4c089066907160448cc48373022418941b381120b8a0d8c0890569068e04483fe833f022437e419d8112146a0cac089052d06460448290831702241354181811209820bcc089191505d60448d5a82e702246b341718112382a0b4c089189d05760448c5882b302240e4413b81120712093c089180d047e0448d9e823702240c54103811236a207ec089185503b60448e5a81cf02246c640e58112316a068c0891b45033e1378330814f215c0d991e081370dec1ea83a080a70dec029409785325d72048c50f0339023e0938cf10e02309203bcdfb06c60c3c12c405387aa0912026d19925b20ed4837404b956e087c071403d81060b44afd4035809a106419f803c806302449f58049016a033c0189501006a12dcca985d303ee012c251826b10a601641bb845c809702d43b393eb00920b84242835d019e17cc00580ed03620a4201ac45f016900c605a810906ba12ec26185d30ba252140f981f70fc61f9c15f858b09be10dc417851c8013000c0188009231a012c149803500b20ddc2da906307da2c1413f96ed251a0d9451a8048806b0024025829323e64aa415980b30d8a4aac01a9413098600141d2928d2ed60874a12954715be074a01ac2b320c600d458284851852218a025d1f300124aa403080e701661b14955822300a6012c5b29953016a130c242803480a702240ac87b727d600141358b05053205ca025cf210c6e18e4221835c8063022400192a9001200c406184f10c8613dc1f18823043100c600192a9001246343bc80310096016494f805310ce236449a84d1009d014e77497c520c60014052403180064aa400480b300a646343bc85b500e60ddc8318031014a3ba4433886f275a20d483186c52556008c49b92ad0aee18841b9921d0e5201dc32e890101364a9c1399703251901de95088932ca1014e00492a93206030c029806f8c8613dc10c40538186077c27a856707c5013e06183e11a1213bc0ef4009a55200a495586c5001210f48c6877923e61c6c0ff8945127e418c4389407007e0ab490e8af9049e5f1459e8a8d31e20292004c029001100d694f8053019e46343bc92a920c600d4027921d160a5f3447a80c309de53ca027d29f00920b84414886711b24e44b79948d14664a82004d2a925561b14242843d231a1de40ff9063007e002457c8281037a0a1494680a50fe63d8401c925323e60bc46b540098d8a10f400480a52f8a21ac4349407273e4edc33e4009887a07fc83186c5037a48741278949273e1c6c8f9400380ea000c00480470046010c027806f15820aec21984a5032a4faca5f87c3003601b425583c9041e3a344648077016607fc71392db0e8e0db203bc02308a211142b192b301960fd401587b680df00242588077001212c4242804f004615cc05986c50aa6025c723906f2d5647dc433886f11b201bc96d85250a624b1c052828f023e4acc0b380ba80df5aac436895310de24bc02182390f2e097405281fb0b4249741ac82e10615013e204807108a610f43a28023009e0aec2198519094a5aac0ff80cb10ce158446c882523ed013e011852b084a149404740098e8a008c021857300122b24027806f032a14ac56099530a4a114c047c0a709460f3a037c009009e15cc265404f80460aec2198e59050604ea004c009097e16ec7f8400981124faca4285d30ba207dc3f38043050a10e2001c0750012008c2b9806f0006046c95f845103fe02cc83380890ae6046c72a845308123fc428883da800701d403780230086011c00180d1009e10f42288ac10c2a1d9c047404f8166114c038808927d639540c583db1cb6385c27483cd2b4e) (ReplayFast.packedGroup 6 0x143c0688773298616540bf988d114e30643bb81ad328a03ec3e980330245023e04682150f86040c1cd8a5d1186243c2ae94e7088e2e3a02fc0b300be208c073408d808a04ea036c5c701190116036804513024fac04d823480db01144c087c327d6648caeb8823047a08d42d181b501d20702022d3eb008a023c036822f0e8a159c11682950ac2008a047c04500da08bc3e1823d038202d433793eb046a023ca5f9953036a168c074c0d302c9023e9f582350e8a08b414a8561011e52fc0da408f8f8608f42cb936908f21dcc07a406d808a01b40e0805f036207bc119406d808a1f0c11e87452aae159c28785b7046a0a54a8081650ba2174c0da87e503ea044a022c4f709ea023c083804500da024e9f58234808b023c09087c309de13dc4008d6902220854a5f85670b6e102402484a3099e105402280930de603a407b8129191212a46d040f78b522f342ad8c0a81d303a407b810f1b39023e27784f51b0e16dc09084ef1b2613d46c38d7d0e8a5094ca982351806023c2b08151029e0d8437981aa82431f0c27784f5024235f46cd8d8727d608d4a808c870262143c6ca4131809212a410d869c824313dc27a81ef020f35ec6b48d7f020e0446aab8234820f13dc3e180c709ea35ec02494bf190612a415c869c81ef35fc6ca8c0503de15846ce406d813652fc1ec84ef09ee13d43e18d910372361c03683a103de360c6c488c710b203dc60099530b1e168c2f483df1b1503de27b81b909ea026c4c087c31b2252fc03683d9074213bc6c381ef1b12360c46189730e5622fc05a83c901ee0f1498440f78d8a1b04270409ba97e0f6427784f50f86640c07b99230b1e208c0658d911b0e01b404d81ef1b063624463814f10b217a416485a31b1503de27b84f5104635ea07ac5a302c903a61a3834b180902360ea94ce80f3061c0e4834b02b101364ec8bad1ba9012e9f5840903cd00f616284c4807700940148767000e167c017803b0856029c02586c5093a291c076403b805e115420a80070052167c3b38025087a260418d803b2362432c0b8816d00e2057201dc03d0076041c86b83ab0d8a2b642b2403b807a1e2401d840511a6246402691d723c205b4362849d0ad20a3c076404d80761014467939f11a624644a996fd0e0a06a436986d51da61b1436186c7065205b478781af01ee07c42b4403da3a646cc8ee90d515d6127420b402f800e167c3b38025005200f418380a7005e012e86a830123bd00f6003859f007900be362840908a6098407684a3094a3dfc0388a1d02b9001e012843d005e012c204802510ae00a4017859d042200e421e804b000e114c0268079094e009421e80290b3a114c026936d0e921d3c7ee8433157e18549ea81fb10de1e641b693eb116e2324a53801a80f3010c014840900f22afc0614079855a06841339248809b1d4c36285552691001e012802f0eae10f4014804b08a61d549a682110072075c42b836f162e03d407d80f910ce4d9400393910dde483ca4689e3051a0c8416d86e10315012e42b804b0eaa1d5c138933c8097215c025875304e24cda025c85700f100be0128857005210f4017804b009a01e61389332809b61d442b9649312a2c5c2f1886d144e482a01ec76713024fac229818b00e200f2017c02f00971d9c9f5802500e2114c42b8981031600f6ad3802504e61f0ca5f8a58805f00bc01288570ece260418d802903ae10f401e8271226100f64c08029087a5c4c89990e10c5e62546da8c17275609dc146803d21d900be012816d0052215c3b3843d005e114c01c802903ae0d4403883d902ba062c20495a7064d00be0b6803910ae1d9c4c0831b063e013403c802f312a012a03cc85704e100be01c81d718224cf499d803f00262a1413b932d247a0444041802e809b05b401c88570ece260418d81d7048236ec433886f275a211c48d81212c1a5c5c2b4819b01ea14fc026933b265a1bbc9f085790ade15ec7f89327011a4242026c03919a2012e49b9206804b10f400481312b8a23349c880e9014a0ff4014804d004a4b6402582e1095a0434184827523f218bc03c832104960a34085d3eb031501e637280170906297c16c8b3707f1012e09883b700110096026843d026203a401490710012571446b8871014a4b643b5929b00960c240128274809709c4004402585c204342e5800907fa18c402585b106c65b240128388809b10f4014807902160134004410b80f20024098843d2b8a235c43880e9014a2cbc085827100fa0b8400b8cda821701e4098843d001263743184079801204c421e95c511ae21c407480a5165e2344a0383fd00521b1415a8ae7049e0ac415d803f23e2479415680790b4e101c14281cd098a052c2d781bb02150aee21e800902621b1415a8ae720660a0c06142b5893a0022158c54b001104c600480e9014a00ec014919b22ae01ac8cc40e980120ac40388029087a018c15a89090c6209c409882e101d240cc1ce8e46856b00241588617005210f424e8905119e4e7c8ab91990aa61c6a158c07100460024014843d2336571446688cf275a23fc9cf82b100c618c413882e125b247e43028529259200241fe852f25aa2a3409880e920e22adc267846501964b042b0850482630ecc56387d7010604c2158c43d0052466c01180092b8a233c9cf91f90d664b62153c2490836)))) (q (q (ReplayFast.packedGroup 6 0x1d5c3aa80150e8a00c429880d90a4a03240c282e7005a457416e91cc805b03e4173836f2e2e1864421802d26c5019601f800d00ca081c0ec82fa80cb00fc1c58207074a0bec3f39452807f006403a803f014e019403995010305019600c807500ca029a03ac0310dfe2112032c0b7094d016e338804c80a300c488290c50506401200ac0311a66477a006c2a1001a01441cc801480a31f0c006806501662714028950119f20272028c58113890036006806501d6016c0598019052213d49c287c3003611a4a8082d700a1003600680158f86031a006c0190e8a005401180b3001a1b0c00c863d0c82019427a805b0e8a00544da88c1110602f446484ef079220043a58751051604d43b787730ee201d42f589270b1e17442e987e703ee0a7c12881e10b3501d65748aed1ad22bca006c05b016600643a2801500ca26d44608883017a23144ac828d0062057c23786a30dea1be403a886727221a84006824d241901d600c86f90df6019405984f50e8a00544da88c11106231c420885900b613bc075880100ea02641288dad1c3a54040ed409985120cb4143407581322b8c283948880cb016c00c8745002a02cc0fc825504a61f0c063839907ba2304462888312b2008c032815f08de1a9437a86f9039e1a846d688f3297e094427d8d55031901961ee88c90f86031c1e480b310021d2c3618751051604d40c7858f0ba2174cca987e503ea561c077405b8f86046200ac015019900d601888ab22b1006603a809f00ca062c3e1881101a60f141e0801911be034200cc06500ea1f0c04f80d3078a198c408818b006a00c402d88df0032510c3b4815305e60a6a069d5d700e903460a182630535032e018928105064162064c0310f8102fe018844a81434164465903880cb027c1f2807500ca640c01a803107e202ec1d2805700aa0a844b4815280cb01d44098065056600d204fc09f000a01d4049803f0ece606437293eb0316029c17d837f04f20cacb9b82da80eb01d401a80c9297e032c1d280a103221f0c1e08363036601740188239017e0022050c0750142062a065c07500ce03240c58191032a03746d6822306d1032603a818b013e52fc053c0050126017c372803f2ed60b7c15f83bf05261fc43f694cf1329027e01888450062102c228803480eb00d403a811b09e6555c0764075806a13c427b9557038d00d69f587c30232062c1468035013e03740538485270a569c03a819508da01644e282af0841029e3e184a7297e046401889c5024a420a04fc101006a062c14687c3018e0464059848500ea0e640fc809d89de37ba03ac031235201f48ff801f0c2619e4974403586f6027404f80750f8600c4c8183a5026e2adc0808035137e125c20d8311078901d604f837b013a1f0c08c8031087e1cdcc8183a5026e040401a8075153d027e1bd809d1022062c6d695a7032a1e6c0a1409d83161f0c08c80b3038637dc075825d09de230471788831b5a094414494bf0859024617e808080f7029c8cd807b25b900c608282a100621f0c04894bf0781024601480310f86027c55680910e8a04140248015016a15cc17084850e4100c604f810500521f0c048874500920b8405a8485072e005400496970062032c4e2918a80631f0c0248397020a0eb404e8030813f041404f8dad0f8615cc1ae85f2813f1f0c1b98621006102463e1804906ba041406480910c42027c1b9811481971f0c05a85bf043a012409781410196188404840cb8f860dcc2b640c9820a00a43e1835d0212024414e9385032102866d68190813b012410681fd04ad026e13b898f04ee0b9417e90e681270c5c176802a81231f0c018408fb246654c13940338066032a046c08d05ce0bf48c1408da2020b94869405f860a011618f802a8067011406187c301ca19dc019809d27d6062c12c80fd04ca0e64460888309d20a241048168808b13d4019c7c304064fac02280cb00660584a5f819301a60622022c8232aae01143e18202808b065c0c08189297e00cc0b08193061a360a019c05f0b4a50940c0805f1ad2081435285a5297e08943e1820303120e4413284eb03ca01140cb803304161e34aee85ab0a2d017e11287c3027a080ca5f819301963fc405a80a105a901162d29922806722fc0c087fd08ee1cac048402b8126011401994bf011a1f0c08181790736017c46188c70056243c42c80e70b2e57b4539817b02fe05cc068878d0b46143c2c4811f0a025734c91898080bf1f0c08194bf02f20e6c3ff991d011900ae01594bf02f21f0c0818033011a0854461890f00be03442d2992313025f94ad6850f0fc607cc08f982f0b11017e4608967118e22f442c839b0ffe16540bf88a7298606b4336821a806752fc1ec87c30092017c0198c0a80bf017c0158049297e02340478bcd09ea032c2db840909de1314601845708d21a74602408f809252fc1ec8033844656b4019405fa97e1f0c081812702f2088cad680e701a6032406840338f8609141e2820f034e3fc4841402b808a0f64059805f130200ac019808f048d00ce0938563006652fc0bc408f8f86040c1cc80c28067049c1ec81c50f86040c1cd97cf0432231c287814d117a03440ba82eb311900ae02f80b30066159c0ab802b28c100ce3e18103297e05e41cd816713021ffc046821502ea297446388c110b222f44b3808f023e) (q (ReplayFast.packedGroup 6 0x2c292852b01b2011c046810d003643fc87c90fd21f618643ab800e80274fac00280a3000e575c22d4005800601c4003801300fe0104002802b000600940148019003a0df4060401d86be072c1d496df19a900660a4802b03162ccc60682370032030419880cf0666035c29781f501aa1fc416080ab10f1006603b80e28027000c03893eb0006018c01280070056215c00282fd05ca00a421e82491666303411b8013002e043400d90f721fe436c33987570be1005e0b1818b002e186c2e58dad0bda036cbdc843b0546008429a4013805607ac2e68050800b001c00180053032028ca2193eb00c601040c583c5077a02ac5fa89a5012e274a002c0a3000e00149f583c52f725752002c00301461d14003802b004a0bf41728029087a00140f580512d920d8c40983e50f79002e003802b004a0bf41728029087a00bc06c810d003607fc8024005843e1b649bb8869273e0014af9803d2bc5001680591310e5e4382001c0070056002c00280190006215c019862500260f2a00cc00b000a001c024802b003200cc0528009095a00e4181807d00d647c200cc00b000a001c024802b074a081c0428083003a006400682210136043200cd3eb0016081c04183a5000a077400c818b00ba214c004802331fa18c200ec0070056215c03d806d014a002418492db25860474079401980160014003804900561d1400c80c300ea002c00383a501464fac0aa400b801601040548007003a012c0bb806100aa509c0c5800d0abe013a02ac0070016007402593eb02722d941e2404b808202a4015829300e6051c0df805500b206dc025942500cb0034032404baae660dc15e85290bb900760058007003a1b7c3b3400b800e0124015800b00060b9417e88570066012c06c810d003643fc3ab827e80970e1cc8187450032001c015800310ae0bf4172804306560a4c05d827930e2006c86d90ff21f21124668400b800e0124015800b00661f5c052830315720282005d3eb0096001c024800b0db2087c006937710de235402e80090166028202ec00d000e00ac17e894f01c222ec07f404b800e012400586d9043e00ac149807901160f9c150809103d64ddc43788d500ba002402580a080bb0cac003802b10560bf45ee80ff02c622b431b858500b902461f283e702fa09b4134860103c615aa045c007001a2ccc0048007009263dc4ea4079800e0124015885700f602940048309121241ca005c007009200ac3a280190186002c03ac033014a0c0c9b9400ba7d6002c38b87450032001c02480c30056062c05396c9021a1b1400d400b8e8a00640054057800e00ac00482f705ca498a00ec01d06ed012e04e80228017001c024802b10ae63dc003800b005500ce17b8090803725fc66d400b93aa215c0044007800e04fc0058007006632bc2988767000602ec0c595a700f2006c078403f8a5a012a019c7c30016001c1708057087a00a401297370066509c187831504e23aa452982810eae1d5499e40338016001c0c580331fe2023c1ad87e7291d00d610080c28067062cb9b8057004a018c00380290db210f41708133028a5f6c13880d5006600fc05880750069015e3e1800b000e0ddc0b5832b0526016405a973700ae089ca1389c32b02066202bc00d04d60acc04598f68017002c04c840900ad0266a8080292ed602142114057801600a46934033861e0c5432583530725002e9f580bc800f002c01980072e6e14ac0254033801601c4019403d998e58b44d74033801600f417093eb006600a4012843d03160a341388056811f0beca0940578db2015c047875702da365c870403d8016009400393eb007900fe061803f0401023ec3a933524061b146b5404bb2a6009436b804a807b115401497db0b6e1c4c220803d011d006e0cf801a80af4ccc0b6913080171f0c00580430006015c5609737297e4fac52c800d01c21e1427880c280af002c2b3805707e20a4c19580032e6e08e41139427284a02bc4e1405787e2015cbb385990fca1f0ca1793eb07020f0400f400ba7d602fc3e1809f0316003406180b52e6e088c253809931ee13c4005409980c2019c04c81d2817f4fac04f97370f8602d436c82e1094e087c11f88672722003413580bf0dd263da05fc18b051a003413584a70f8602d4190836b1aca0f1a059d8770046113c152409f81661edc11185b731020e34095809f086902ce0599427017b0034b9b848505c208a40618009001602de27b82c28167555c1d28293031600343e185b71a4e08c44fe80a79b5a013a050c9d50011027e3f185aa813b16ccc3b409981ba07446d6407583160a3420580751b2d0226b9b802a80db119c011406597d62ccc011400d801a062a02fc13f005500c6018805e807f0a5c3744031b226024a00ad84917c5003601f82a100321d14006828d0062019400a94d9157e190c0118753013a01b404482a728da08ea044c0190e8a00c4a6c8abf0c86008c3a9809d00da0264170831505ea11d407c808923aa21d49044089813200c417a80f908ea006455f80230ea6027431f809f22b61a041258877112a0b1c36e85250111027e14180a080db0c44036409d8062167c13a8283086501b6018824904765b2403696c68133032c8c0401580ca003401880150012113c723401580320194006855d0ac600fc00a80be805b172c06f40158032) (ReplayFast.packedGroup 5 0x2c1d1838f2a02079a004c00300822fd40288029000a011c004831d011200fc0b1803d08820d5c1154009800600a4044804117ea014401f8025007a0d5c01a4003822e00341958293018600e467d81df17ca084c04480e11a2200bc004801b136a190446187c3109e031ca6384ef1a165fa46848163006601542178ceb0006101c0158011056e009c0528751012603e4287837b04b604b46864039801a030c01c802f011202da01cc089001a01bc061401f803e0d1419d401f985e0ce460d4013806e1d9c049801702de0be413c801f0026010c2278038806f02b401740178042003c040807d000e00dc00b407999ee042a032c2e100c9014e170805280ef0b840aa40018002154a03ac10b05c20332039c2e1010d01b617084c680d70b84124406385c2097c085402b870600aa02ec0ab0215016e095802a80b30b8458040578216205c01540559b5a042a028c0d50215013e1eb810a80970b84599404985c20672023c97500550106166802a807f0b3c015403dafb600aa01dc2e12fb100e600090ca806700048c7402f80024662013c001203d0086000918a803f0004868401d8002466a00dc00122ad005e00091588027000486a400f8002468a005c0012351001e0008428800b002c00280a3297e0f12002c00b00e20094002800f00fe1f0c00383c4801f0014038802500162fec031803b0f860f141de821d0b76267c00b8542800b002c038802517f600ac002852d001d002eb9b80710316002c0008069004a10f43e18013061e0c542cf86270036006414080cf06a6026423984c8803700048ee827503d2090c8af40138f861b641708069004a10f401d83110026006416780d7019e1c9401340198346016c3744013800247540f491b50532435a005c18b00e202ecad38069004a002c01f803a80171f0c18894bf078209cc33f80ce800f072ca80862b03d9001601d80d90a56150a001c0c3034a077c6758cfb1a222f941a1958b2fbd00060018071000e00ac0018025000a00cc17b801f005201f400081bd27d6002c599823704f613f4244869a8017001c0158003004a0014019800127d6062c0de82f7003e0b94014843d3032002c047805714c2339a000c003004a001c015800500660bdc03e801f05ca0bfc014843d0cd21d5c00c801b0002004c13e835e8037007c014843d210a09d41da92ea8033000c21e8029000e00ac01282f7000a007c334803305ca1d9c000800b0027015c1da905280171d9cc0c806300820d7c4d286e512de097c0c5400580060094003802b000a002c038852d05a64fac007c6d71819002e0028003002600bc22980070056009417e82e50052))) (q (ReplayFast.packedGroup 3 0x2e402f822300b6015caa98003008a024c01886e5009e1fb402e4003a97e1f0c1e08e4500b900060018355002200240028001004a01ac00587c300da3992000c00306aa030c02580008013000c1aa800d00ca030c0258163005e007401186bf006e0022008c00306aa1d9c05198190026001400a80250092004400f800b8ce20e7c005401588360aac372806300d209ba009c01300060d5400680010185004e00698190ece000c454801108360aac03c802d0152056c14980128023005401d82a88013030c5f58cfb19d6077c5f28d110f86143c04a80c50ee63432001c003004a00a400280890f8600243748019009a) (q (ReplayFast.packedGroup 1 0x4a5f87c3072a381c03e80710042001c0078005089e01d2002c00300021d9c051992d00ee01cc00b809303ba014c10b805880070004030805700ce) (ReplayFast.packedGroup 0 0x13eb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38742 : (runProg 6 (evenMask 217) (s38742,get4 s38742 0) p38742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h68 h84 h86 h88 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s38742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3269 63),(R Z6885 u83 83),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4130,(R Z7353 u83 83),(R u79 Z751 79)⟩,⟨(R Z1734 u42 42),Z4970,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2535 113),Z5722,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3527,(R Z6989 u116 116),(R u65 Z225 65)⟩,⟨Z1094,Z4384,(R Z7625 u108 108),Z1094⟩,⟨Z1922,Z5104,Z1922,Z1922⟩,⟨Z2778,Z5879,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),Z3699,Z7103,(R u65 Z434 65)⟩,⟨Z1304,Z4590,(R Z7718 u108 108),Z1304⟩,⟨Z2083,(R Z5370 u86 86),Z2083,Z2083⟩,⟨(R Z2986 u42 42),(R Z6211 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z630 15),Z3874,(R (R Z7222 u82 82) u108 108),(R u15 Z630 15)⟩,⟨Z1503,Z4820,Z1503,Z1503⟩,⟨Z2330,Z5548,Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6503,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3320,(R Z6906 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z790 79),Z4180,(R Z7428 u92 92),(R u79 Z790 79)⟩,⟨Z1789,Z5002,Z1789,Z1789⟩,⟨(R u113 Z2572 113),Z5756,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z267,Z3572,Z7010,Z267⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4428,(R Z7644 u92 92),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z1938 40),Z5138,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2808 63),Z6059,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3735,Z7122,(R Z482 u42 42)⟩,⟨Z1341,Z4646,Z7740,Z1341⟩,⟨(R u106 Z2168 106),(R Z5394 u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3008 106),(R Z6250 u83 83),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z688,Z3976,(R Z7240 u82 82),Z688⟩,⟨Z1519,Z4863,Z1519,Z1519⟩,⟨(R (R Z2374 u42 42) u48 48),Z5576,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3200,(R Z6559 u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3397,Z6935,(R u68 (R u65 Z63 65) 68)⟩,⟨Z889,(R Z4276 u86 86),Z7459,Z889⟩,⟨Z1820,Z5023,Z1820,Z1820⟩,⟨Z2658,Z5787,Z2658,Z2658⟩⟩,⟨⟨(R Z298 u86 86),Z3615,Z7036,(R Z298 u86 86)⟩,⟨Z1248,Z4490,(R Z7665 u92 92),Z1248⟩,⟨Z1969,Z5163,Z1969,Z1969⟩,⟨(R u40 Z2862 40),(R Z6102 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z502,Z3797,Z7162,Z502⟩,⟨Z1401,(R Z4735 u86 86),(R Z7771 u108 108),Z1401⟩,⟨Z2191,Z5455,Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6311,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z710,Z4026,(R Z7264 u82 82),Z710⟩,⟨(R Z1550 u86 86),Z4893,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u112 Z2390 112),Z5609,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3224,(R Z6619 u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3464,(R Z6971 u92 92),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1063,Z4318,(R Z7577 u92 92),Z1063⟩,⟨Z1893,(R Z5074 u86 86),Z1893,Z1893⟩,⟨(R u113 Z2738 113),Z5823,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3649,(R Z7058 u83 83),Z353⟩,⟨Z1288,Z4546,Z7689,Z1288⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5331 u86 86),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u113 Z2943 113),(R Z6159 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3842,(R Z7189 u82 82),(R u79 Z556 79)⟩,⟨Z1471,Z4758,Z7817,Z1471⟩,⟨Z2252,Z5521,Z2252,Z2252⟩,⟨(R (R Z3118 u108 108) u116 116),Z6442,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z729 15),Z4078,(R Z7292 u82 82),(R u15 Z729 15)⟩,⟨(R Z1630 u24 24),(R Z4940 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2514 49),Z5670,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R (R Z6679 u108 108) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3292 127),Z6890,(R u1 Z8 1)⟩,⟨Z758,Z4140,(R (R Z7390 u83 83) u108 108),Z758⟩,⟨(R u106 Z1749 106),Z4977,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2540 113),Z5727,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3538,Z6993,(R u65 Z233 65)⟩,⟨(R Z1100 u24 24),Z4390,(R Z7631 u116 116),(R Z1100 u24 24)⟩,⟨(R u40 Z1926 40),Z5109,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2787,Z6030,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z3706,(R Z7107 u92 92),(R u65 Z446 65)⟩,⟨Z1308,Z4602,(R Z7725 u108 108),Z1308⟩,⟨(R Z2107 u42 42),(R Z5374 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2991 u42 42),(R Z6219 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z646 79),Z3878,(R Z7226 u82 82),(R u79 Z646 79)⟩,⟨Z1507,Z4825,Z1507,Z1507⟩,⟨(R Z2344 u111 111),Z5553,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3164 127),(R Z6522 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,(R (R Z6912 u82 82) u108 108),(R u65 Z30 65)⟩,⟨Z811,Z4188,(R Z7433 u92 92),Z811⟩,⟨Z1799,Z5007,Z1799,Z1799⟩,⟨Z2594,Z5762,Z2594,Z2594⟩⟩,⟨⟨Z272,Z3579,Z7014,Z272⟩,⟨(R u88 Z1217 88),Z4448,(R (R Z7649 u92 92) u116 116),(R u88 Z1217 88)⟩,⟨Z1942,Z5147,Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6071,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z486,Z3743,Z7126,Z486⟩,⟨Z1355,Z4684,Z7746,Z1355⟩,⟨(R u106 Z2172 106),(R Z5409 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3018,(R (R Z6274 u83 83) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z692,Z3990,(R Z7246 u82 82),Z692⟩,⟨Z1529,Z4868,Z1529,Z1529⟩,⟨(R u112 Z2378 112),Z5585,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3208,Z6567,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3420,Z6940,(R u65 Z70 65)⟩,⟨Z937,(R Z4284 u86 86),(R (R Z7480 u108 108) u116 116),Z937⟩,⟨Z1826,Z5028,Z1826,Z1826⟩,⟨(R Z2670 u20 20),Z5793,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3619,(R Z7042 u82 82),(R u15 Z308 15)⟩,⟨Z1260,Z4506,(R Z7676 u92 92),Z1260⟩,⟨(R Z1973 u104 104),Z5170,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2881 u24 24),Z6118,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z506,Z3811,(R Z7166 u108 108),Z506⟩,⟨Z1410,Z4740,(R Z7790 u108 108),Z1410⟩,⟨Z2214,Z5471,Z2214,Z2214⟩,⟨Z3075,Z6334,Z3075,Z3075⟩⟩,⟨⟨Z715,Z4042,(R Z7270 u82 82),Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4902,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2394,Z5619,Z2394,Z2394⟩,⟨Z3228,(R Z6654 u108 108),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3489,(R Z6976 u92 92),(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1070 u86 86),Z4330,Z7587,(R Z1070 u86 86)⟩,⟨Z1899,(R Z5078 u86 86),Z1899,Z1899⟩,⟨(R u113 Z2745 113),Z5829,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3665,(R Z7070 u92 92),(R u88 Z382 88)⟩,⟨Z1292,Z4555,Z7695,Z1292⟩,⟨(R u40 Z2034 40),(R Z5341 u86 86),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2953 113),Z6167,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z568,Z3848,(R Z7193 u82 82),Z568⟩,⟨Z1481,(R Z4788 u86 86),(R Z7844 u108 108),Z1481⟩,⟨(R Z2266 u42 42),Z5530,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z6454 u92 92),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z734 15),Z4088,(R Z7305 u83 83),(R u15 Z734 15)⟩,⟨(R Z1655 u92 92),(R Z4944 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2522 49),Z5696,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3252 127),(R Z6687 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u112 Z3296 112) 127),(R Z6896 u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),Z4152,(R Z7397 u83 83),(R u15 Z763 15)⟩,⟨(R u106 Z1756 106),Z4982,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2544 49),Z5741,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z244,Z3553,(R Z6998 u116 116),Z244⟩,⟨Z1142,Z4404,(R Z7635 u92 92),Z1142⟩,⟨Z1930,Z5116,Z1930,Z1930⟩,⟨Z2796,(R Z6038 u83 83),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z452 65),Z3722,(R (R Z7113 u92 92) u108 108),(R u65 Z452 65)⟩,⟨Z1321,Z4616,Z7729,Z1321⟩,⟨(R u106 Z2112 106),(R Z5380 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2997 106),(R Z6226 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z657 79),Z3882,(R (R Z7230 u82 82) u92 92),(R u79 Z657 79)⟩,⟨Z1511,Z4849,Z1511,Z1511⟩,⟨Z2356,Z5558,Z2356,Z2356⟩,⟨Z3177,Z6538,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z35,Z3375,(R Z6917 u83 83),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4260 u86 86),Z7440,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1811,Z5012,Z1811,Z1811⟩,⟨(R u49 Z2607 49),Z5767,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z282,Z3591,(R Z7027 u108 108),Z282⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4464,(R (R Z7655 u92 92) u108 108),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z1955,Z5152,Z1955,Z1955⟩,⟨(R u127 Z2841 127),(R Z6083 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3749,(R Z7134 u116 116),(R u106 Z492 106)⟩,⟨(R (R Z1388 u83 83) u92 92),Z4702,(R Z7759 u108 108),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u106 Z2182 106),(R Z5417 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3045 127),(R Z6290 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z697,Z4002,(R (R Z7252 u82 82) u108 108),Z697⟩,⟨Z1536,Z4874,Z1536,Z1536⟩,⟨Z2382,Z5598,Z2382,Z2382⟩,⟨Z3216,Z6587,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3437,(R Z6959 u92 92),(R u1 Z102 1)⟩,⟨Z1023,(R Z4296 u86 86),(R Z7567 u92 92),Z1023⟩,⟨(R u40 Z1835 40),Z5034,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2700,Z5805,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3635,(R (R Z7048 u82 82) u108 108),(R u15 Z320 15)⟩,⟨Z1267,Z4520,(R (R Z7681 u92 92) u108 108),Z1267⟩,⟨Z1977,(R Z5313 u86 86),Z1977,Z1977⟩,⟨Z2912,Z6135,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z3817,Z7172,(R u15 Z531 15)⟩,⟨(R Z1420 u20 20),Z4745,(R Z7805 u116 116),(R Z1420 u20 20)⟩,⟨Z2235,Z5506,Z2235,Z2235⟩,⟨Z3085,(R Z6402 u92 92),Z3085,Z3085⟩⟩,⟨⟨Z719,Z4052,(R (R Z7283 u82 82) u108 108),Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4910,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),Z5638,(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3235 63),(R Z6663 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3496,(R Z6980 u92 92),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1075,Z4348,(R Z7592 u108 108),Z1075⟩,⟨Z1906,(R Z5083 u86 86),Z1906,Z1906⟩,⟨Z2768,Z5837,Z2768,Z2768⟩⟩,⟨⟨(R u88 Z393 88),Z3675,Z7081,(R u88 Z393 88)⟩,⟨Z1296,Z4570,Z7701,Z1296⟩,⟨(R u40 Z2042 40),(R Z5350 u86 86),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2961,(R (R Z6186 u82 82) u92 92),Z2961,Z2961⟩⟩,⟨⟨Z588,Z3859,(R Z7200 u82 82),Z588⟩,⟨Z1494,(R Z4796 u86 86),(R Z7852 u116 116),Z1494⟩,⟨Z2300,Z5534,Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R (R Z6475 u92 92) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4104,(R (R Z7332 u83 83) u92 92),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4950 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z5711,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z6699,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u112 Z3300 112) 127),(R (R Z6901 u82 82) u83 83),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4160,Z7422,(R u79 Z786 79)⟩,⟨Z1774,Z4989,Z1774,Z1774⟩,⟨(R u49 Z2548 49),Z5751,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z261,Z3561,Z7003,Z261⟩,⟨(R u88 Z1158 88),Z4419,(R (R Z7640 u92 92) u116 116),(R u88 Z1158 88)⟩,⟨Z1934,Z5127,Z1934,Z1934⟩,⟨(R Z2803 u86 86),Z6050,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z470,Z3729,(R Z7117 u92 92),Z470⟩,⟨(R (R Z1336 u82 82) u92 92),Z4628,Z7733,(R (R Z1336 u82 82) u92 92)⟩,⟨(R u106 Z2119 106),(R Z5385 u86 86),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3004,(R Z6234 u83 83),Z3004,Z3004⟩⟩,⟨⟨Z669,(R Z3910 u86 86),(R (R (R Z7235 u82 82) u92 92) u116 116),Z669⟩,⟨Z1515,Z4857,Z1515,Z1515⟩,⟨(R (R Z2369 u42 42) u48 48),Z5564,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3195,(R Z6550 u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R (R Z6927 u83 83) u108 108),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),(R Z4267 u86 86),Z7447,(R Z885 u20 20)⟩,⟨Z1815,Z5018,Z1815,Z1815⟩,⟨(R u113 Z2634 113),Z5780,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3596,(R Z7031 u116 116),(R Z294 u86 86)⟩,⟨Z1236,Z4472,(R Z7661 u92 92),Z1236⟩,⟨Z1959,Z5157,Z1959,Z1959⟩,⟨(R u127 Z2850 127),Z6094,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3774,(R Z7142 u116 116),(R u106 Z498 106)⟩,⟨Z1395,Z4726,Z7764,Z1395⟩,⟨(R (R u106 Z2186 106) u108 108),Z5432,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3056 127),(R Z6302 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z705,Z4011,(R Z7257 u82 82),Z705⟩,⟨Z1545,Z4881,Z1545,Z1545⟩,⟨(R u112 (R u106 Z2386 106) 112),Z5605,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3220,Z6607,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3456,(R Z6966 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1038,(R Z4310 u86 86),(R Z7572 u92 92),Z1038⟩,⟨Z1873,Z5054,Z1873,Z1873⟩,⟨(R u113 Z2727 113),Z5810,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3642,(R Z7052 u82 82),(R u79 Z343 79)⟩,⟨Z1283,Z4534,(R (R Z7685 u92 92) u116 116),Z1283⟩,⟨Z2016,(R Z5327 u86 86),Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z6150 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3829,(R (R Z7177 u82 82) u83 83),(R u79 Z545 79)⟩,⟨Z1465,Z4750,(R Z7810 u108 108),Z1465⟩,⟨(R (R Z2240 u108 108) u111 111),Z5512,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3092,Z6426,Z3092,Z3092⟩⟩,⟨⟨Z723,Z4068,(R Z7288 u82 82),Z723⟩,⟨Z1606,Z4919,Z1606,Z1606⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z5654,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3240 63),(R Z6674 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3505,Z6984,(R u1 Z200 1)⟩,⟨Z1084,Z4366,Z7599,Z1084⟩,⟨Z1913,Z5092,Z1913,Z1913⟩,⟨Z2774,Z5860,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z414 1),Z3692,Z7098,(R u1 Z414 1)⟩,⟨Z1300,Z4580,(R Z7707 u108 108),Z1300⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z5362 u86 86),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z2976,(R Z6199 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3864,(R Z7217 u82 82),(R (R Z614 u92 92) u108 108)⟩,⟨Z1499,Z4815,Z1499,Z1499⟩,⟨Z2319,Z5541,Z2319,Z2319⟩,⟨(R u63 Z3137 63),(R Z6491 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4118,(R (R Z7341 u83 83) u92 92),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4957,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z5716,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z6707 u116 116),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3271 63),Z6886,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4134,(R (R Z7357 u83 83) u108 108),(R u79 Z752 79)⟩,⟨Z1735,Z4971,Z1735,Z1735⟩,⟨(R u113 Z2536 113),Z5723,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3528,Z6990,(R u65 Z226 65)⟩,⟨Z1095,Z4386,(R Z7626 u108 108),Z1095⟩,⟨Z1923,Z5105,Z1923,Z1923⟩,⟨Z2779,(R Z5887 u82 82),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z437 65),Z3701,(R Z7104 u116 116),(R u65 Z437 65)⟩,⟨Z1305,Z4592,(R Z7720 u116 116),Z1305⟩,⟨Z2096,(R Z5371 u86 86),Z2096,Z2096⟩,⟨Z2987,(R (R Z6214 u82 82) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z631 15),Z3875,(R Z7223 u82 82),(R u15 Z631 15)⟩,⟨Z1504,Z4821,Z1504,Z1504⟩,⟨Z2338,Z5549,Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6511,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3322,(R Z6907 u82 82),(R u65 Z27 65)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4182,(R (R Z7429 u92 92) u108 108),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1796,Z5003,Z1796,Z1796⟩,⟨(R u113 Z2573 113),Z5758,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z268,Z3574,(R Z7011 u108 108),Z268⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4430,(R Z7646 u92 92),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z1939 40),Z5139,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z2811 63),Z6062,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3739,(R Z7123 u108 108),(R Z483 u42 42)⟩,⟨Z1343,Z4674,(R Z7743 u108 108),Z1343⟩,⟨(R u106 Z2169 106),(R Z5395 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3010 106),(R Z6254 u83 83),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z689,Z3978,(R (R Z7243 u82 82) u108 108),Z689⟩,⟨Z1520,Z4865,Z1520,Z1520⟩,⟨(R u112 (R u106 Z2375 106) 112),Z5578,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3201,Z6562,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3412,Z6936,(R u68 (R u65 Z65 65) 68)⟩,⟨Z934,(R Z4278 u86 86),Z7460,Z934⟩,⟨Z1821,Z5024,Z1821,Z1821⟩,⟨Z2664,Z5788,Z2664,Z2664⟩⟩,⟨⟨(R Z299 u86 86),Z3616,(R Z7038 u82 82),(R Z299 u86 86)⟩,⟨Z1256,Z4492,(R Z7666 u92 92),Z1256⟩,⟨Z1970,Z5164,Z1970,Z1970⟩,⟨(R u40 Z2865 40),(R Z6103 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u106 Z503 106),Z3799,(R Z7163 u108 108),(R u106 Z503 106)⟩,⟨Z1404,Z4737,Z7775,Z1404⟩,⟨Z2193,Z5463,Z2193,Z2193⟩,⟨Z3068,Z6319,Z3068,Z3068⟩⟩,⟨⟨Z711,Z4028,(R Z7266 u82 82),Z711⟩,⟨(R Z1551 u86 86),Z4895,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u106 Z2391 106),Z5614,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3225,Z6623,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3465,(R Z6972 u92 92),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1064,Z4322,Z7578,Z1064⟩,⟨Z1894,(R Z5075 u86 86),Z1894,Z1894⟩,⟨(R u113 Z2739 113),Z5825,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3651,(R Z7066 u83 83),(R u40 Z357 40)⟩,⟨Z1289,Z4548,Z7691,Z1289⟩,⟨(R Z2029 u111 111),(R Z5337 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2946 113),Z6162,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3843,(R (R Z7190 u82 82) u92 92),(R u79 Z557 79)⟩,⟨Z1478,Z4759,(R Z7840 u116 116),Z1478⟩,⟨Z2262,Z5523,Z2262,Z2262⟩,⟨(R (R Z3119 u92 92) u116 116),Z6446,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z730 15),Z4080,(R Z7294 u83 83),(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),(R Z4941 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2515 49),Z5671,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R Z6682 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R u112 Z3293 112) 127),Z6891,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4142,(R (R Z7391 u83 83) u108 108),(R u15 Z759 15)⟩,⟨Z1750,Z4978,Z1750,Z1750⟩,⟨Z2541,Z5729,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z3540,Z6995,(R u65 Z237 65)⟩,⟨(R Z1102 u24 24),Z4392,Z7632,(R Z1102 u24 24)⟩,⟨(R u40 Z1927 40),Z5112,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2790,Z6031,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z447 65),Z3716,(R Z7108 u92 92),(R u65 Z447 65)⟩,⟨Z1310,Z4604,(R Z7726 u108 108),Z1310⟩,⟨(R Z2108 u42 42),(R Z5376 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2992,(R (R Z6222 u82 82) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z647 79),Z3879,(R (R Z7227 u82 82) u92 92),(R u79 Z647 79)⟩,⟨Z1508,Z4827,Z1508,Z1508⟩,⟨(R Z2345 u111 111),Z5554,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3165 127),(R Z6523 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,(R (R Z6914 u82 82) u116 116),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4254 u86 86),Z7434,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1800,Z5009,Z1800,Z1800⟩,⟨(R u49 Z2595 49),Z5763,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z273,Z3582,(R Z7024 u116 116),Z273⟩,⟨(R u88 Z1218 88),Z4450,(R Z7650 u92 92),(R u88 Z1218 88)⟩,⟨Z1943,Z5148,Z1943,Z1943⟩,⟨(R u127 Z2834 127),Z6078,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z488,Z3745,Z7127,Z488⟩,⟨Z1356,Z4688,(R Z7754 u108 108),Z1356⟩,⟨(R u106 Z2179 106),(R Z5410 u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3024 63),(R (R Z6282 u83 83) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z694,Z3994,(R Z7247 u82 82),Z694⟩,⟨Z1530,Z4870,Z1530,Z1530⟩,⟨(R u106 Z2379 106),Z5586,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3211,Z6571,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3432,(R Z6941 u108 108),Z88⟩,⟨(R Z939 u20 20),(R Z4290 u86 86),(R Z7481 u108 108),(R Z939 u20 20)⟩,⟨(R u40 Z1829 40),Z5030,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2671 u20 20),Z5794,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z309 15),Z3620,(R Z7043 u82 82),(R u15 Z309 15)⟩,⟨Z1262,Z4508,(R (R Z7678 u92 92) u108 108),Z1262⟩,⟨(R Z1974 u104 104),Z5178,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2889 88),Z6126,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z512,Z3813,Z7169,Z512⟩,⟨Z1413,Z4741,Z7792,Z1413⟩,⟨Z2215,Z5472,Z2215,Z2215⟩,⟨Z3079,(R Z6339 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z716,Z4046,(R (R Z7278 u82 82) u108 108),Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4905 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5620,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3229,(R Z6655 u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3491,(R (R Z6977 u92 92) u108 108),(R u84 (R u68 Z184 68) 84)⟩,⟨(R Z1071 u86 86),Z4334,Z7588,(R Z1071 u86 86)⟩,⟨Z1900,(R Z5079 u86 86),Z1900,Z1900⟩,⟨Z2750,Z5830,Z2750,Z2750⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z3666,Z7071,(R u88 (R u68 Z385 68) 88)⟩,⟨Z1293,Z4556,Z7696,Z1293⟩,⟨(R u40 Z2036 40),(R Z5342 u86 86),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2955 113),(R (R Z6170 u82 82) u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z577,Z3849,(R Z7196 u82 82),Z577⟩,⟨Z1482,(R Z4789 u86 86),(R (R Z7846 u108 108) u116 116),Z1482⟩,⟨(R Z2267 u48 48),Z5531,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z6455 u92 92),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z737 15),Z4092,(R (R Z7320 u83 83) u92 92),(R u15 Z737 15)⟩,⟨Z1659,(R Z4946 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z5697,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R Z6691 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3297 127),(R Z6898 u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),Z4154,(R Z7411 u92 92),(R u15 Z764 15)⟩,⟨Z1761,Z4983,Z1761,Z1761⟩,⟨(R u49 Z2545 49),Z5742,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z247,Z3555,Z6999,Z247⟩,⟨(R Z1151 u24 24),Z4410,(R Z7637 u92 92),(R Z1151 u24 24)⟩,⟨Z1931,Z5117,Z1931,Z1931⟩,⟨Z2800,(R Z6039 u83 83),Z2800,Z2800⟩⟩,⟨⟨Z455,Z3725,(R Z7114 u92 92),Z455⟩,⟨Z1324,Z4618,(R Z7730 u116 116),Z1324⟩,⟨(R u106 Z2113 106),(R Z5381 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3001 106),(R Z6227 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z658 79),Z3885,(R (R Z7232 u82 82) u92 92),(R u79 Z658 79)⟩,⟨Z1512,Z4850,Z1512,Z1512⟩,⟨Z2357,Z5560,Z2357,Z2357⟩,⟨Z3182,Z6539,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,(R (R Z6920 u83 83) u92 92),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4262 u86 86),(R Z7441 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,Z5013,Z1812,Z1812⟩,⟨(R u49 Z2609 49),Z5774,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z284,Z3593,(R (R Z7028 u108 108) u116 116),Z284⟩,⟨(R u88 Z1228 88),Z4466,(R (R Z7657 u92 92) u116 116),(R u88 Z1228 88)⟩,⟨Z1956,Z5154,Z1956,Z1956⟩,⟨(R u127 Z2846 127),Z6087,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3756,Z7135,(R u106 Z495 106)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4706,(R (R Z7760 u108 108) u116 116),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5420,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3049 127),(R Z6291 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z702,Z4006,(R (R Z7254 u82 82) u116 116),Z702⟩,⟨Z1538,Z4877,Z1538,Z1538⟩,⟨Z2383,Z5599,Z2383,Z2383⟩,⟨Z3217,(R Z6591 u116 116),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,Z6960,(R u1 Z104 1)⟩,⟨Z1025,(R Z4302 u86 86),(R Z7568 u92 92),Z1025⟩,⟨(R u68 Z1848 68),Z5042,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2706 49),Z5806,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3637,(R Z7049 u82 82),(R u79 Z335 79)⟩,⟨Z1268,Z4522,(R (R Z7682 u92 92) u116 116),Z1268⟩,⟨(R u40 Z1978 40),(R Z5314 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2914 49),Z6138,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3823,(R (R Z7173 u82 82) u83 83),(R u79 Z539 79)⟩,⟨Z1447,Z4746,Z7807,Z1447⟩,⟨(R (R Z2236 u108 108) u111 111),Z5509,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3086,Z6406,Z3086,Z3086⟩⟩,⟨⟨Z720,(R Z4058 u86 86),(R (R (R Z7284 u82 82) u108 108) u116 116),Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4911,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z5650,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3237 63),Z6667,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3498,(R Z6981 u92 92),(R u68 Z189 68)⟩,⟨Z1081,Z4350,Z7595,Z1081⟩,⟨Z1907,(R Z5085 u86 86),Z1907,Z1907⟩,⟨Z2769,Z5854,Z2769,Z2769⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z3689,(R Z7095 u92 92),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1297,Z4571,(R Z7702 u116 116),Z1297⟩,⟨(R u40 Z2043 40),(R Z5351 u86 86),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2965,(R Z6190 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z590 u4 4),Z3860,(R Z7201 u82 82),(R Z590 u4 4)⟩,⟨Z1495,(R Z4797 u86 86),Z1495,Z1495⟩,⟨Z2312,Z5537,Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R (R Z6482 u92 92) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4112,(R (R Z7333 u83 83) u92 92),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4951 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z5712,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6702 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R Z6902 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4168,(R Z7423 u92 92),(R u79 Z787 79)⟩,⟨Z1783,Z4990,Z1783,Z1783⟩,⟨(R u49 Z2549 49),Z5752,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z262,Z3563,(R Z7004 u108 108),Z262⟩,⟨(R u88 Z1159 88),Z4420,(R Z7641 u92 92),(R u88 Z1159 88)⟩,⟨(R u40 Z1935 40),Z5128,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2804 u86 86),Z6051,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z471,Z3730,Z7118,Z471⟩,⟨(R (R Z1338 u82 82) u92 92),Z4630,Z7735,(R (R Z1338 u82 82) u92 92)⟩,⟨Z2122,(R Z5387 u86 86),Z2122,Z2122⟩,⟨(R u106 Z3005 106),(R Z6235 u83 83),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z671,(R Z3911 u86 86),(R (R Z7236 u82 82) u92 92),Z671⟩,⟨Z1516,Z4859,Z1516,Z1516⟩,⟨(R (R Z2370 u42 42) u48 48),Z5565,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3196,(R Z6551 u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3393,(R Z6930 u83 83),(R u1 Z44 1)⟩,⟨(R Z886 u20 20),(R Z4270 u86 86),(R Z7448 u108 108),(R Z886 u20 20)⟩,⟨Z1817,Z5019,Z1817,Z1817⟩,⟨(R (R Z2645 u83 83) u116 116),Z5781,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩⟩,⟨⟨Z295,Z3602,Z7032,Z295⟩,⟨Z1241,Z4474,(R (R Z7662 u92 92) u108 108),Z1241⟩,⟨Z1960,Z5159,Z1960,Z1960⟩,⟨(R u127 Z2852 127),Z6095,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z499,Z3793,Z7144,Z499⟩,⟨Z1397,Z4730,(R Z7766 u116 116),Z1397⟩,⟨(R u106 Z2187 106),Z5433,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3057 127),(R Z6303 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z706,Z4012,(R Z7259 u82 82),Z706⟩,⟨(R Z1547 u86 86),Z4889,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u112 (R u106 Z2387 106) 112),Z5606,(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,⟨Z3221,(R Z6610 u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R Z6968 u116 116),(R u65 Z127 65)⟩,⟨Z1046,(R Z4312 u86 86),(R (R Z7573 u92 92) u108 108),Z1046⟩,⟨Z1885,Z5055,Z1885,Z1885⟩,⟨(R u113 Z2731 113),Z5814,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3644,(R Z7055 u83 83),(R u79 Z344 79)⟩,⟨Z1285,Z4536,(R (R Z7686 u92 92) u116 116),Z1285⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5328 u86 86),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u49 Z2927 49),(R Z6151 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3830,(R (R (R Z7183 u82 82) u83 83) u108 108),(R u79 Z550 79)⟩,⟨Z1468,(R Z4752 u86 86),(R Z7812 u116 116),Z1468⟩,⟨(R Z2241 u111 111),Z5518,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3093,(R Z6430 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z726 15),Z4070,(R Z7289 u82 82),(R u15 Z726 15)⟩,⟨(R Z1627 u24 24),Z4920,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2509 49),Z5662,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R Z6675 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3506,Z6986,(R u1 Z201 1)⟩,⟨Z1085,Z4370,Z7604,Z1085⟩,⟨Z1918,Z5093,Z1918,Z1918⟩,⟨Z2775,Z5862,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z415 1),Z3694,Z7099,(R u1 Z415 1)⟩,⟨Z1301,Z4584,Z7708,Z1301⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5363 u86 86),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z2978,(R Z6202 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z618,Z3866,(R Z7218 u82 82),Z618⟩,⟨Z1500,Z4816,Z1500,Z1500⟩,⟨Z2326,Z5542,Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z6494,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4120,(R Z7343 u83 83),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4966,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),Z5717,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),Z6710,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3273 63),Z6888,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z4136,(R Z7360 u83 83),(R u79 Z754 79)⟩,⟨(R Z1736 u42 42),Z4974,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2537 113),Z5724,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3531,Z6991,(R u65 Z227 65)⟩,⟨Z1096,Z4387,Z7629,Z1096⟩,⟨Z1924,Z5106,Z1924,Z1924⟩,⟨Z2781,Z5915,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z440 65),Z3703,Z7105,(R u65 Z440 65)⟩,⟨Z1306,Z4598,(R Z7723 u108 108),Z1306⟩,⟨(R Z2104 u42 42),(R Z5372 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2989 u42 42),(R (R Z6215 u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z634 15),Z3876,(R (R Z7224 u82 82) u116 116),(R u15 Z634 15)⟩,⟨Z1505,Z4823,Z1505,Z1505⟩,⟨(R Z2342 u111 111),Z5550,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3162 127),(R Z6514 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,(R Z6908 u82 82),(R u65 Z28 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4184,(R (R Z7431 u92 92) u116 116),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1797,Z5004,Z1797,Z1797⟩,⟨(R u113 Z2575 113),Z5759,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z270,Z3575,Z7012,Z270⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4436,(R (R Z7647 u92 92) u108 108),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z1940 40),Z5143,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2814 63),Z6063,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3741,Z7124,(R Z484 u42 42)⟩,⟨Z1344,Z4676,Z7744,Z1344⟩,⟨(R u106 Z2170 106),(R Z5405 u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3011 106),(R Z6262 u83 83),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z690,Z3980,(R Z7244 u82 82),Z690⟩,⟨Z1525,Z4866,Z1525,Z1525⟩,⟨(R u112 Z2376 112),Z5579,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3202,Z6563,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,Z6937,(R u65 Z66 65)⟩,⟨Z935,(R Z4280 u86 86),Z7477,Z935⟩,⟨(R u40 Z1823 40),Z5026,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2668,Z5790,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z302 15),Z3617,(R Z7040 u82 82),(R u15 Z302 15)⟩,⟨Z1257,Z4494,(R (R Z7673 u92 92) u108 108),Z1257⟩,⟨(R Z1971 u104 104),Z5166,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2871 40),(R Z6106 u83 83),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u106 Z504 106),Z3800,(R (R Z7164 u108 108) u116 116),(R u106 Z504 106)⟩,⟨Z1406,Z4738,(R Z7787 u108 108),Z1406⟩,⟨Z2198,Z5464,Z2198,Z2198⟩,⟨Z3071,(R Z6330 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z712,Z4030,(R (R Z7267 u82 82) u108 108),Z712⟩,⟨(R Z1552 u86 86),Z4896,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u106 Z2392 106),Z5615,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3226,Z6626,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3467,(R Z6973 u92 92),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1065,Z4326,(R Z7585 u116 116),Z1065⟩,⟨Z1896,(R Z5076 u86 86),Z1896,Z1896⟩,⟨(R u113 Z2743 113),Z5826,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3661,(R Z7067 u83 83),(R (R Z374 u4 4) u24 24)⟩,⟨Z1290,Z4550,(R Z7692 u108 108),Z1290⟩,⟨(R u40 Z2031 40),(R Z5339 u86 86),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u113 Z2947 113),Z6163,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z562,Z3845,(R Z7191 u82 82),Z562⟩,⟨Z1479,Z4762,(R Z7841 u116 116),Z1479⟩,⟨(R (R Z2263 u42 42) u48 48),Z5526,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6447,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4084,(R (R Z7295 u83 83) u92 92),(R u15 Z731 15)⟩,⟨(R u88 Z1646 88),(R Z4942 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2518 49),Z5678,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),(R Z6683 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3294 127),Z6892,(R u1 Z11 1)⟩,⟨(R u15 Z760 15),Z4146,(R (R Z7395 u83 83) u116 116),(R u15 Z760 15)⟩,⟨(R u106 Z1752 106),Z4980,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2542 49),Z5730,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3542,(R Z6996 u108 108),(R u65 Z238 65)⟩,⟨Z1129,Z4400,(R Z7633 u92 92),Z1129⟩,⟨(R u40 Z1928 40),Z5113,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2791,(R Z6034 u82 82),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z449 65),Z3718,(R Z7109 u92 92),(R u65 Z449 65)⟩,⟨Z1311,Z4610,(R Z7727 u116 116),Z1311⟩,⟨Z2109,(R Z5377 u86 86),Z2109,Z2109⟩,⟨(R u106 Z2994 106),(R (R Z6223 u82 82) u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z648 79),Z3880,(R (R Z7228 u82 82) u92 92),(R u79 Z648 79)⟩,⟨Z1509,Z4828,Z1509,Z1509⟩,⟨(R Z2347 u111 111),Z5556,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3166 127),Z6530,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,(R Z6915 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4258 u86 86),Z7436,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,Z5010,Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z5765,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z275,Z3585,Z7025,Z275⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4458,(R Z7651 u92 92),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1944,Z5149,Z1944,Z1944⟩,⟨(R u127 Z2837 127),Z6079,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3746,Z7128,(R u106 Z489 106)⟩,⟨Z1361,Z4692,(R Z7756 u116 116),Z1361⟩,⟨(R u106 Z2180 106),(R Z5415 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3025 63),(R Z6286 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z695,Z3996,(R Z7248 u82 82),Z695⟩,⟨Z1532,Z4871,Z1532,Z1532⟩,⟨(R u106 Z2380 106),Z5587,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3212,Z6579,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,(R Z6943 u116 116),(R u1 Z100 1)⟩,⟨(R Z940 u20 20),(R Z4292 u86 86),(R Z7486 u116 116),(R Z940 u20 20)⟩,⟨(R u40 Z1830 40),Z5031,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2672 u20 20),Z5802,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u15 Z314 15),Z3632,(R Z7044 u82 82),(R u15 Z314 15)⟩,⟨Z1264,Z4510,(R (R (R Z7679 u92 92) u108 108) u116 116),Z1264⟩,⟨Z1975,Z5181,Z1975,Z1975⟩,⟨(R u88 Z2900 88),Z6130,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z518 15),Z3814,(R Z7170 u116 116),(R u15 Z518 15)⟩,⟨(R Z1416 u20 20),Z4742,(R Z7795 u116 116),(R Z1416 u20 20)⟩,⟨Z2229,Z5479,Z2229,Z2229⟩,⟨Z3080,Z6343,Z3080,Z3080⟩⟩,⟨⟨Z717,Z4048,(R (R Z7280 u82 82) u116 116),Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4907,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5623,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),Z6659,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3493,(R Z6978 u92 92),(R u68 Z185 68)⟩,⟨(R Z1072 u86 86),Z4338,Z7589,(R Z1072 u86 86)⟩,⟨Z1901,(R Z5080 u86 86),Z1901,Z1901⟩,⟨Z2753,Z5831,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z390 68),Z3668,Z7072,(R u68 Z390 68)⟩,⟨Z1294,Z4559,Z7697,Z1294⟩,⟨(R u40 Z2037 40),(R Z5343 u86 86),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2956 113),(R Z6174 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z581,Z3854,(R (R Z7197 u82 82) u108 108),Z581⟩,⟨Z1483,(R Z4790 u86 86),(R (R Z7847 u108 108) u116 116),Z1483⟩,⟨(R (R Z2268 u42 42) u48 48),Z5532,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3124,(R Z6470 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z738 15),Z4098,(R Z7321 u83 83),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4947 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),Z5708,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6695,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u112 Z3298 112) 127),Z6899,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4156,Z7412,(R u15 Z766 15)⟩,⟨Z1765,Z4986,Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z5746,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z250,Z3559,Z7000,Z250⟩,⟨(R Z1153 u24 24),Z4412,(R (R Z7638 u92 92) u108 108),(R Z1153 u24 24)⟩,⟨Z1932,Z5118,Z1932,Z1932⟩,⟨(R Z2801 u86 86),Z6042,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z459,Z3726,(R (R Z7115 u92 92) u116 116),Z459⟩,⟨Z1333,Z4620,(R Z7731 u116 116),Z1333⟩,⟨(R u106 Z2115 106),(R Z5382 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3002,(R Z6230 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z659 79),Z3886,(R (R (R Z7233 u82 82) u92 92) u108 108),(R u79 Z659 79)⟩,⟨Z1513,Z4851,Z1513,Z1513⟩,⟨Z2358,Z5561,Z2358,Z2358⟩,⟨Z3188,Z6546,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R Z6921 u83 83),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4263 u86 86),Z7442,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,Z5015,Z1813,Z1813⟩,⟨(R u49 Z2610 49),Z5776,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z288,Z3594,(R Z7029 u108 108),Z288⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4468,(R Z7658 u92 92),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1957,Z5155,Z1957,Z1957⟩,⟨(R u127 Z2847 127),(R Z6090 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z496,Z3763,Z7136,Z496⟩,⟨(R Z1390 u92 92),Z4708,(R Z7761 u108 108),(R Z1390 u92 92)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5429,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3050 127),Z6298,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z703,Z4008,(R Z7255 u82 82),Z703⟩,⟨Z1539,Z4878,Z1539,Z1539⟩,⟨Z2384,Z5600,Z2384,Z2384⟩,⟨Z3218,Z6595,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3452,Z6961,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1027,(R Z4306 u86 86),(R Z7569 u92 92),Z1027⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5046,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2707 49),Z5808,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3639,(R (R Z7050 u82 82) u116 116),(R u79 Z340 79)⟩,⟨Z1273,Z4524,(R Z7683 u92 92),Z1273⟩,⟨(R u40 Z1980 40),(R Z5315 u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2917 49),Z6139,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3826,(R (R Z7175 u82 82) u83 83),(R u79 Z543 79)⟩,⟨Z1452,Z4748,(R Z7808 u108 108),Z1452⟩,⟨(R (R Z2237 u108 108) u111 111),Z5510,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3087,Z6410,Z3087,Z3087⟩⟩,⟨⟨Z721,(R Z4060 u86 86),(R (R Z7285 u82 82) u108 108),Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4912,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5652,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3238 63),Z6670,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z194,Z3500,Z6982,Z194⟩,⟨Z1082,Z4358,Z7596,Z1082⟩,⟨Z1911,(R Z5086 u86 86),Z1911,Z1911⟩,⟨Z2771,Z5855,Z2771,Z2771⟩⟩,⟨⟨Z406,Z3690,Z7096,Z406⟩,⟨Z1298,Z4572,Z7703,Z1298⟩,⟨(R u40 Z2046 40),(R Z5352 u86 86),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2966,(R Z6194 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u68 Z593 68),Z3861,(R (R Z7215 u82 82) u92 92),(R u68 Z593 68)⟩,⟨Z1496,(R Z4798 u86 86),Z1496,Z1496⟩,⟨Z2314,Z5539,Z2314,Z2314⟩,⟨(R u63 Z3128 63),(R Z6487 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4114,(R (R (R Z7338 u83 83) u92 92) u108 108),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4955,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),Z5714,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z6703 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R Z6904 u82 82),(R u65 Z24 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4170,(R Z7424 u92 92),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1786,Z4992,Z1786,Z1786⟩,⟨(R u49 Z2550 49),Z5753,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z263,Z3564,Z7007,Z263⟩,⟨Z1171,Z4422,(R Z7642 u92 92),Z1171⟩,⟨(R u40 Z1936 40),Z5129,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2805 u86 86),(R Z6054 u92 92),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z480,Z3732,Z7119,Z480⟩,⟨(R Z1339 u82 82),Z4638,(R Z7736 u108 108),(R Z1339 u82 82)⟩,⟨Z2135,(R Z5388 u86 86),Z2135,Z2135⟩,⟨Z3006,(R Z6242 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z682,Z3915,(R (R Z7237 u82 82) u92 92),Z682⟩,⟨Z1517,Z4860,Z1517,Z1517⟩,⟨(R (R Z2371 u42 42) u48 48),Z5572,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨Z3197,Z6555,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,Z6933,(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R Z4272 u86 86),(R Z7450 u116 116),(R Z887 u20 20)⟩,⟨Z1818,Z5020,Z1818,Z1818⟩,⟨Z2652,Z5782,Z2652,Z2652⟩⟩,⟨⟨(R Z296 u86 86),Z3613,(R Z7034 u116 116),(R Z296 u86 86)⟩,⟨Z1242,Z4478,(R Z7663 u92 92),Z1242⟩,⟨Z1967,Z5160,Z1967,Z1967⟩,⟨Z2859,Z6098,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z500 106),Z3794,(R Z7149 u116 116),(R u106 Z500 106)⟩,⟨Z1398,Z4732,(R Z7767 u116 116),Z1398⟩,⟨(R (R u106 Z2188 106) u108 108),Z5434,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3061 127),Z6307,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z708,Z4014,(R (R Z7260 u82 82) u108 108),Z708⟩,⟨(R Z1548 u86 86),Z4891,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u112 Z2388 112),Z5607,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3222,(R Z6611 u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,Z6969,(R u65 Z129 65)⟩,⟨Z1048,Z4314,(R (R Z7575 u92 92) u116 116),Z1048⟩,⟨Z1886,Z5056,Z1886,Z1886⟩,⟨(R u113 Z2732 113),Z5815,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3645,(R (R Z7056 u83 83) u92 92),(R u79 Z346 79)⟩,⟨Z1286,Z4542,(R Z7687 u92 92),Z1286⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5329 u86 86),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u49 Z2932 49),Z6154,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3831,(R (R (R Z7185 u82 82) u83 83) u116 116),(R u79 Z551 79)⟩,⟨Z1469,Z4754,Z7813,Z1469⟩,⟨Z2250,Z5519,Z2250,Z2250⟩,⟨Z3094,Z6434,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z727 15),Z4072,(R (R Z7290 u82 82) u116 116),(R u15 Z727 15)⟩,⟨(R Z1628 u24 24),(R Z4938 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2510 49),Z5663,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),(R (R Z6677 u108 108) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3517,(R Z6987 u108 108),(R u1 Z213 1)⟩,⟨Z1086,Z4374,Z7611,Z1086⟩,⟨Z1919,Z5102,Z1919,Z1919⟩,⟨Z2776,Z5866,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z420 1),Z3696,Z7101,(R u1 Z420 1)⟩,⟨Z1302,Z4585,(R Z7709 u116 116),Z1302⟩,⟨(R u40 Z2053 40),(R Z5364 u86 86),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2980,(R Z6203 u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z621 15),Z3868,(R Z7219 u82 82),(R u15 Z621 15)⟩,⟨Z1501,Z4817,Z1501,Z1501⟩,⟨Z2327,Z5543,Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z6495,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4126 u86 86),(R Z7344 u83 83),(R u79 Z748 79)⟩,⟨Z1712,Z4968,Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z5719,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),Z6711,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3291 127),(R Z6889 u92 92),(R u1 Z6 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4138,(R Z7361 u83 83),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1737 u42 42),Z4976,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2538 113),Z5726,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,Z6992,(R u65 Z232 65)⟩,⟨(R Z1098 u24 24),Z4388,(R Z7630 u116 116),(R Z1098 u24 24)⟩,⟨(R u40 Z1925 40),Z5107,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2782,(R Z5935 u108 108),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z441 65),Z3704,Z7106,(R u65 Z441 65)⟩,⟨Z1307,Z4600,(R (R Z7724 u108 108) u116 116),Z1307⟩,⟨(R Z2105 u42 42),(R Z5373 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2990 u42 42),(R Z6218 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z645 79),Z3877,(R Z7225 u82 82),(R u79 Z645 79)⟩,⟨Z1506,Z4824,Z1506,Z1506⟩,⟨(R Z2343 u111 111),Z5551,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3163 127),(R Z6515 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,(R Z6911 u82 82),(R u65 Z29 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4186,(R Z7432 u92 92),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1798,Z5006,Z1798,Z1798⟩,⟨(R (R Z2593 u82 82) u116 116),Z5760,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z271,Z3578,(R Z7013 u116 116),Z271⟩,⟨(R u88 Z1216 88),Z4438,(R Z7648 u92 92),(R u88 Z1216 88)⟩,⟨Z1941,Z5146,Z1941,Z1941⟩,⟨(R u63 Z2815 63),Z6067,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z485 u42 42),Z3742,(R Z7125 u116 116),(R Z485 u42 42)⟩,⟨Z1349,Z4682,(R Z7745 u116 116),Z1349⟩,⟨(R u106 Z2171 106),(R Z5406 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3013,(R Z6270 u83 83),Z3013,Z3013⟩⟩,⟨⟨Z691,(R Z3986 u86 86),(R (R Z7245 u82 82) u116 116),Z691⟩,⟨Z1527,Z4867,Z1527,Z1527⟩,⟨(R u112 Z2377 112),Z5584,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3203,Z6566,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3418,Z6938,(R u65 Z68 65)⟩,⟨Z936,(R Z4282 u86 86),Z7478,Z936⟩,⟨(R u40 Z1824 40),Z5027,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2669 u20 20),Z5791,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u15 Z305 15),Z3618,(R (R Z7041 u82 82) u92 92),(R u15 Z305 15)⟩,⟨Z1259,Z4502,(R (R Z7675 u92 92) u116 116),Z1259⟩,⟨(R Z1972 u104 104),Z5167,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2876 40),Z6110,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u106 Z505 106),Z3810,(R Z7165 u108 108),(R u106 Z505 106)⟩,⟨Z1407,Z4739,(R (R Z7788 u108 108) u116 116),Z1407⟩,⟨Z2212,Z5470,Z2212,Z2212⟩,⟨Z3074,(R Z6331 u108 108),Z3074,Z3074⟩⟩,⟨⟨Z714,Z4038,(R (R Z7269 u82 82) u116 116),Z714⟩,⟨Z1553,Z4901,Z1553,Z1553⟩,⟨(R u106 Z2393 106),Z5616,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3227,Z6627,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3488,(R Z6974 u92 92),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1069,Z4328,Z7586,Z1069⟩,⟨Z1897,(R Z5077 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z5827,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u68 Z380 68),Z3663,Z7069,(R u68 Z380 68)⟩,⟨Z1291,Z4552,(R Z7694 u116 116),Z1291⟩,⟨(R u40 Z2033 40),(R Z5340 u86 86),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2952 113),Z6166,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z565,Z3847,(R Z7192 u82 82),Z565⟩,⟨Z1480,(R Z4785 u86 86),Z7842,Z1480⟩,⟨(R (R Z2264 u42 42) u48 48),Z5529,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z6450 u92 92),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z732 15),Z4086,(R Z7296 u83 83),(R u15 Z732 15)⟩,⟨(R u88 Z1647 88),(R Z4943 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2521 49),Z5693,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3250 127),(R Z6686 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3295 127),Z6895,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4148,(R (R Z7396 u83 83) u116 116),(R u15 Z761 15)⟩,⟨(R u106 Z1755 106),Z4981,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2543 49),Z5738,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3543,Z6997,(R u65 Z239 65)⟩,⟨Z1141,Z4402,(R Z7634 u92 92),Z1141⟩,⟨Z1929,Z5114,Z1929,Z1929⟩,⟨Z2793,(R Z6035 u82 82),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z450 65),Z3719,(R Z7110 u92 92),(R u65 Z450 65)⟩,⟨Z1320,Z4612,Z7728,Z1320⟩,⟨(R u106 Z2110 106),(R Z5379 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2995,(R Z6225 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z656 79),Z3881,(R (R Z7229 u82 82) u92 92),(R u79 Z656 79)⟩,⟨Z1510,Z4836,Z1510,Z1510⟩,⟨Z2348,Z5557,Z2348,Z2348⟩,⟨Z3175,Z6531,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R Z6916 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4259 u86 86),(R Z7439 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,Z5011,Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z5766,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z277,Z3589,Z7026,Z277⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4462,(R Z7652 u92 92),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z1949,Z5151,Z1949,Z1949⟩,⟨(R u127 Z2840 127),(R Z6082 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z491,Z3747,(R Z7132 u108 108),Z491⟩,⟨Z1364,Z4698,Z7758,Z1364⟩,⟨(R u106 Z2181 106),(R Z5416 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3037 63),(R Z6287 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z696,Z3998,(R Z7251 u82 82),Z696⟩,⟨Z1533,Z4873,Z1533,Z1533⟩,⟨(R u106 Z2381 106),Z5596,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3214,(R Z6583 u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,Z6944,(R u1 Z101 1)⟩,⟨(R Z941 u20 20),(R Z4294 u86 86),Z7488,(R Z941 u20 20)⟩,⟨Z1832,Z5033,Z1832,Z1832⟩,⟨(R Z2673 u20 20),Z5804,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z317 15),Z3633,(R Z7047 u82 82),(R u15 Z317 15)⟩,⟨Z1265,Z4518,(R (R Z7680 u92 92) u108 108),Z1265⟩,⟨(R Z1976 u104 104),Z5192,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6131,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z3816,(R Z7171 u116 116),(R u15 Z519 15)⟩,⟨(R Z1418 u20 20),Z4743,Z7796,(R Z1418 u20 20)⟩,⟨Z2230,Z5486,Z2230,Z2230⟩,⟨Z3084,Z6346,Z3084,Z3084⟩⟩,⟨⟨Z718,Z4050,(R Z7282 u82 82),Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4908,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5630,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6662 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3495,(R (R Z6979 u92 92) u116 116),(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1074 u86 86),Z4346,Z7591,(R Z1074 u86 86)⟩,⟨Z1905,(R Z5082 u86 86),Z1905,Z1905⟩,⟨Z2767,Z5835,Z2767,Z2767⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z3670,Z7080,(R u88 (R u68 Z391 68) 88)⟩,⟨Z1295,Z4560,(R Z7700 u108 108),Z1295⟩,⟨(R u40 Z2040 40),(R Z5349 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),(R Z6182 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z586 u4 4),Z3858,(R (R Z7199 u82 82) u116 116),(R Z586 u4 4)⟩,⟨Z1490,(R Z4791 u86 86),(R Z7848 u108 108),Z1490⟩,⟨Z2295,Z5533,Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R (R Z6474 u92 92) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4100,(R Z7331 u83 83),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4949 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z5709,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),Z6698,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3299 127),Z6900,(R u65 Z21 65)⟩,⟨(R u79 Z785 79),Z4158,Z7421,(R u79 Z785 79)⟩,⟨Z1770,Z4988,Z1770,Z1770⟩,⟨(R u49 Z2547 49),Z5750,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z259,Z3560,Z7001,Z259⟩,⟨(R Z1154 u24 24),Z4418,(R Z7639 u92 92),(R Z1154 u24 24)⟩,⟨Z1933,Z5125,Z1933,Z1933⟩,⟨(R Z2802 u86 86),Z6043,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z460,Z3727,(R Z7116 u92 92),Z460⟩,⟨(R (R Z1335 u82 82) u92 92),Z4626,Z7732,(R (R Z1335 u82 82) u92 92)⟩,⟨(R u106 Z2116 106),(R Z5384 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3003 106),(R Z6231 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z660 79),Z3895,(R (R Z7234 u82 82) u92 92),(R u79 Z660 79)⟩,⟨Z1514,Z4856,Z1514,Z1514⟩,⟨Z2368,Z5563,Z2368,Z2368⟩,⟨Z3194,Z6547,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R Z6922 u83 83),(R u1 Z42 1)⟩,⟨Z881,(R Z4266 u86 86),Z7444,Z881⟩,⟨Z1814,Z5016,Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z5778,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z291,Z3595,(R Z7030 u108 108),Z291⟩,⟨Z1235,Z4470,(R Z7659 u92 92),Z1235⟩,⟨Z1958,Z5156,Z1958,Z1958⟩,⟨(R u127 Z2849 127),(R Z6091 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z497,Z3765,(R Z7140 u108 108),Z497⟩,⟨(R (R Z1392 u83 83) u92 92),Z4722,(R Z7762 u108 108),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5430,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3051 127),Z6299,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z704,Z4009,(R Z7256 u82 82),Z704⟩,⟨Z1542,Z4880,Z1542,Z1542⟩,⟨(R u112 (R u106 Z2385 106) 112),Z5603,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3219,Z6599,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3455,Z6962,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1032,(R Z4308 u86 86),(R Z7570 u92 92),Z1032⟩,⟨Z1871,Z5049,Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z5809,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3641,(R Z7051 u82 82),(R u79 Z341 79)⟩,⟨Z1282,Z4532,(R Z7684 u92 92),Z1282⟩,⟨Z2015,(R Z5316 u86 86),Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6147,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3828,(R (R (R Z7176 u82 82) u83 83) u92 92),(R u79 Z544 79)⟩,⟨Z1464,Z4749,(R (R Z7809 u108 108) u116 116),Z1464⟩,⟨(R (R Z2238 u108 108) u111 111),Z5511,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3091,Z6415,Z3091,Z3091⟩⟩,⟨⟨Z722,Z4062,(R (R Z7286 u82 82) u108 108),Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4915,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z5653,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3239 63),Z6671,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3503,Z6983,(R u1 Z199 1)⟩,⟨Z1083,Z4362,Z7597,Z1083⟩,⟨Z1912,(R Z5087 u86 86),Z1912,Z1912⟩,⟨Z2773,Z5856,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),Z3691,Z7097,(R u1 Z408 1)⟩,⟨Z1299,Z4578,Z7706,Z1299⟩,⟨(R u40 Z2049 40),(R Z5353 u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2972,(R Z6195 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u68 Z602 68),Z3863,(R Z7216 u82 82),(R u68 Z602 68)⟩,⟨Z1497,Z4813,Z1497,Z1497⟩,⟨Z2318,Z5540,Z2318,Z2318⟩,⟨(R u63 Z3136 63),(R Z6490 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4116,(R (R (R Z7340 u83 83) u92 92) u116 116),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z5715,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6706 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R (R Z6905 u82 82) u92 92),(R u65 Z25 65)⟩,⟨(R u79 Z789 79),Z4178,(R Z7425 u92 92),(R u79 Z789 79)⟩,⟨Z1788,Z4993,Z1788,Z1788⟩,⟨(R u49 Z2551 49),Z5755,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z264,Z3566,Z7008,Z264⟩,⟨(R Z1181 u83 83),Z4426,(R Z7643 u92 92),(R Z1181 u83 83)⟩,⟨(R u40 Z1937 40),Z5137,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2806,Z6058,Z2806,Z2806⟩⟩,⟨⟨(R Z481 u42 42),Z3733,Z7120,(R Z481 u42 42)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4642,(R Z7738 u116 116),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u106 Z2167 106),(R Z5389 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3007 106),(R (R Z6246 u83 83) u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z686,Z3974,(R Z7238 u82 82),Z686⟩,⟨Z1518,Z4862,Z1518,Z1518⟩,⟨(R Z2372 u48 48),Z5574,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3199,(R Z6558 u116 116),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3395,(R Z6934 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z888 u20 20),(R Z4274 u86 86),Z7451,(R Z888 u20 20)⟩,⟨(R u40 Z1819 40),Z5021,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2655,Z5786,Z2655,Z2655⟩⟩,⟨⟨(R Z297 u86 86),Z3614,(R Z7035 u116 116),(R Z297 u86 86)⟩,⟨Z1247,Z4482,(R (R Z7664 u92 92) u116 116),Z1247⟩,⟨Z1968,Z5162,Z1968,Z1968⟩,⟨Z2860,Z6099,Z2860,Z2860⟩⟩,⟨⟨(R u106 Z501 106),Z3795,Z7151,(R u106 Z501 106)⟩,⟨Z1400,Z4733,Z7768,Z1400⟩,⟨Z2189,Z5454,Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6310,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z709,Z4018,(R Z7263 u82 82),Z709⟩,⟨Z1549,Z4892,Z1549,Z1549⟩,⟨(R u112 Z2389 112),Z5608,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3223,Z6615,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3462,Z6970,(R u84 (R u68 Z173 68) 84)⟩,⟨Z1049,Z4316,(R Z7576 u92 92),Z1049⟩,⟨Z1892,(R Z5073 u86 86),Z1892,Z1892⟩,⟨(R u113 Z2733 113),Z5816,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z349,Z3647,(R Z7057 u83 83),Z349⟩,⟨Z1287,Z4544,Z7688,Z1287⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5330 u86 86),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2940 113),(R Z6158 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3832,(R (R Z7186 u82 82) u83 83),(R u79 Z555 79)⟩,⟨Z1470,Z4757,(R Z7816 u116 116),Z1470⟩,⟨Z2251,Z5520,Z2251,Z2251⟩,⟨Z3096,(R Z6439 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z728 15),Z4074,(R (R Z7291 u82 82) u116 116),(R u15 Z728 15)⟩,⟨Z1629,(R Z4939 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2511 49),Z5669,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R (R Z6678 u108 108) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3524,Z6988,(R u65 Z221 65)⟩,⟨Z1093,Z4378,Z7622,Z1093⟩,⟨Z1920,Z5103,Z1920,Z1920⟩,⟨Z2777,Z5872,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z426 1),Z3697,(R Z7102 u108 108),(R u1 Z426 1)⟩,⟨Z1303,Z4587,Z7710,Z1303⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z5365 u86 86),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z2983,(R Z6210 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z622 15),Z3873,(R Z7221 u82 82),(R u15 Z622 15)⟩,⟨Z1502,Z4818,Z1502,Z1502⟩,⟨Z2329,Z5546,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6499,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4128 u86 86),(R Z7351 u83 83),(R u79 Z749 79)⟩,⟨(R Z1733 u42 42),Z4969,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2534 113),Z5720,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z6884 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38742 ok38742)
