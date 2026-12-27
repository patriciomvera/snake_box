import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s19749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134999473395925008) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 1135009369001033786) (lf 1433647) (lf 1433647)) (node (lf 12987084341976450695200) (lf 972854491231715340) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359031)) (node (node (lf 9597722763) (lf 954855490180153368) (lf 9597722763) (lf 9597722763)) (node (lf 137451705688234) (lf 122604673712136) (lf 137451705688234) (lf 137451705688234)) (node (lf 7181262891) (lf 129749620244500) (lf 7181262891) (lf 7181262891)) (lf 3342701)) (node (node (lf 10330573015638421454856) (lf 954865386053386268) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1663051) (lf 1062954526560845862) (lf 1663051) (lf 1663051)) (node (lf 16577880279) (lf 882798993238163498) (lf 16577880279) (lf 16577880279)) (lf 116561320017944)) (node (node (lf 12953329817) (lf 116559507750952) (lf 12953329817) (lf 12953329817)) (node (lf 103367511432038939215151126) (lf 122608835002438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1958111) (lf 8707773037675025088580) (lf 1958111) (lf 1958111)) (lf 116561320296506))) (node (node (node (lf 1597579) (lf 95665028186128) (lf 1597579) (lf 1597579)) (node (lf 7583686697) (lf 1135012667536048192) (lf 7583686697) (lf 7583686697)) (node (lf 1990891) (lf 990868890009878540) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 11611119757) (lf 9150368770466037219352) (lf 11611119757) (lf 11611119757)) (node (lf 1581247) (lf 122604674252808) (lf 1581247) (lf 1581247)) (node (lf 15906726061) (lf 909835981346619412) (lf 15906726061) (lf 15906726061)) (lf 3506553)) (node (node (lf 14698111115) (lf 1135023664799907868) (lf 14698111115) (lf 14698111115)) (node (lf 14832722061) (lf 122608834625586) (lf 14832722061) (lf 14832722061)) (node (lf 16712016089) (lf 1062957271447273522) (lf 16712016089) (lf 16712016089)) (lf 1135014318951071772)) (node (node (lf 88859811120682653817520134) (lf 7084369473998944649260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 136903762043093) (lf 127556167565416) (lf 136903762043093) (lf 136903762043093)) (node (lf 3187075) (lf 8560262138778398425162) (lf 3187075) (lf 3187075)) (lf 136353670520952))) (node (node (node (lf 2617319431) (lf 105560632983568) (lf 2617319431) (lf 2617319431)) (node (lf 11289920815357025861650) (lf 138552693194848) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7449944167) (lf 8707745985290935238668) (lf 7449944167) (lf 7449944167)) (lf 3539287)) (node (node (lf 3422724115) (lf 963853889584152600) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 122604942688268) (lf 1613893) (lf 1613893)) (node (lf 62129856946281) (lf 1062977062656868372) (lf 62129856946281) (lf 62129856946281)) (lf 107212584542232)) (node (node (lf 120957017759898) (lf 7895981175048344272936) (lf 120957017759898) (lf 120957017759898)) (node (lf 1728595) (lf 120952655151164) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 909834881834975292) (lf 16846119099) (lf 16846119099)) (lf 1116999921246863400)) (node (node (lf 11342766217) (lf 116559776186412) (lf 11342766217) (lf 11342766217)) (node (lf 120410684874907) (lf 8117333079141820743688) (lf 120410684874907) (lf 120410684874907)) (lf 3227925) (lf 702645106632753168))) (node (node (node (lf 13745036271621) (lf 138546787385360) (lf 13745036271621) (lf 13745036271621)) (node (lf 1384601) (lf 14965792828) (lf 1384601) (lf 1384601)) (node (lf 66528037642341) (lf 91263491948564) (lf 66528037642341) (lf 66528037642341)) (lf 3514795)) (node (node (lf 3691192343) (lf 7084306414808068325404) (lf 3691192343) (lf 3691192343)) (node (lf 1630405) (lf 12818743316) (lf 1630405) (lf 1630405)) (node (lf 137455464243410) (lf 7969903258232626429990) (lf 137455464243410) (lf 137455464243410)) (lf 13086867472)) (node (node (lf 1826967) (lf 7084387486198430908456) (lf 1826967) (lf 1826967)) (node (lf 8929188018558074372242) (lf 1044957722250641476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140754468831452) (lf 990910671452045372) (lf 140754468831452) (lf 140754468831452)) (lf 107214061289518)) (node (node (lf 1053944578930204810) (lf 95665028595758) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14832853149) (lf 8560172030501967134728) (lf 14832853149) (lf 14832853149)) (lf 3522847) (lf 981870486713761808)))) (node (node (node (node (lf 90119) (lf 864785690750451728) (lf 90119) (lf 90119)) (node (lf 96218744414351) (lf 963875879145553984) (lf 96218744414351) (lf 96218744414351)) (node (lf 876647) (lf 76973598736396) (lf 876647) (lf 876647)) (lf 3359035)) (node (node (lf 13624369291) (lf 756688307798474776) (lf 13624369291) (lf 13624369291)) (node (lf 68723839311931) (lf 1004410478170505224) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250155) (lf 111055640952852) (lf 16846250155) (lf 16846250155)) (lf 3457393)) (node (node (lf 972865490711134344) (lf 9297996768450533867548) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12175256455500754599946) (lf 882810541734133802) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577650871) (lf 1062942978333311018) (lf 16577650871) (lf 16577650871)) (lf 107212585173016)) (node (node (lf 417827) (lf 963862686750916648) (lf 417827) (lf 417827)) (node (lf 9076798002144061571270) (lf 122609103437898) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658067569) (lf 8707836088069808390212) (lf 8658067569) (lf 8658067569)) (lf 1135014320964337722))) (node (node (node (lf 4630585349) (lf 116560446799888) (lf 4630585349) (lf 4630585349)) (node (lf 4362444841) (lf 117655261069390) (lf 4362444841) (lf 4362444841)) (node (lf 1876069) (lf 891789696731414540) (lf 1876069) (lf 1876069)) (lf 3260741)) (node (node (lf 5301739535) (lf 7896071238244798824472) (lf 5301739535) (lf 5301739535)) (node (lf 1581121) (lf 1004393985764278284) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 990902974870536212) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 15944730714125) (lf 85769423945756) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613965) (lf 127556167467058) (lf 1613965) (lf 1613965)) (node (lf 8389615675) (lf 111058459639858) (lf 8389615675) (lf 8389615675)) (lf 878297596123529256)) (node (node (lf 1035927981531660455) (lf 9150404810258172526636) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16711885013) (lf 630578718649188360) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 1044946172009840714) (lf 3293443) (lf 3293443)) (lf 117660831318102))) (node (node (node (lf 4764917767) (lf 6443089936) (lf 4764917767) (lf 4764917767)) (node (lf 12282290327) (lf 981902372954128470) (lf 12282290327) (lf 12282290327)) (node (lf 6912794663) (lf 8117477196528920117260) (lf 6912794663) (lf 6912794663)) (lf 3440987)) (node (node (lf 14161207443) (lf 981868288093667352) (lf 14161207443) (lf 14161207443)) (node (lf 1459221259480481796) (lf 14965686292) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8657969261) (lf 1062940778772709414) (lf 8657969261) (lf 8657969261)) (lf 138551552344099)) (node (node (lf 86441664369572614215221262) (lf 9150359772062875484200) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12470404365078690807826) (lf 127550328922172) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926889492573) (lf 1062957271447273532) (lf 70926889492573) (lf 70926889492573)) (lf 878304193461829676)) (node (node (lf 1400875) (lf 94565516967980) (lf 1400875) (lf 1400875)) (node (lf 9224371956382669815962) (lf 1062924286098292744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375385) (lf 864774695634010128))) (node (node (node (lf 9740061028098481635332) (lf 6198808653873847435288) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16711688361) (lf 122610042732607) (lf 16711688361) (lf 16711688361)) (node (lf 13282160193960349040680) (lf 93461844148244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260771)) (node (node (lf 5838659591) (lf 756690506821730332) (lf 5838659591) (lf 5838659591)) (node (lf 1908935) (lf 105014500933670) (lf 1908935) (lf 1908935)) (node (lf 13724936103172250681444) (lf 972868786762481702) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 13087014928)) (node (node (lf 2214830105) (lf 9297996775047603634216) (lf 2214830105) (lf 2214830105)) (node (lf 121510330785989) (lf 122608700784708) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105595) (lf 1044956066809086012) (lf 2105595) (lf 2105595)) (lf 107214061568046)) (node (node (lf 3020251149) (lf 864791191529979958) (lf 3020251149) (lf 3020251149)) (node (lf 1135028616763703452) (lf 909801899304763400) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3309863) (lf 1134992876326060048)))) (node (node (node (node (lf 1106053) (lf 94564442800144) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 116561118363712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 106994141370981130044981282) (lf 8560036924712169029644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875)) (node (node (lf 15944059559941) (lf 954857689203441688) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723839311917) (lf 1004418174752014344) (lf 68723839311917) (lf 68723839311917)) (node (lf 68727060930667) (lf 129749620326420) (lf 68727060930667) (lf 68727060930667)) (lf 3228021)) (node (node (lf 3959644171) (lf 864776897878818844) (lf 3959644171) (lf 3959644171)) (node (lf 1663173) (lf 1004423674591936554) (lf 1663173) (lf 1663173)) (node (lf 70926621122665) (lf 127550328635442) (lf 70926621122665) (lf 70926621122665)) (lf 878301993364799516)) (node (node (lf 1417349) (lf 1116985074618466344) (lf 1417349) (lf 1417349)) (node (lf 9076798001593970114710) (lf 1004423677678944344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034785) (lf 990899677946413124) (lf 8658034785) (lf 8658034785)) (lf 13087014990))) (node (node (node (lf 9463472261) (lf 864793387331960848) (lf 9463472261) (lf 9463472261)) (node (lf 7583834157) (lf 117661972168790) (lf 7583834157) (lf 7583834157)) (node (lf 7852630117) (lf 1044912086343712780) (lf 7852630117) (lf 7852630117)) (lf 3293511)) (node (node (lf 11745222795) (lf 963853888912998424) (lf 11745222795) (lf 11745222795)) (node (lf 565315) (lf 1004410478438940684) (lf 565315) (lf 565315)) (node (lf 7449960527) (lf 972892974139195412) (lf 7449960527) (lf 7449960527)) (lf 3506557)) (node (node (lf 33537050976269) (lf 1134992876326748188) (lf 33537050976269) (lf 33537050976269)) (node (lf 15906611397) (lf 14966226994) (lf 15906611397) (lf 15906611397)) (node (lf 16980599027) (lf 1062968266563715122) (lf 16980599027) (lf 16980599027)) (lf 107213658636328)) (node (node (lf 1384489) (lf 954868685662060588) (lf 1384489) (lf 1384489)) (node (lf 1794139) (lf 630578722407284744) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 8707908156658962727000) (lf 3293449) (lf 3293449)) (lf 1117012567442522202))) (node (node (node (lf 11208302727) (lf 14227996688) (lf 11208302727) (lf 11208302727)) (node (lf 1499289) (lf 1135024762163822678) (lf 1499289) (lf 1499289)) (node (lf 15638257831) (lf 8707836057283482812428) (lf 15638257831) (lf 15638257831)) (lf 3277149)) (node (node (lf 15944596496389) (lf 1116976278525444120) (lf 15944596496389) (lf 15944596496389)) (node (lf 56630687948871) (lf 122608834625556) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852679251) (lf 972868784883204134) (lf 7852679251) (lf 7852679251)) (lf 94562496643088)) (node (node (lf 1564833) (lf 954858789788827688) (lf 1564833) (lf 1564833)) (node (lf 133605092925651) (lf 129757338239036) (lf 133605092925651) (lf 133605092925651)) (node (lf 68726792364093) (lf 1062958370958917692) (lf 68726792364093) (lf 68726792364093)) (lf 981891932693938220)) (node (node (lf 102816082665643) (lf 819750797209681966) (lf 102816082665643) (lf 102816082665643)) (node (lf 68725718605853) (lf 972852292208787464) (lf 68725718605853) (lf 68725718605853)) (lf 3375389) (lf 83570400100368))) (node (node (node (lf 756688309476966532) (lf 8043483061248158040088) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33539064487979) (lf 1004379691844468744) (lf 33539064487979) (lf 33539064487979)) (node (lf 16712016041) (lf 1062942977795899412) (lf 16712016041) (lf 16712016041)) (lf 3211625)) (node (node (lf 14429642899) (lf 774704905331245084) (lf 14429642899) (lf 14429642899)) (node (lf 1908933) (lf 1004410480183771174) (lf 1908933) (lf 1908933)) (node (lf 8121147495) (lf 909820588183748650) (lf 8121147495) (lf 8121147495)) (lf 878287699444989976)) (node (node (lf 2214797329) (lf 864783493874843688) (lf 2214797329) (lf 2214797329)) (node (lf 120960574963908) (lf 1004421477447696454) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105535) (lf 127551134302268) (lf 2105535) (lf 2105535)) (lf 107214598160438)) (node (node (lf 4094009357) (lf 954868686601584698) (lf 4094009357) (lf 4094009357)) (node (lf 778327) (lf 8707854069482969071624) (lf 778327) (lf 778327)) (lf 3326251) (lf 837761893560287248)))) (node (node (node (node (lf 1138823) (lf 819750793317302288) (lf 1138823) (lf 1138823)) (node (lf 3154485265) (lf 9150548936441364922432) (lf 3154485265) (lf 3154485265)) (node (lf 1876163) (lf 8117333081340843999244) (lf 1876163) (lf 1876163)) (lf 3408193)) (node (node (lf 9887652997286160605194) (lf 954858788715085848) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 532543) (lf 1044957718224109576) (lf 532543) (lf 532543)) (node (lf 13429788193594314407980) (lf 990899676335603732) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3252619)) (node (node (lf 14698127515) (lf 981901277469032476) (lf 14698127515) (lf 14698127515)) (node (lf 14832722117) (lf 122606955954218) (lf 14832722117) (lf 14832722117)) (node (lf 13872528070710259417176) (lf 945863679390810162) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 981891931620196380)) (node (node (lf 1368103) (lf 9298275998224501112872) (lf 1368103) (lf 1368103)) (node (lf 66526426882073) (lf 1062972122370768988) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249050873) (lf 8707836089169320017990) (lf 17249050873) (lf 17249050873)) (lf 119860996104282))) (node (node (node (lf 1613957) (lf 105558351282192) (lf 1613957) (lf 1613957)) (node (lf 7583637521) (lf 1117012568583372890) (lf 7583637521) (lf 7583637521)) (node (lf 1908965) (lf 7453367388276404027404) (lf 1908965) (lf 1908965)) (lf 3162451)) (node (node (lf 18143082815497) (lf 116558433878040) (lf 18143082815497) (lf 18143082815497)) (node (lf 1614019) (lf 1004423672578670604) (lf 1614019) (lf 1614019)) (node (lf 110620845065368920025317422) (lf 118755041148948) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408255)) (node (node (lf 85837127663781805736280084) (lf 6862963506918730334248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 61028197556239) (lf 111057050353724) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315739) (lf 1062977062656868402) (lf 16846315739) (lf 16846315739)) (lf 107213658783784)) (node (node (lf 7046766601) (lf 864785693971841068) (lf 7046766601) (lf 7046766601)) (node (lf 67626072629275) (lf 990866690986377224) (lf 67626072629275) (lf 67626072629275)) (node (lf 3260685) (lf 1062970466124005468) (lf 3260685) (lf 3260685)) (lf 138551552344160))) (node (node (node (lf 13356032135) (lf 117655261069328) (lf 13356032135) (lf 13356032135)) (node (lf 12282306713) (lf 138546787516512) (lf 12282306713) (lf 12282306713)) (node (lf 9076870068535266164902) (lf 990868891620835340) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)) (node (node (lf 1243006692703223812) (lf 9298275989428408090648) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12027736550504384708614) (lf 122610311200788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255332403) (lf 91267250225190) (lf 8255332403) (lf 8255332403)) (lf 107214866432016)) (node (node (lf 1564827) (lf 9297942731852075089960) (lf 1564827) (lf 1564827)) (node (lf 133605361377491) (lf 1004421477313478724) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754468946156) (lf 1044946171204288572) (lf 140754468946156) (lf 140754468946156)) (lf 1135001672419401772)) (node (node (lf 129205167038635) (lf 864786793483468846) (lf 129205167038635) (lf 129205167038635)) (node (lf 1567320846287716380) (lf 74774575808520) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3359007) (lf 837755296490422288))) (node (node (node (lf 2885804043) (lf 9297861658262689251352) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124558541550665754) (lf 1004393985495842824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742795) (lf 111055640870932) (lf 7315742795) (lf 7315742795)) (lf 3195245)) (node (node (lf 1253401) (lf 783712104586002460) (lf 1253401) (lf 1253401)) (node (lf 1908953) (lf 1004421475300212774) (lf 1908953) (lf 1908953)) (node (lf 7986667575) (lf 93466273480746) (lf 7986667575) (lf 7986667575)) (lf 878301993096364056)) (node (node (lf 6509830161) (lf 963862685006020648) (lf 6509830161) (lf 6509830161)) (node (lf 65426915254343) (lf 1044957722384859206) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056383) (lf 8707755023276515573828) (lf 2056383) (lf 2056383)) (lf 107214598307894)) (node (node (lf 11611234445) (lf 9298023806540972556346) (lf 11611234445) (lf 11611234445)) (node (lf 70925010313249) (lf 76969169551372) (lf 70925010313249) (lf 70925010313249)) (lf 3227955) (lf 963862685005709328))))) (node (node (node (node (node (lf 90117) (lf 783720896249823248) (lf 90117) (lf 90117)) (node (lf 3154468903) (lf 1116994970223247418) (lf 3154468903) (lf 3154468903)) (node (lf 12987084341976450662432) (lf 990868890009632780) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3424567)) (node (node (lf 11476770955) (lf 7895963151853741735960) (lf 11476770955) (lf 11476770955)) (node (lf 137451705688218) (lf 105012487749640) (lf 137451705688218) (lf 137451705688218)) (node (lf 16040960235) (lf 7785037844) (lf 16040960235) (lf 16040960235)) (lf 3211631)) (node (node (lf 10268893321) (lf 837755299040804892) (lf 10268893321) (lf 10268893321)) (node (lf 58829979639883) (lf 1062972118746890278) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880247) (lf 972870985785737258) (lf 16577880247) (lf 16577880247)) (lf 963877532842246168)) (node (node (lf 105563922071704) (lf 1117009267095699496) (lf 105563922071704) (lf 105563922071704)) (node (lf 103367511432038939215052822) (lf 1004423676739420234) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445859000902036996286) (lf 909834884653596740) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 981891933633462330))) (node (node (node (lf 873778601320824964) (lf 1116988373152940048) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362461201) (lf 9298276011418640646208) (lf 4362461201) (lf 4362461201)) (node (lf 1925315) (lf 1062926485121548300) (lf 1925315) (lf 1925315)) (lf 3178821)) (node (node (lf 774704907278172292) (lf 7896026202248525037592) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564859) (lf 105012755857420) (lf 1564859) (lf 1564859)) (node (lf 15906676909) (lf 972886377069330452) (lf 15906676909) (lf 15906676909)) (lf 3539321)) (node (node (lf 14698373275) (lf 963856088607408156) (lf 14698373275) (lf 14698373275)) (node (lf 15906463885) (lf 122609103093810) (lf 15906463885) (lf 15906463885)) (node (lf 1153058410315186392) (lf 107759924707378) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 774711497837576227)) (node (node (lf 100617059360903) (lf 819749695416352812) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311441764505) (lf 127558315049064) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195139) (lf 972888577971781706) (lf 3195139) (lf 3195139)) (lf 138552693776508))) (node (node (node (lf 4764803079) (lf 1116998268757737488) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 136353669906544) (lf 1499191) (lf 1499191)) (node (lf 7986815079) (lf 882782500563746828) (lf 7986815079) (lf 7986815079)) (lf 3277145)) (node (node (lf 5570207763) (lf 963853890657894424) (lf 5570207763) (lf 5570207763)) (node (lf 178127595151426) (lf 105014500835348) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584211053) (lf 127551134302228) (lf 7584211053) (lf 7584211053)) (lf 107212852977692)) (node (node (lf 990879889489084556) (lf 8043555127638289121320) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 63228026216531) (lf 122610311200828) (lf 63228026216531) (lf 63228026216531)) (node (lf 2072701) (lf 972885277557686332) (lf 2072701) (lf 2072701)) (lf 1135014319756378152)) (node (node (lf 15637749927) (lf 963864884700430380) (lf 15637749927) (lf 15637749927)) (node (lf 9224371956933029675210) (lf 8707628889501600137224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077) (lf 756688302966505488))) (node (node (node (lf 22541666230281) (lf 136347495825424) (lf 22541666230281) (lf 22541666230281)) (node (lf 2039977) (lf 122608834625599) (lf 2039977) (lf 2039977)) (node (lf 66528037642281) (lf 972868784883023892) (lf 66528037642281) (lf 66528037642281)) (lf 3539297)) (node (node (lf 5838675991) (lf 954855490448588828) (lf 5838675991) (lf 5838675991)) (node (lf 14564253893) (lf 14966226964) (lf 14564253893) (lf 14564253893)) (node (lf 68727597867123) (lf 7969939287029645459494) (lf 68727597867123) (lf 68727597867123)) (lf 14228676624)) (node (node (lf 1826959) (lf 837761896110571560) (lf 1826959) (lf 1826959)) (node (lf 8929206032956583854226) (lf 1062957277017636932) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1056887) (lf 1044953867785797692) (lf 1056887) (lf 1056887)) (lf 116561320198190)) (node (node (lf 1053944579064422538) (lf 1116988373153349678) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16980353237) (lf 8707745983091911983112) (lf 16980353237) (lf 16980353237)) (lf 3162407) (lf 85768349646864)))) (node (node (node (node (lf 155655) (lf 94563234840592) (lf 155655) (lf 155655)) (node (lf 131403384971431) (lf 105560633098304) (lf 131403384971431) (lf 131403384971431)) (node (lf 942183) (lf 747674507984289804) (lf 942183) (lf 942183)) (lf 3391803)) (node (node (lf 13624500363) (lf 9150341748868272947224) (lf 13624500363) (lf 13624500363)) (node (lf 33539064438813) (lf 891817738707189768) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772246187) (lf 118753161871380) (lf 15772246187) (lf 15772246187)) (lf 3482023)) (node (node (lf 1269787) (lf 954868684588318748) (lf 1269787) (lf 1269787)) (node (lf 12175328513094792527882) (lf 1004410480452206634) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2039929) (lf 107756703416370) (lf 2039929) (lf 2039929)) (lf 1116999920173121560)) (node (node (lf 1417385) (lf 9150548923247225389096) (lf 1417385) (lf 1417385)) (node (lf 8191327264458147414166) (lf 1004421478253002834) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658067553) (lf 972885279436898372) (lf 8658067553) (lf 8658067553)) (lf 107215269527616))) (node (node (node (lf 1409392645) (lf 963870381587218448) (lf 1409392645) (lf 1409392645)) (node (lf 3020234769) (lf 1117010363385823310) (lf 3020234769) (lf 3020234769)) (node (lf 7315726437) (lf 909804095509331980) (lf 7315726437) (lf 7315726437)) (lf 3293509)) (node (node (lf 5301723147) (lf 864774697781821464) (lf 5301723147) (lf 5301723147)) (node (lf 11806492703664705601568) (lf 122604942147596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211047) (lf 1044946171204288532) (lf 7584211047) (lf 7584211047)) (lf 3391869)) (node (node (lf 51129237069845) (lf 1116978477548699676) (lf 51129237069845) (lf 51129237069845)) (node (lf 1941725) (lf 127558314950706) (lf 1941725) (lf 1941725)) (node (lf 8255332443) (lf 1062964968028782642) (lf 8255332443) (lf 8255332443)) (lf 878301994170105896)) (node (node (lf 1035923583082487942) (lf 7084387488397454164012) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564368537) (lf 7231754255613330292744) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 1062960570519355466) (lf 3326211) (lf 3326211)) (lf 1135024766928781398))) (node (node (node (lf 4765048839) (lf 7516831760) (lf 4765048839) (lf 4765048839)) (node (lf 1107989974220062870) (lf 9150566962934502342742) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16040927463) (lf 7969939272735994298380) (lf 16040927463) (lf 16040927463)) (lf 3490139)) (node (node (lf 14161240211) (lf 9150566928849641881624) (lf 14161240211) (lf 14161240211)) (node (lf 1459221259480481796) (lf 14965768212) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323242088) (lf 91267250143270) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 107212584452112)) (node (node (lf 1319067) (lf 9297933724652820332584) (lf 1319067) (lf 1319067)) (node (lf 12470512451469747699730) (lf 127558314950716) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366109) (lf 107759924707388) (lf 68727329366109) (lf 68727329366109)) (lf 878307491996762156)) (node (node (lf 90068884532267570048622626) (lf 1116987273641721900) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1810525) (lf 74774575726600) (lf 1810525) (lf 1810525)) (lf 3424537) (lf 116558433288208))) (node (node (node (lf 9740061028098951421956) (lf 7084252369413516525592) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16711491737) (lf 122610311200831) (lf 16711491737) (lf 16711491737)) (node (lf 13282196222757368004648) (lf 93462515236884) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309923)) (node (node (lf 5838921751) (lf 9150341751067296202780) (lf 5838921751) (lf 5838921751)) (node (lf 1630345) (lf 122606686978086) (lf 1630345) (lf 1630345)) (node (lf 1675405039932162148) (lf 8707854085975643488294) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 13087146000)) (node (node (lf 2214830097) (lf 954868685393625128) (lf 2214830097) (lf 2214830097)) (node (lf 121510599237829) (lf 909835989198389318) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105591) (lf 1062970465587003452) (lf 2105591) (lf 2105591)) (lf 1116999921649516590)) (node (node (lf 7315234859) (lf 116560447275062) (lf 7315234859) (lf 7315234859)) (node (lf 1826911) (lf 8117540244724680163336) (lf 1826911) (lf 1826911)) (lf 3162411) (lf 774711497837576208)))) (node (node (node (node (lf 1138821) (lf 94565516541968) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 1135023667215827008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1892581) (lf 8707610877302113878028) (lf 1892581) (lf 1892581)) (lf 3309885)) (node (node (lf 24740957921293) (lf 7895981166252251250712) (lf 24740957921293) (lf 24740957921293)) (node (lf 68723839311901) (lf 990896930509520904) (lf 68723839311901) (lf 68723839311901)) (node (lf 68726792478765) (lf 7785119764) (lf 68726792478765) (lf 68726792478765)) (lf 3277173)) (node (node (lf 6107389979) (lf 9150449837458353291292) (lf 6107389979) (lf 6107389979)) (node (lf 1810635) (lf 1044940128319766570) (lf 1810635) (lf 1810635)) (node (lf 66528306077785) (lf 129749620326450) (lf 66528306077785) (lf 66528306077785)) (lf 878304192388087836)) (node (node (lf 1876141) (lf 1134999473396383784) (lf 1876141) (lf 1876141)) (node (lf 1777753) (lf 1044957723592818776) (lf 1777753) (lf 1777753)) (node (lf 8658034753) (lf 8707908145663846449220) (lf 8658034753) (lf 8658034753)) (lf 136352529055822))) (node (node (node (lf 1122437) (lf 116560715268112) (lf 1122437) (lf 1122437)) (node (lf 7583670289) (lf 1117010369560117334) (lf 7583670289) (lf 7583670289)) (node (lf 7315693637) (lf 1062926485121630220) (lf 7315693637) (lf 7315693637)) (lf 3162443)) (node (node (lf 11745222791) (lf 1116976278525296664) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 891817738975625228) (lf 581699) (lf 581699)) (node (lf 7449960495) (lf 990910671452045332) (lf 7449960495) (lf 7449960495)) (lf 3539325)) (node (node (lf 51129237020685) (lf 9298275991627431346204) (lf 51129237020685) (lf 51129237020685)) (node (lf 1062970471896088716) (lf 107764957872188) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980599019) (lf 118755041148978) (lf 16980599019) (lf 16980599019)) (lf 116561320149032)) (node (node (lf 2751782921) (lf 7896071249239915102252) (lf 2751782921) (lf 2751782921)) (node (lf 51133398278219) (lf 74770146295816) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326217) (lf 1044953868591235160) (lf 3326217) (lf 3326217)) (lf 1135026965952036954))) (node (node (node (lf 13355786375) (lf 136353669906448) (lf 13355786375) (lf 13355786375)) (node (lf 2039991) (lf 1117010363386036310) (lf 2039991) (lf 2039991)) (node (lf 16040911015) (lf 972854493111320588) (lf 16040911015) (lf 16040911015)) (lf 3293533)) (node (node (lf 10182728842672787832836) (lf 1134990677303361560) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 47834057990151) (lf 122609103093780) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679219) (lf 990883183661121574) (lf 7852679219) (lf 7852679219)) (lf 107213926793232)) (node (node (lf 1826977) (lf 783718700582027304) (lf 1826977) (lf 1826977)) (node (lf 118211795902611) (lf 14966227004) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672658288700) (lf 108859436351548) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107213927219244)) (node (node (lf 96218878664843) (lf 954865387261345838) (lf 96218878664843) (lf 96218878664843)) (node (lf 68725987057693) (lf 990866690986704904) (lf 68725987057693) (lf 68725987057693)) (lf 3391773) (lf 1116976278524854288))) (node (node (node (lf 1138699) (lf 702645111196188696) (lf 1138699) (lf 1138699)) (node (lf 33539064487963) (lf 105012487421960) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117020816129425576) (lf 93466273333268) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260777)) (node (node (lf 12282159239) (lf 6862972507520915324956) (lf 12282159239) (lf 12282159239)) (node (lf 1613961) (lf 1004411579695415334) (lf 1613961) (lf 1613961)) (node (lf 8121147479) (lf 990885382684377130) (lf 8121147479) (lf 8121147479)) (lf 878294296514854936)) (node (node (lf 4362346521) (lf 864783494948585512) (lf 4362346521) (lf 4362346521)) (node (lf 120960776315076) (lf 990900782491205702) (lf 120960776315076) (lf 120960776315076)) (node (lf 2056439) (lf 129750157590588) (lf 2056439) (lf 2056439)) (lf 116561320263734)) (node (node (lf 7315365933) (lf 864793389479493690) (lf 7315365933) (lf 7315365933)) (node (lf 778319) (lf 990866692597579784) (lf 778319) (lf 778319)) (lf 3522863) (lf 864783491727163408)))) (node (node (node (node (lf 1204359) (lf 864786790262095888) (lf 1204359) (lf 1204359)) (node (lf 7583686701) (lf 105560633245760) (lf 7583686701) (lf 7583686701)) (node (lf 1925351) (lf 8707628891700623392780) (lf 1925351) (lf 1925351)) (lf 3440961)) (node (node (lf 9887652997285959254020) (lf 7895990173451506008088) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 516155) (lf 1062954524547579912) (lf 516155) (lf 516155)) (node (lf 13429788191944845590572) (lf 1044942872669356052) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375481)) (node (node (lf 12550627475) (lf 116558702313500) (lf 12550627475) (lf 12550627475)) (node (lf 15906463941) (lf 14965768242) (lf 15906463941) (lf 15906463941)) (node (lf 13872528070710125199448) (lf 972885277557686322) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 107212853477404)) (node (node (lf 30239724216359) (lf 6862972516317008347180) (lf 30239724216359) (lf 30239724216359)) (node (lf 66526963769369) (lf 122610311397468) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249050817) (lf 8707854103567829532742) (lf 17249050817) (lf 17249050817)) (lf 14228676704))) (node (node (node (lf 1105927) (lf 116561117970448) (lf 1105927) (lf 1105927)) (node (lf 7583834129) (lf 1135026967092887642) (lf 7583834129) (lf 7583834129)) (node (lf 1941733) (lf 7969876222341210996748) (lf 1941733) (lf 1941733)) (lf 3359063)) (node (node (lf 1140957193) (lf 116558434009112) (lf 1140957193) (lf 1140957193)) (node (lf 1630403) (lf 1044940126306500620) (lf 1630403) (lf 1630403)) (node (lf 16040943791) (lf 1044956066809085972) (lf 16040943791) (lf 16040943791)) (lf 3441023)) (node (node (lf 85837127663781805736280076) (lf 7084324435803647606824) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12322920488879339946054) (lf 122609103093820) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315707) (lf 127551134302258) (lf 16846315707) (lf 16846315707)) (lf 92366493253667)) (node (node (lf 1384615) (lf 9150449846254446313516) (lf 1384615) (lf 1384615)) (node (lf 104576584825608357357961242) (lf 1062924286098046984) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 1062977063193772136) (lf 3293453) (lf 3293453)) (lf 136352529055856))) (node (node (node (lf 7305658333200028598407) (lf 1117010363385823248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581225) (lf 1135043453861691504) (lf 1581225) (lf 1581225)) (node (lf 1908841) (lf 8707908114877520871436) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 1243008891726479364) (lf 6346436651858344083484) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 15503909063) (lf 127556167467028) (lf 15503909063) (lf 15503909063)) (node (lf 7718199347) (lf 7969876236634862157862) (lf 7718199347) (lf 7718199347)) (lf 105557411520528)) (node (node (lf 1826971) (lf 7896026211044618059816) (lf 1826971) (lf 1826971)) (node (lf 133605092909203) (lf 990899676537126980) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754468946140) (lf 1062960569982206012) (lf 140754468946140) (lf 140754468946140)) (lf 1135014320024813612)) (node (node (lf 837765199746654346) (lf 1117009267498352686) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832853205) (lf 7453367386077380771848) (lf 14832853205) (lf 14832853205)) (lf 3408159) (lf 864776894657298448))) (node (node (node (lf 5033287691) (lf 6346436649659320827928) (lf 5033287691) (lf 5033287691)) (node (lf 94905178124558541550600218) (lf 860280996443275272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742763) (lf 118753161789460) (lf 7315742763) (lf 7315742763)) (lf 3244397)) (node (node (lf 13745439023113) (lf 9297942725255005323292) (lf 13745439023113) (lf 13745439023113)) (node (lf 1777801) (lf 1004423674323501094) (lf 1777801) (lf 1777801)) (node (lf 16712130803) (lf 7453367404769078444074) (lf 16712130803) (lf 16712130803)) (lf 878304192119652376)) (node (node (lf 6510092321) (lf 92365419823144) (lf 6510092321) (lf 6510092321)) (node (lf 65426781003847) (lf 1062958376529264710) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023663) (lf 7969903274725300846660) (lf 2023663) (lf 2023663)) (lf 107214598438966)) (node (node (lf 15906218155) (lf 116560715710522) (lf 15906218155) (lf 15906218155)) (node (lf 12987084341976450695256) (lf 76969840640012) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3277107) (lf 92365419511824))))) (node (node (node (node (node (lf 155653) (lf 819749693805658128) (lf 155653) (lf 155653)) (node (lf 61026049777679) (lf 1135009369001164858) (lf 61026049777679) (lf 61026049777679)) (node (lf 843877) (lf 1044912086343385100) (lf 843877) (lf 843877)) (lf 3506487)) (node (node (lf 11476787339) (lf 8043537104443686584344) (lf 11476787339) (lf 11476787339)) (node (lf 1126004372998013082) (lf 122604673794056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906726059) (lf 107756703416340) (lf 15906726059) (lf 15906726059)) (lf 3285391)) (node (node (lf 10805780617) (lf 837755300114546716) (lf 10805780617) (lf 10805780617)) (node (lf 58829979607051) (lf 105014501474342) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781975) (lf 8707854088174666743850) (lf 16577781975) (lf 16577781975)) (lf 981891931351760920)) (node (node (lf 319523) (lf 1135023665605214248) (lf 319523) (lf 319523)) (node (lf 119311441748167) (lf 1044946177043005514) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105473) (lf 7969939303522319876164) (lf 2105473) (lf 2105473)) (lf 107214866743354))) (node (node (node (lf 872488965) (lf 1135002771930857488) (lf 872488965) (lf 872488965)) (node (lf 7583834159) (lf 136353669906510) (lf 7583834159) (lf 7583834159)) (node (lf 1990851) (lf 76973598982156) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 1171471) (lf 819738702581776408) (lf 1171471) (lf 1171471)) (node (lf 1564855) (lf 122604941901836) (lf 1564855) (lf 1564855)) (node (lf 16980484269) (lf 1062958370958917652) (lf 16980484269) (lf 16980484269)) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 963856089681149980) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1810629) (lf 122610042732594) (lf 1810629) (lf 1810629)) (node (lf 2056315) (lf 1062958370958917682) (lf 2056315) (lf 2056315)) (lf 774711499381112872)) (node (node (lf 127005875364007) (lf 7896026213243641315372) (lf 127005875364007) (lf 127005875364007)) (node (lf 16711885015) (lf 129757338304620) (lf 16711885015) (lf 16711885015)) (node (lf 3219847) (lf 8560280153176907939914) (lf 3219847) (lf 3219847)) (lf 981902379597906006))) (node (node (node (lf 2617368583) (lf 1135012667535654928) (lf 2617368583) (lf 2617368583)) (node (lf 11437512784544503578646) (lf 138552693194864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7047274567) (lf 8117459182130410602508) (lf 7047274567) (lf 7047274567)) (lf 3359067)) (node (node (lf 3422773267) (lf 9150548914451132366872) (lf 3422773267) (lf 3422773267)) (node (lf 178125514752004) (lf 122606686879764) (lf 178125514752004) (lf 178125514752004)) (node (lf 70926084186217) (lf 129750157590548) (lf 70926084186217) (lf 70926084186217)) (lf 14228676643)) (node (node (lf 120956816408716) (lf 774711501327269928) (lf 120956816408716) (lf 120956816408716)) (node (lf 50033618214931) (lf 127550328660028) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727732084845) (lf 990899676335603772) (lf 68727732084845) (lf 68727732084845)) (lf 878297596391964716)) (node (node (lf 1384585) (lf 963864885774172204) (lf 1384585) (lf 1384585)) (node (lf 8191345281055680184474) (lf 74770817630216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293461) (lf 774702701744422928))) (node (node (node (lf 9739988966106397196292) (lf 138546787516432) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2039961) (lf 122609103093823) (lf 2039961) (lf 2039961)) (node (lf 13282196226605860044900) (lf 1062940778772611092) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162467)) (node (node (lf 3691175955) (lf 7895963154052764991516) (lf 3691175955) (lf 3691175955)) (node (lf 13356277897) (lf 860280998456541222) (lf 13356277897) (lf 13356277897)) (node (lf 68727597867109) (lf 8117540261217354580006) (lf 68727597867109) (lf 68727597867109)) (lf 117660831105040)) (node (node (lf 8191210140627507527822) (lf 837761897184313384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8929206034056095482002) (lf 1062972120760156228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 974959) (lf 1062968266563715132) (lf 974959) (lf 974959)) (lf 963877534318641198)) (node (node (lf 1417261) (lf 1116988373153480750) (lf 1417261) (lf 1417261)) (node (lf 14832803997) (lf 882780301540491272) (lf 14832803997) (lf 14832803997)) (lf 3211559) (lf 85769423388688)))) (node (node (node (node (lf 155659) (lf 116559775629328) (lf 155659) (lf 155659)) (node (lf 855780147877691534) (lf 981901279884951616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 942187) (lf 7231871351402665394188) (lf 942187) (lf 942187)) (lf 3440955)) (node (node (lf 1155085) (lf 9297915701458217795608) (lf 1155085) (lf 1155085)) (node (lf 68723570860077) (lf 1004411577682149384) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224444023324234301610) (lf 120952453562388) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178869)) (node (node (lf 3959660571) (lf 7896071240443822080028) (lf 3959660571) (lf 3959660571)) (node (lf 12175328519691862294538) (lf 891817740988891178) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528440393833) (lf 118753161871410) (lf 66528440393833) (lf 66528440393833)) (lf 1135014318682636312)) (node (node (lf 1384581) (lf 9298122875837170237480) (lf 1384581) (lf 1384581)) (node (lf 9076798002144061571222) (lf 1044957723190165586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658067521) (lf 8560280149878373056580) (lf 8658067521) (lf 8658067521)) (lf 14228676686))) (node (node (node (lf 4630618117) (lf 100062001020944) (lf 4630618117) (lf 4630618117)) (node (lf 7583670313) (lf 119853210615886) (lf 7583670313) (lf 7583670313)) (node (lf 7852597349) (lf 972854491232043020) (lf 7852597349) (lf 7852597349)) (lf 3342661)) (node (node (lf 5301723143) (lf 864774698855563288) (lf 5301723143) (lf 5301723143)) (node (lf 140750441922720) (lf 122604942229516) (lf 140750441922720) (lf 140750441922720)) (node (lf 7584211023) (lf 1062960569982205972) (lf 7584211023) (lf 7584211023)) (lf 3416479)) (node (node (lf 51129505521685) (lf 1134992876326617116) (lf 51129505521685) (lf 51129505521685)) (node (lf 1810573) (lf 129757338239026) (lf 1810573) (lf 1810573)) (node (lf 8255266907) (lf 115456506216498) (lf 8255266907) (lf 8255266907)) (lf 878304193193394216)) (node (node (lf 1035927981128999046) (lf 837764096207568940) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16711884953) (lf 8117197971152999383048) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 8560262143176444936274) (lf 3178761) (lf 3178761)) (lf 119859854442586))) (node (node (node (lf 9597689991) (lf 119860995244048) (lf 9597689991) (lf 9597689991)) (node (lf 1581239) (lf 117655261151318) (lf 1581239) (lf 1581239)) (node (lf 16577798375) (lf 8117540246923703418892) (lf 16577798375) (lf 16577798375)) (lf 3539291)) (node (node (lf 115459056910483) (lf 9298140881439586730008) (lf 115459056910483) (lf 115459056910483)) (node (lf 1745093) (lf 107764957872148) (lf 1745093) (lf 1745093)) (node (lf 1990771) (lf 882796790993616934) (lf 1990771) (lf 1990771)) (lf 107212852920336)) (node (node (lf 1319063) (lf 6715398561528040243240) (lf 1319063) (lf 1319063)) (node (lf 12470512453668770955282) (lf 129749620351036) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329366077) (lf 909835981346619452) (lf 68727329366077) (lf 68727329366077)) (lf 107213927071788)) (node (node (lf 90068884478223274941366282) (lf 1116987273641852972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725987057755) (lf 882780298319200264) (lf 68725987057755) (lf 68725987057755)) (lf 3490073) (lf 963853888912556048))) (node (node (node (lf 10268778631) (lf 954848893110288408) (lf 10268778631) (lf 10268778631)) (node (lf 1116998272919339160) (lf 127558314950719) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 16712016103) (lf 882798990016725012) (lf 16712016103) (lf 16712016103)) (lf 3342691)) (node (node (lf 14429659287) (lf 9297915703657241051164) (lf 14429659287) (lf 14429659287)) (node (lf 14564253833) (lf 105014501015590) (lf 14564253833) (lf 14564253833)) (node (lf 1675407238955417700) (lf 1062940779310055462) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 136352529055760)) (node (node (lf 4362346525) (lf 7896071247040891846696) (lf 4362346525) (lf 4362346525)) (node (lf 990910679573217476) (lf 1004413780866187334) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105583) (lf 120954064437308) (lf 2105583) (lf 2105583)) (lf 1135014320159031342)) (node (node (lf 59927477723179) (lf 963870382258569270) (lf 59927477723179) (lf 59927477723179)) (node (lf 794719) (lf 8707836055084459556872) (lf 794719) (lf 794719)) (lf 3244331) (lf 783718697226534928)))) (node (node (node (node (lf 1204357) (lf 1116987273641295888) (lf 1204357) (lf 1204357)) (node (lf 3154485289) (lf 963875879816708160) (lf 3154485289) (lf 3154485289)) (node (lf 1925349) (lf 747674511742386188) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 9887580933094851559428) (lf 774702706307989528) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723570745373) (lf 1004423672310235144) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429788193594314408036) (lf 909834881834975252) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309941)) (node (node (lf 10537361555) (lf 963856087936253980) (lf 10537361555) (lf 10537361555)) (node (lf 1941707) (lf 1044957720505810986) (lf 1941707) (lf 1941707)) (node (lf 13872528070710259515480) (lf 7785119794) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 116561320050716)) (node (node (lf 1876101) (lf 1116985074618597416) (lf 1876101) (lf 1876101)) (node (lf 66526963769431) (lf 122610042962008) (lf 66526963769431) (lf 66526963769431)) (node (lf 8657969249) (lf 1044942873474957380) (lf 8657969249) (lf 8657969249)) (lf 138551552344142))) (node (node (node (lf 13221568645) (lf 102261024309264) (lf 13221568645) (lf 13221568645)) (node (lf 4362412049) (lf 119860995293274) (lf 4362412049) (lf 4362412049)) (node (lf 7852564549) (lf 76973599064076) (lf 7852564549) (lf 7852564549)) (lf 3359055)) (node (node (lf 95667109314694) (lf 963886878691082264) (lf 95667109314694) (lf 95667109314694)) (node (lf 614467) (lf 1004411577950584844) (lf 614467) (lf 614467)) (node (lf 7449927727) (lf 1044953867785797652) (lf 7449927727) (lf 7449927727)) (lf 3359103)) (node (node (lf 51131384569877) (lf 6420241649148895789096) (lf 51131384569877) (lf 51131384569877)) (node (lf 61028197556295) (lf 122608700391484) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980599003) (lf 1062970465587003442) (lf 16980599003) (lf 16980599003)) (lf 963877533915988008)) (node (node (lf 7046766631) (lf 8043645201829859950636) (lf 7046766631) (lf 7046766631)) (node (lf 67626206978123) (lf 74770817384456) (lf 67626206978123) (lf 67626206978123)) (node (lf 3178765) (lf 8707908158857985982556) (lf 3178765) (lf 3178765)) (lf 13087146080))) (node (node (node (lf 11208351879) (lf 138552693194768) (lf 11208351879) (lf 11208351879)) (node (lf 12953510057) (lf 9298276023513268551766) (lf 12953510057) (lf 12953510057)) (node (lf 16577781927) (lf 8560280119092047478796) (lf 16577781927) (lf 16577781927)) (lf 3318163)) (node (node (lf 10182728842672787832836) (lf 1116976278525575192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 56630687883271) (lf 122609640030228) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986896979) (lf 1044926379994873894) (lf 7986896979) (lf 7986896979)) (lf 107214061027344)) (node (node (lf 1269911) (lf 783718701655769128) (lf 1269911) (lf 1269911)) (node (lf 133605361361107) (lf 1004411581708681284) (lf 133605361361107) (lf 133605361361107)) (node (lf 114852675792889672121417788) (lf 972888576092618812) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 107213927350316)) (node (node (lf 129204361732267) (lf 837765195719196718) (lf 129204361732267) (lf 129204361732267)) (node (lf 1567320846489067610) (lf 1044909887320457224) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3490077) (lf 756690501989793808))) (node (node (node (lf 2885787659) (lf 702645112269930520) (lf 2885787659) (lf 2885787659)) (node (lf 67624059232307) (lf 122604673466376) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925227) (lf 4026941460) (lf 1925227) (lf 1925227)) (lf 3309929)) (node (node (lf 14429642887) (lf 7084333436405832597532) (lf 14429642887) (lf 14429642887)) (node (lf 14564237449) (lf 1004413778718703654) (lf 14564237449) (lf 14564237449)) (node (lf 8121147447) (lf 1044928579018129450) (lf 8121147447) (lf 8121147447)) (lf 878296495538143256)) (node (node (lf 6509830169) (lf 9150449844055423057960) (lf 6509830169) (lf 6509830169)) (node (lf 1761367) (lf 1004423676470984774) (lf 1761367) (lf 1761367)) (node (lf 2056431) (lf 7453376426261984362564) (lf 2056431) (lf 2056431)) (lf 963877534855512118)) (node (node (lf 7315234829) (lf 864793390553235514) (lf 7315234829) (lf 7315234829)) (node (lf 1827035) (lf 1044909888126124040) (lf 1827035) (lf 1827035)) (lf 3326257) (lf 92364211552272)))) (node (node (node (node (lf 1597575) (lf 116559909863440) (lf 1597575) (lf 1597575)) (node (lf 4362461225) (lf 1135012667535917120) (lf 4362461225) (lf 4362461225)) (node (lf 1990887) (lf 76969840885772) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 9887652997286160605188) (lf 783709904489005080) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 516151) (lf 1062972116733624328) (lf 516151) (lf 516151)) (node (lf 13429788193594314358828) (lf 1062957271447273492) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424633)) (node (node (lf 14698111123) (lf 116558702444572) (lf 14698111123) (lf 14698111123)) (node (lf 13624713357) (lf 107764957872178) (lf 13624713357) (lf 13624713357)) (node (lf 16712130793) (lf 990899676335603762) (lf 16712130793) (lf 16712130793)) (lf 107212853608476)) (node (node (lf 56628540153895) (lf 7084333445201925619756) (lf 56628540153895) (lf 56628540153895)) (node (lf 1549304248486510616) (lf 1062977068226936936) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141304157634752) (lf 1062958371496099910) (lf 141304157634752) (lf 141304157634752)) (lf 14228676720))) (node (node (node (lf 1006706695) (lf 963875879145439248) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161132335144) (lf 14227996768) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1876165) (lf 8117450174931155845132) (lf 1876165) (lf 1876165)) (lf 3424599)) (node (node (lf 1204243) (lf 1117009266021957656) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 1044957718492545036) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 1062970465587003412) (lf 16040911023) (lf 16040911023)) (lf 3506559)) (node (node (lf 87971467575436) (lf 774711500119310376) (lf 87971467575436) (lf 87971467575436)) (node (lf 12322920488879339945998) (lf 122609640030268) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250203) (lf 129750157590578) (lf 16846250203) (lf 16846250203)) (lf 92366493474856)) (node (node (lf 11342766217) (lf 94565516820524) (lf 11342766217) (lf 11342766217)) (node (lf 104576584825608357357895706) (lf 74774575480840) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326221) (lf 138551552344176))) (node (node (node (lf 1122313) (lf 7516979216) (lf 1122313) (lf 1122313)) (node (lf 1581209) (lf 14965792788) (lf 1581209) (lf 1581209)) (node (lf 66528037642343) (lf 1044912087149379596) (lf 66528037642343) (lf 66528037642343)) (lf 3473761)) (node (node (lf 1243008891927830532) (lf 6715371533333206204444) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 14430036103) (lf 127558314950676) (lf 14430036103) (lf 14430036103)) (node (lf 16577880275) (lf 8707745999584586399782) (lf 16577880275) (lf 16577880275)) (lf 105557613084688)) (node (node (lf 1237135) (lf 819747497601056808) (lf 1237135) (lf 1237135)) (node (lf 8929206034056162730178) (lf 1004423676336767044) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153060609606910172) (lf 111058459639868) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 878301994572759086)) (node (node (lf 1053944579064430763) (lf 963865984212058158) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121510733455517) (lf 7969876220142187741192) (lf 121510733455517) (lf 121510733455517)) (lf 3440927) (lf 116558701756432))) (node (node (node (lf 5033385995) (lf 6420223625954293252120) (lf 5033385995) (lf 5033385995)) (node (lf 138001260044443) (lf 1004396184519131144) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449960523) (lf 120952453480468) (lf 7449960523) (lf 7449960523)) (lf 3260781)) (node (node (lf 48929945329673) (lf 954863187030097948) (lf 48929945329673) (lf 48929945329673)) (node (lf 1908873) (lf 1044940128051331110) (lf 1908873) (lf 1908873)) (node (lf 16712130791) (lf 7969876238833885413418) (lf 16712130791) (lf 16712130791)) (lf 107212584894488)) (node (node (lf 10805813401) (lf 92366493564968) (lf 10805813401) (lf 10805813401)) (node (lf 47834326425623) (lf 1062972120894373958) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023647) (lf 8117477227315245695044) (lf 2023647) (lf 2023647)) (lf 1135014320695902262)) (node (node (lf 15906218125) (lf 1135023666813173818) (lf 15906218125) (lf 15906218125)) (node (lf 12986944728738600517664) (lf 882782497342128140) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309875) (lf 92366493253648))))) (node (node (node (node (node (lf 286725) (lf 837764092583575568) (lf 286725) (lf 286725)) (node (lf 91277957943849737030778894) (lf 9298276008120105762874) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 876645) (lf 1062926485121302540) (lf 876645) (lf 876645)) (lf 3522871)) (node (node (lf 11476885643) (lf 756688306724732952) (lf 11476885643) (lf 11476885643)) (node (lf 35738222026781) (lf 882810539452432392) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943787) (lf 108856349261844) (lf 16040943787) (lf 16040943787)) (lf 3441009)) (node (node (lf 14563877001) (lf 9150422815860589019164) (lf 14563877001) (lf 14563877001)) (node (lf 12175328519692063694914) (lf 122606687518758) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781943) (lf 8707908131370195288106) (lf 16577781943) (lf 16577781943)) (lf 107212585041944)) (node (node (lf 352291) (lf 963862685677174824) (lf 352291) (lf 352291)) (node (lf 118211661586583) (lf 1044957722653294666) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658067577) (lf 8560262135479863541828) (lf 8658067577) (lf 8658067577)) (lf 107214866874426))) (node (node (node (lf 1409359877) (lf 864791188308672528) (lf 1409359877) (lf 1409359877)) (node (lf 7583686673) (lf 117654187327566) (lf 7583686673) (lf 7583686673)) (node (lf 1089999768121016514) (lf 882782497342455820) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3227973)) (node (node (lf 3154255887) (lf 837753101091291160) (lf 3154255887) (lf 3154255887)) (node (lf 1564847) (lf 860278797688422412) (lf 1564847) (lf 1564847)) (node (lf 1135037413930598572) (lf 972888576092618772) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847)) (node (node (lf 1286173) (lf 9150548916650155622428) (lf 1286173) (lf 1286173)) (node (lf 1941701) (lf 122610311200818) (lf 1941701) (lf 1941701)) (node (lf 8389615707) (lf 108859436351538) (lf 8389615707) (lf 8389615707)) (lf 878296496611885096)) (node (node (lf 819750800968704134) (lf 819749697698054188) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14564384921) (lf 630578715964833800) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 8707854105766852788298) (lf 3285391) (lf 3285391)) (lf 117660831187030))) (node (node (node (lf 4764852231) (lf 117653516173328) (lf 4764852231) (lf 4764852231)) (node (lf 11437512784544503480342) (lf 1135043459767304312) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047274535) (lf 8707754992490189996044) (lf 7047274535) (lf 7047274535)) (lf 3391835)) (node (node (lf 5570453523) (lf 9298122867041077215256) (lf 5570453523) (lf 5570453523)) (node (lf 1459221259480481796) (lf 122606955347988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584194665) (lf 972868784883122214) (lf 7584194665) (lf 7584194665)) (lf 13087146019)) (node (node (lf 120957017759884) (lf 774711502401011752) (lf 120957017759884) (lf 120957017759884)) (node (lf 63228026183699) (lf 127556167467068) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727732084797) (lf 1044942872669356092) (lf 68727732084797) (lf 68727732084797)) (lf 878301994438541356)) (node (node (lf 1908905) (lf 9150548925446248644652) (lf 1908905) (lf 1908905)) (node (lf 9224371956933029609626) (lf 882780298319118344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326229) (lf 783709901133381648))) (node (node (node (lf 9740061023700435124228) (lf 1135043453861691408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953395353) (lf 122609640030271) (lf 12953395353) (lf 12953395353)) (node (lf 108807751488355205487820840) (lf 91267250044948) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195235)) (node (node (lf 5838659603) (lf 756690505747988508) (lf 5838659603) (lf 5838659603)) (node (lf 1777863) (lf 1004396186532397094) (lf 1777863) (lf 1777863)) (node (lf 13724936103172250681444) (lf 8707836071577133973542) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 119859854393360)) (node (node (lf 1318945) (lf 9150422822457658785832) (lf 1318945) (lf 1318945)) (node (lf 121510599237843) (lf 107764958265412) (lf 121510599237843) (lf 121510599237843)) (node (lf 115457138689183988937637950) (lf 118755041148988) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107214061436974)) (node (node (lf 4094009387) (lf 1135002771931398190) (lf 4094009387) (lf 4094009387)) (node (lf 16980353181) (lf 7969903241739952013320) (lf 16980353181) (lf 16980353181)) (lf 3260711) (lf 1116978477548142608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864884028997648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 116561118232640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 876579) (lf 7969741114352389636108) (lf 876579) (lf 876579)) (lf 3506491)) (node (node (lf 15944059559947) (lf 7084324427007554584600) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723570860061) (lf 909832137216704520) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941613) (lf 127550328635412) (lf 1941613) (lf 1941613)) (lf 3195253)) (node (node (lf 6107144219) (lf 864776896805077020) (lf 6107144219) (lf 6107144219)) (node (lf 1053962173196812426) (lf 1004411579963850794) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528440393817) (lf 120952453562418) (lf 66528440393817) (lf 66528440393817)) (lf 878294296783290396)) (node (node (lf 1876137) (lf 92366493712424) (lf 1876137) (lf 1876137)) (node (lf 9076798002144061472918) (lf 1062972121699680338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658034801) (lf 8707854102468317904964) (lf 8658034801) (lf 8658034801)) (lf 117660831105102))) (node (node (node (lf 4630683653) (lf 100063074762768) (lf 4630683653) (lf 4630683653)) (node (lf 4362444817) (lf 117661972037718) (lf 4362444817) (lf 4362444817)) (node (lf 7047258181) (lf 990868890009960460) (lf 7047258181) (lf 7047258181)) (lf 3162439)) (node (node (lf 5301985295) (lf 9150449835259330035736) (lf 5301985295) (lf 5301985295)) (node (lf 1597507) (lf 882810539720867852) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 111058459639828) (lf 7584210991) (lf 7584210991)) (lf 3441021)) (node (node (lf 51129505521677) (lf 1116978477548830748) (lf 51129505521677) (lf 51129505521677)) (node (lf 1941645) (lf 12818743346) (lf 1941645) (lf 1941645)) (node (lf 8255135803) (lf 1044953867785797682) (lf 8255135803) (lf 8255135803)) (lf 878307491728326696)) (node (node (lf 1035927981531652230) (lf 864785691690139692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1117012018962530456) (lf 8707493781512778776584) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211529) (lf 8560280160873489334360) (lf 3211529) (lf 3211529)) (lf 119859854573658))) (node (node (node (lf 10134560903) (lf 14227865616) (lf 10134560903) (lf 10134560903)) (node (lf 1499305) (lf 1117010363385905238) (lf 1499305) (lf 1499305)) (node (lf 15638257863) (lf 8560262104693537964044) (lf 15638257863) (lf 15638257863)) (lf 3244381)) (node (node (lf 15944596496403) (lf 83570400690200) (lf 15944596496403) (lf 15944596496403)) (node (lf 1630279) (lf 122608700391444) (lf 1630279) (lf 1630279)) (node (lf 8255348851) (lf 909818389160493094) (lf 8255348851) (lf 8255348851)) (lf 107213658325008)) (node (node (lf 1319055) (lf 7084333443002902364200) (lf 1319055) (lf 1319055)) (node (lf 120410953392339) (lf 129749620613180) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329235005) (lf 972886377069330492) (lf 68727329235005) (lf 68727329235005)) (lf 116561320181804)) (node (node (lf 90068884532266470469812234) (lf 1135001672419770412) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332555816989) (lf 909801896486076424) (lf 53332555816989) (lf 53332555816989)) (lf 3522841) (lf 83569326358544))) (node (node (node (lf 11342651529) (lf 7895909108658213191704) (lf 11342651529) (lf 11342651529)) (node (lf 1531963) (lf 860264503768612872) (lf 1531963) (lf 1531963)) (node (lf 16712016101) (lf 909820588183601172) (lf 16712016101) (lf 16712016101)) (lf 3178857)) (node (node (lf 12282159251) (lf 7084324429206577840156) (lf 12282159251) (lf 12282159251)) (node (lf 1777861) (lf 882810541465698342) (lf 1777861) (lf 1777861)) (node (lf 2023543) (lf 93466273398826) (lf 2023543) (lf 2023543)) (lf 138551552344080)) (node (node (lf 6509830173) (lf 8043645199630836695080) (lf 6509830173) (lf 6509830173)) (node (lf 118761551708356) (lf 1004418178912763974) (lf 118761551708356) (lf 118761551708356)) (node (lf 2105567) (lf 1062977062656868412) (lf 2105567) (lf 2105567)) (lf 878304194132918326)) (node (node (lf 59926403964941) (lf 9150548930943806783542) (lf 59926403964941) (lf 59926403964941)) (node (lf 778331) (lf 972852294088065032) (lf 778331) (lf 778331)) (lf 3309867) (lf 819747494782369808)))) (node (node (node (node (lf 1597573) (lf 1135001672419213328) (lf 1597573) (lf 1597573)) (node (lf 4362461229) (lf 963875880890449984) (lf 4362461229) (lf 4362461229)) (node (lf 1990885) (lf 765688906493804556) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 9887652990688889487364) (lf 9150359763266782461976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11658630518499585654812) (lf 1044940126038065160) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 13429734148749317144620) (lf 972885277557686292) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342709)) (node (node (lf 12550643867) (lf 1134992876326469660) (lf 12550643867) (lf 12550643867)) (node (lf 1663117) (lf 1062972119015325738) (lf 1663117) (lf 1663117)) (node (lf 13872496543863466164312) (lf 909834881834975282) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 963877533110681628)) (node (node (lf 125355869667460) (lf 1134999473396514856) (lf 125355869667460) (lf 125355869667460)) (node (lf 53332287348761) (lf 1044957723861254236) (lf 53332287348761) (lf 53332287348761)) (node (lf 8657838145) (lf 1062957271984472132) (lf 8657838145) (lf 8657838145)) (lf 117661972848726))) (node (node (node (lf 1155205) (lf 1116994970222805008) (lf 1155205) (lf 1155205)) (node (lf 7583834153) (lf 119860995424346) (lf 7583834153) (lf 7583834153)) (node (lf 15906709733) (lf 7305793435686459179020) (lf 15906709733) (lf 15906709733)) (lf 3457359)) (node (node (lf 1140973581) (lf 981901277200597016) (lf 1140973581) (lf 1140973581)) (node (lf 680003) (lf 1004421473555382284) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 1062968266563715092) (lf 7449731119) (lf 7449731119)) (lf 3383707)) (node (node (lf 51131384569869) (lf 6715389554328785485864) (lf 51131384569869) (lf 51131384569869)) (node (lf 43435743043599) (lf 122608834625596) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980598971) (lf 120954064437298) (lf 16980598971) (lf 16980598971)) (lf 981891932425502760)) (node (node (lf 57727112241161) (lf 864785692898099244) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033349713947) (lf 882780298318872584) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 1044956067614490716) (lf 3244301) (lf 3244301)) (lf 136352529055840))) (node (node (node (lf 11208417415) (lf 117654187327504) (lf 11208417415) (lf 11208417415)) (node (lf 16711688375) (lf 136347495825504) (lf 16711688375) (lf 16711688375)) (node (lf 15503777959) (lf 8707854071681992327180) (lf 15503777959) (lf 15503777959)) (lf 3375457)) (node (node (lf 1243008891927830546) (lf 1134990677303492632) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12027736546106338197510) (lf 122610042732564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255332435) (lf 1062940778772791334) (lf 8255332435) (lf 8255332435)) (lf 107214597963792)) (node (node (lf 1269903) (lf 9150368779262130241576) (lf 1269903) (lf 1269903)) (node (lf 133604958691475) (lf 1004418178778546244) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153060609606910172) (lf 990902974870536252) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 1116999921515298860)) (node (node (lf 102815948431499) (lf 9297996778346138517550) (lf 102815948431499) (lf 102815948431499)) (node (lf 1567305453124927516) (lf 1062924286098374664) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3522845) (lf 774704900767711248))) (node (node (node (lf 5033271307) (lf 9150287705672744402968) (lf 5033271307) (lf 5033271307)) (node (lf 32439015923739) (lf 860278797419986952) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449976939) (lf 107756703334420) (lf 7449976939) (lf 7449976939)) (lf 3178861)) (node (node (lf 14429905047) (lf 954858788983521308) (lf 14429905047) (lf 14429905047)) (node (lf 15637979273) (lf 1004418176765280294) (lf 15637979273) (lf 15637979273)) (node (lf 7986798647) (lf 1062942977796046890) (lf 7986798647) (lf 7986798647)) (lf 878297595049787416)) (node (node (lf 4362346513) (lf 9298023796645367906344) (lf 4362346513) (lf 4362346513)) (node (lf 48934106587207) (lf 1044943978019749958) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056415) (lf 7969885260326791331908) (lf 2056415) (lf 2056415)) (lf 981891933365026870)) (node (node (lf 59927477723149) (lf 9150449853951027707962) (lf 59927477723149) (lf 59927477723149)) (node (lf 1827031) (lf 1062924286635638792) (lf 1827031) (lf 1827031)) (lf 3162419) (lf 116559507161104)))) (node (node (node (node (lf 1204363) (lf 95663954444304) (lf 1204363) (lf 1204363)) (node (lf 3154452497) (lf 1116998268758130752) (lf 3154452497) (lf 3154452497)) (node (lf 1892547) (lf 882782497342373900) (lf 1892547) (lf 1892547)) (lf 3522881)) (node (node (lf 11610988683) (lf 783709905562746904) (lf 11610988683) (lf 11610988683)) (node (lf 516143) (lf 105012488208392) (lf 516143) (lf 516143)) (node (lf 16980484331) (lf 107759924707348) (lf 16980484331) (lf 16980484331)) (lf 3449251)) (node (node (lf 12550627467) (lf 1117009266290393116) (lf 12550627467) (lf 12550627467)) (node (lf 15906611403) (lf 122608700391474) (lf 15906611403) (lf 15906611403)) (node (lf 17249018089) (lf 1044942872669356082) (lf 17249018089) (lf 17249018089)) (lf 1116999920441557020)) (node (node (lf 88859811084653856798556166) (lf 783720900679024684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564384981) (lf 1062977070374420584) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 7969939306820854759498) (lf 3162371) (lf 3162371)) (lf 136353669906467))) (node (node (node (lf 1543577607) (lf 105559559241744) (lf 1543577607) (lf 1543577607)) (node (lf 11289920813158002606098) (lf 136353669906528) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892455) (lf 8560172032700990390284) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 1812111379) (lf 8043744270026546003992) (lf 1812111379) (lf 1812111379)) (node (lf 1728707) (lf 1062972117002059788) (lf 1728707) (lf 1728707)) (node (lf 131407344877742) (lf 120954064437268) (lf 131407344877742) (lf 131407344877742)) (lf 3539327)) (node (node (lf 990879889489084556) (lf 954857690277183528) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12322920488879339913230) (lf 122610042732604) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846250171) (lf 891820483057057852) (lf 16846250171) (lf 16846250171)) (lf 107213658914856)) (node (node (lf 15637749927) (lf 1116987273641574444) (lf 15637749927) (lf 15637749927)) (node (lf 121510733439131) (lf 765686707470549000) (lf 121510733439131) (lf 121510733439131)) (lf 3178773) (lf 1135043458626453624))) (node (node (node (lf 13745036271623) (lf 136347495694352) (lf 13745036271623) (lf 13745036271623)) (node (lf 2040001) (lf 122606687084582) (lf 2040001) (lf 2040001)) (node (lf 66527500754985) (lf 1062926485658894348) (lf 66527500754985) (lf 66527500754985)) (lf 3490145)) (node (node (lf 1237015) (lf 6862945485923151052828) (lf 1237015) (lf 1237015)) (node (lf 1035945575395639430) (lf 129757338238996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846315731) (lf 7969885243834116915238) (lf 16846315731) (lf 16846315731)) (lf 107215269134352)) (node (node (lf 1564823) (lf 819747498674798632) (lf 1564823) (lf 1564823)) (node (lf 8043744303020015894674) (lf 1044942878508122180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139105000063196) (lf 972892974139195452) (lf 139105000063196) (lf 139105000063196)) (lf 878307492130979886)) (node (node (lf 1053937981860438154) (lf 9150548926545760272430) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16980353243) (lf 8117450172732132589576) (lf 16980353243) (lf 16980353243)) (lf 3490079) (lf 963856087935844368))) (node (node (node (lf 5033517067) (lf 7084306412609045069848) (lf 5033517067) (lf 5033517067)) (node (lf 104466155389082) (lf 105012487667720) (lf 104466155389082) (lf 104466155389082)) (node (lf 8255266891) (lf 127550328553492) (lf 8255266891) (lf 8255266891)) (lf 3309933)) (node (node (lf 10330573015638421454868) (lf 9150404801462079504412) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1044953874094915720) (lf 1044957720237375526) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712130775) (lf 8117450191423830261802) (lf 16712130775) (lf 16712130775)) (lf 116558433378328)) (node (node (lf 12953329821) (lf 116559507619880) (lf 12953329821) (lf 12953329821)) (node (lf 103367511432038939215151174) (lf 108864469893190) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023615) (lf 8560199085085080240196) (lf 2023615) (lf 2023615)) (lf 107214866595898)) (node (node (lf 129753983303820) (lf 9298140900131284402234) (lf 129753983303820) (lf 129753983303820)) (node (lf 106390194929471084095537184) (lf 909804095509004300) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326259) (lf 1116985074618007568))))))
set_option maxRecDepth 524288 in
private def p19749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc6fa414789fa051a0e5c1870395073e0c381ce839b061c0e6440187da100216cc2b305b1091e14e8246834306140d0419f830a067a185c2b50615081e14f820684830624120464b853236f2155c2990555188601782c486970adc1a542d785660b5a1a4c2b706910cf61f9833c8bbb18842ee461f8c42187a308c6210c21181e31086068be718842f945cf8c42173a0a4c6610291175633085d48c2b1984325400f8c2a003a2fac6150be916f630a85bc8b6718542d945ff8c2a17fa2d4c6550b51194e32a86528b7719542dd46898d161a2231bc68b0c6d18f634f863c8d271ab435546478d5a191a305c6ad0c1519a635b86688b571adc2d546458d6e191231dc6b70c7518d635b86348c131adc30446018d6e1802342c6850d25194634286508c871a14321464f8d32193a2dbc6990b6d12e635384b88ccb1a94332459f8d4a167a31cc6a50c71159e35f85668d071ae42b3466d8d7a159a335c6bb0acd19a635a856689731a0c25c44118cd21042333c6670821199633284108bc319b420845df8cd610420a4c5df029117762f081488bb317740a445ab8bb20522007c5ab001d16a62d4800e8b47168c007459f8b3e003a13cc29b04f109ee14d827a87770fbc1dd437f87e20dfa1c0c3f107010e0e1f8838286770fcc19d433f87e60cfa184c2b506110c3615a830c860f0ad4183434d856e0d321ffc3ed07fd0fee1f683fa87fb0fb41fe4e5982f6396272ac1bd1ca939460df8e509c7706f471d4e1987ee3862717c2a31c5d3a060bc8e0e9c2f120470b4dd78562375a6f9c2b31be5083e153820e87870fd41e1430f857a0c3a125c2a504950a06151828084ff0a8c13f4365857e0d921afc2bf06bd0e461fb8390871f0fdc1c7438d87ee0e321b1c2bf06c50e261fb838887170fdc1c543c987ea0f221e2c3f507890f1e1fa83c685bf0aec16f4e41887639021aec2bf06b937461fb8dd09cff1a342754e7d81fe39ee32d85cb8d3e172a108c1a7035a114c1084e799b8606b422882fe9cef083405980708bb7176c0a44e75805e0b2a739c0db1ce3384c1654e6f8c0a18fe330863e8c071a7c3014e6d83a209fa735c4eb059639a631586949ccf03041644e6582fe0ab2731c181055939862e2869485bf016422b82de9cbf02cc05880229cbb005c20c81969cb7107c00e81aa9cb30fb42cb83fe9caf08ac11688409cab00cc7198e538826065a728c4511c0200440d645d78c42175a727ce4f0fd608c43fe4e4f845e08ec4a3440387da100a725cc6319a204c46074bb98cb61a7634f869c975b392c5d3cbad026a04dc5d34bad977204c45d64e4d88a211ca725cbb5175204cc5e94039887a00e2164c2b1005e036470982c89c930afc15c836e9c8f33646338131182939161fb850505b60e3a721c2bd0916109a720c03703fa065a71fc8d11322018c42f4e3d883e00740d6428385460a0a71dc03300a201c22f8c6150be138e600b801d00e1115622a8e329c6f006c0384e3587ee0eba719c05103590d761fa83f706b9115622a84530b0538c60e88280847f062411f4e2f8a6e0a0a1b0c2bf06c138b633a85b18caa16c2715c45103510a16151828484270a9c1094e299836305c0f58c32983707cc0f38c1a9b8307c46e04e27885e11aa712c0bb0fda1fcc11287fc9c47083c710c4bd0976109a70fc18700ea073a70ec2df05fd386e21782c8982306e40d98c109c3303b41c642c7805a0b1a70bc18700fe073a315c6550c55171632a85c49c2b0ac40998dd71bea384e31685c78c2a171a01cc039032d370e22b8dc29c23166c2ae458d8b1a0aaa707c3ed0b2a1002706c2b1058f10cc1634dcf8862373a705c2bb07ee0b7a704c51d0a3e160a703c0fd01b1381603f81cc8bef1a942fb4e03844208dc40d4245853a09122d7c5af0c49380621c81969bff00a41634dfd887237ee0fc8df9806e065a2e9c6590a671ab42e945318a6614c421343bd821e0ef26fbc61d0cbf198432f4147875211b42914145828a052c0a34de9882237a424d4df58182036a6f9c44900960b626f8c087083e106c0f1811b004516be35385ae9bdf18ec35b85c89bdb152c24d42c385620b0a6f5c4111bd319dc35286649bcf131c24b4de58a9613b26f1c479092d0b2e15882ca9bc3045c0e14ddf8c4e19ee34c867a9bbb15342764ddb898e11a22f5cddb0bd5169e2d3869309d9376e35286229bb304cc04d4dd7886a00bc1654dd58186036a6e8c50901ee0e322e6c16f02920ffc2ec86b70cad170e34285c2893b038c27981010a3209262e686610d41070e04180a280af11440e1824900ae06b224cc49d080e12626e5c4790935178e6ea85e28ac30a9c108455f8abe15a42b04dc983da3742318c6550c6118ce6e485ea8c5f1a9431945a18b4218ba003c007000a372a6eac6a50cdd374e35285ea9ba3001c001847b0399373e2a6849a8ce3111416b45a58b4a19c26e6c46b0816139a6e5c27109a609022fdc5a70bf5372635286768bcb1a9c2f2420d854e08326e3c6a50bc517b62fc86990bd937162c58595092903d607880f5004503ce07980ef00450ab615082ac9b8701640d646a98c121adc3544dc183ea07a467b4143829e055c0a14dbf8ae215a408b82828ebf36fc3c586df044e1d7a6dfcdbf0ed2088c3754dbf844a08ec36a42c585620b126dec17b0555) (ReplayFast.packedGroup 6 0x15e60a8805914ee15e44cd8b6b16f6079423c8de69517054415282a7151611a421f81bb03512a2e0a88059098e2dec18a832f16d62acc03f80bb03d2025a541c2c1160a2ba434c86270cf618942d2862d0b66010c561806701f22d9a53fcb0515b51afe0a882c1160a2ba415182a5054e1afc0d881a70352006420d81e314fe1a6431185f703722ca458980c117422a2c5a34a7f85460a9c0a882a5036206a420d81a70032078c1608b0515d229fc53d80c10596188c2fb8a9f15062a2e2698ef68d7f05441608b0515d2016435f8a9715161114165862d0c4a16f42d28469098e2a6c2bc831506560cbc53d8a8f152629bc03f81e91bb11afe0a882c1160a2ba415282a70d3218b42d986bf007606ec0d346bf82a20b045828ae900b20a941508b8516ee1a6403480670c52189407c80bb0d0a169455981bb04da0cbc1968b7f0a162dec5b9854b0d7d2e161608b0515d21a6403480670c4a189c07c85a50cf62d9e5b3815105822c1457486990c4a169415282a1037609b42858eef01762aea5b3c151160a0cbc18b8b9d16ce06ec5c28aed08f207945d08dcf168d2d9e15282a116cd2e765828151054a0a845ce8b679dde06ec285826c960b054415282a7037e38aa580c029059616bc0334afd81f20b22577c4810be2385a576c2a5054e069c00882a5054e394c0d4499b85460a9415381dd1336076a574cae916be10d45d0457983f615e2574c42f085a2d9a572c1bd1dd12b0e0218068954f01d404b4a7785460a9c4fcc48b0116078a4ebc47b0cc926ae240830a8c0b3a74302485b873629220d7c42d035d215e1cc839b10ad115e42d87d3072e217a0d7c4d30ae1016615282a708ae01640d7499b883600640d748fb80fe120418648f3888a19922b8c51309d50546479815102b22bb45828ae9158615c4553813d026223ec5778039038a29dc0f880bb0fad23ee09884d301820ac432a85bf0b8617dc3148241058e09c4580857915c915c65748aed11e60a8c15382a113ae071c2b8857915ca079c138899b1356088c403457985460a9c749457195fa2c1457685790ae223ea4ebc037160a2bb447985790ae238047208afd11f72c042ac84c70a9a07cc4e748f38af20a8c2b882a70542062c0c988f31bf639045728b0115da2c142ac8ae90a9a09c44b489d7043a27e247ac5c301a523ce5618aa7031605440ac82a705422bb409e8ae9026223cc47088f504422442479caed03160a8c15388fb03f62b9413888df043a23ca47dcb0515da15e42b882a7160215642a688fb043a23b277dc42b1bcd3be603a809a9c3f09c423d8e1e9def09c41204ef58c560b2a779c13301b53bc6222804305b13bbe2228e269ddb136c063834a9dd7134c2754e6f9cde0e0a774c2a5054e01440d3497b873225ea773c29b0a5219a2772c35b07213b8e29485549d5b008c72f8eac9dc3313c0988cb49d6f05e40548eb708053b7e0ba8edd81fe172c32d84029c2b162c70a4edb8b160f342004ed9859a0dc276bc4f901d6091a76ac295051e26b2768c3d3027525ee07184f307012576294829b0b12239c4ae897b1d2e13d430583f31da13b4e1e989849da312b43414e8d851e3a322b2c65b0cba1a7434485190aca132a741c16f021e0f3c74183fe9d9f038427a8246945f0e645174ecd826a04dc6004ecb81ee0e42748c1751d2121e61e688789d93149c7444ec782ea0402762c4f30a29269607080e313493b0e0708ebc9d83045409e40c9819603240b24ebf81c63af62c8817507363a4275dc11702793abe0758eae9c0b0fb41cb80e31c0a100a75cc5270aa917562ea81389d6f0cf431bc6370cb93ad607b838e9d6708e411989489c2b0ffc70a85529d13162c7444eb19cbe084a1e2c2bf057a0f12757c4f90489175e2eb813a8bab17543074e8d821a14a4746813a8b53010422385a89d5b074c2b046678b4a199a755c0970b7a18b2754c62d05953a9e2d286249c07380c0384ea59c2a0ffa74cc63d0cb5191e3238658850b0a140e882ad0296053c74c463b8c76195c2014e95821a0a3c74a4ea38b7a1a02750c56d04253a7e30e8e9d8cbe100a74dc02d013509e60b58e8f051e09e2747c3d30b161002731c59b1cc50a160e885690ada0a140ab8e8e9d333a3c2ba82849d2f043474ac52904f53a4e24281dc8c331a4c30c4e91880639ec0804e1b8b2a386c74046098a820f2225ac4f901d60e0a13cc529021a0a6c1e9858b02de0fb432b86590c1214cc349827b04f204e409d85550aa6306c03a847b09a6030424b86771ba617dc33281cd047e13dc25a8668895717dc332823f09ee12ac3344e8f83a21582746c5550baf175c3594e8b829e05740844e899c361002743c4ad06793a162bd838e9d07174c09d4e6d8032078272bce69058538c6025859f0c45388e29383ba9c37155470ac6930cb1381e31585de8be317c42f04e058b56195a701c04d009e05922d4c5a90bbd37fe0a4866c9beb00640384ded886a39aa6f2c4371c99373629383bc9b7b00bc7354c1b8aa610c42aa45cd87da173235fc42d1b991af61538e22893b0e6424e46bb83e2306a35cc0271c0d1ade2188de48d6b10c46f646ad854639b2355c2291cad1a9e0148e1a8d4b0a9c718469f8472380a2c6c2990b191a661588dfe8d1700bc70a4671890238121dec3ef0779198615986708cab)) (q (ReplayFast.packedGroup 6 0x7c26884350596188c31c80c306960e6427980e30c521a1431685c70c5e29b41f58dd509da05a429385870a32043c350869b0c2a052433483bd00f60ce423e830a86370b445d18435059618a434286230bee18b400f8a6d07d62cac56e804589a6171c21a82b10caa030427684eb02d2043c26c8241047e0f441dd828f01c2192432686030c22177476780451d2d0b465d18435059618a4342862d0b8e188c2fb82b1003e29b41688b8d16560624269831b172e2b7432a80c109d605a4095823f0bb20f4c27645d987ee0fac1fa8a49145a03ac4bd80ab0b8718f42ec431b97460fdc1fa8b2b09a618a4342862d0b8e10d400f831b0a86170c1b38b9309d60e6442d45c387ea2cac1f48add024e195218dcba31656134c27642d1974610d416586230c722a4c595401f95ba007c5b0802f05a218b42e3831b1655014e0298e0a85a30b4400f8b6108660b0a2dcc0410b3d007e00f816102a60bcc17781088663169c314431b81820362168c2d116e62af2168cb9f06362e5c5d18add005616e4198836916562d8406082d086632e8c56e802b171a030c19845b995ba00ac35f8b8d0dfe170c31485b88dff00ac5748b4a8d7f0fdc1fa835f017a0cc619880d914ee2d822dccdd706622d8218dc31b170e01dc5cf87f90dfe2b74099809b0b72170c35f47f9805a0c9c5b046ff9746079456e87f90dfe2d823fcc68b16551bfe00f826100711afe015813301b90c6e18d8adc891707bc35f432388420d9218dc323157a2cac2458b9f06360c7c5b08b970d162e8a245c323157a00ac1a18b1500ea2cac06081ef09162d8418c8b970266026c47a85b889170ac41918abd00562cac0608aa3058d0c8e59580c106462e7c18e8b6108660b221bec3f5124228ec1e78a4086f7377c6e7434387ea022e045848b061d007e43888931726007c1b5836715ba2e145b042d19546375a056c37d06f60cdc19a8dfe803f224c5c980ad170e007c5d040ad862621c200fc7f9003e2e340568b6116f62af443882d106562e7a168c077005a0adc21984790596188c315862f15660c3416883430dfe177a056c32510e1007e00f8b7b1579007e1fa835d08420fdc1af801f061e2e1c15a841d0036382c5bc8add17462cac0c480bd10e202b42a183e9024e224c5c9802b00ee034c2df85c30b3e18a40218dd716ee2a625bdc32d10e1224e44983931bb5224e1668b61174610d456e8b7b059102b64388add1bb22e7c189832d064a2e1c55e8b6108f200ac21982cb0c5a189c2de867b1b9612541198892815702ac056859e9bcf1a7428c4ddb8ff215bc2be8b930a4622f41ca88b89bb30cac438cb9707ea2e744384ba185ce2de245bc3f5116d234e06c88cd9cc213b2465c15302b60fd446583cf028221da438c8711193054c0ad814090e321c446988c907a62332469c3cf07a2234a45bc8b711720f3c4364b9d8aee15bc2ad4b85971a2e8c0618b7f886a0b22310c62115472a8c3164b7b81822caa5bbc2f516c125b60168ef4912707d456647f991260fdc3fc825d142e21641fb823504c226223fcc25d07ee09844b68b77046e1fe25bbc3f704c220f44b6c239047625b2449c3f711860fdc449888304721f325b9c32f173d224e2c0816307ee06ec0e28aff04262a6444d8b7304062af458a81f91126086c4614b7387ee02ec3e64b6b8d0a19ca555cac1035e2aaa556c0c115552a7e55e8aad085e2a7a5b3c5c701b52a7e5528ac1155600bc26980c10596188c31686290bee171c54f4b63848608fa545c4691516019a5afc6250b4a18b42d98445008611a41198066968f2ad416f8aa896672484594c3cd123121e623c843314e5136626c8529048121c6438887910e52c767538468962706e46ed485790ae115a586c42d0ae12c2613781e0960b012c0cf4aed80160b62574c1311ba92b96289846495b703e41d74acd80ee025a55dc11907912ace03b847906152abe4cd81310d2a17146ea45e5888a11aa2d1c5e50b452a8e2e380d883af1424765411f83ae047c13f4a9f8d0a2a6e1208655152f0a3c2764a93818e136c1a64a8f801a0902545c227033d27fe23d849a921327fc50083cf12112a1e12085ff0bc101160c28079008a003a541c3b3069929fe2cf85be94f719ec6e74a778b8618a46eb449788f6125a539c2cb1bbe125a537c62b1bad266e2688ddc8d7f11ec35a41518176025a02cc15115ca016435f899b004e0094551499b80b21afc537802b14e51afe02c899b0d7e266c02c8329150e009c566499b95ca054235fc029005e29ca2bcc219045e2762151c4c703ea125a150c44508d1016602c81bb02a101662bc82a3054e054415281a90836069c00c81e300b22c2419482a3054e054415281a90836069c00c81e3160a2c4c5768ee903fe0a8453d45ef9c3e17bc2dd8ef880b3016435f815115da0a9c15282a30352106c0d3801903c63ba40ff82a1064e2a1a150c2a7054206e47128327155d1afe0a88aed1dd207f435f8329150d1afe35f832916391afe151832916c62ccc0dc84c704e2259202ccb0516be01641948aba80b32c140a8805916ee0acc5948ee9152e061c57681e5054e0a940d3803b00ea02ec55385b50b3e030456d457982a22b9435f8a730d7e29fc0dc86bf14fe05441608b0515d21a64313867b0c4a169431685bd00b22a0c2bc8a8b1619) (ReplayFast.packedGroup 6 0xda42b7857d08b60c0c291846b0cea18ac35382e309b50c0e1b4846b144a28fc1fa8a390f3e014c32083690cde19d433986650c561a1418186a709ce2bd426d83cd06322bea26dc3f7145d0bb626d823f06963b5c27c8e6e85cb0304035405387ee116c48c842d00a60b7c17682e514562bc428989190ae236f4062457187ee134c484405395e62464216805308260da422d80c5037a00cc0cb806b09a603042b88b3716aa0ac401785c30c460b2a2e1c1890bee19941208271161e0d0c0fd8b6d08f22df22b8c45b018a014c2098af3037a01ac06084d30066065c59b82f5145606bc34686910bee19ec120857104e22c3a2b8c1e5068607ec5b68b7d08f2373a029c05300d5151e2fb81890cca090423a8b0880a7014c57981c10ca2246421684d30cd617f42fb862b0d1a15c451582f51cea2d52035c3f7121100fe035806902d600fc01e85c307050da6222844706d228ac2a3864c807704d42a7803a8a8f11142238547123119ae1218b21018208fa2a3c651005e111422383691456110c2208405081639ac288854705ce2bca2a3c02f059618a434284ed1cd612341fb83eb05be151c33586031642177e01782cb0c4617dc060823f1d9e0b222a3c3f705be151c59b448d87ee298c16f8a5e86d31114223845b12320da451d891501890da622d80c513ae111422389190a260e4c2be845b0ade148c21f848d0bbe21c41b488bc90e3234446588708bbf05840a9810904c209441728e3315e5123615c89d7088a111c48c8513080a102c27586950b8a10fc2c085770afa199c27080c30d720364320802b087a07142ef84271bf6390418e848c93af116c0628445088e24642898405081613ac34685f7087e03f4320891514760b945798b21038203045b149158a2610142058dbc92132c8416f8aea8ccf0fdc57b82df16dd194622d80c48c9b0bbc51d464187ee2a3416f8a788bbf0fdc5a341c1838238ca2e7cdc70b59150e2a184a68917020c0ef447d8b422bb2207ca9f15610fe6333846887af177c31582c2818b0f5c19680c487af012455243b5830e10ac4eb40c595b2031456f8ae30a9615dc2b78557076a2b7c00f858102c6131c4e78865043208ac4f389970376084a1dacad9018a2b7c0248aa5003e16042bb81630ade054c0fc8acb0aba15841568551098e28844f3822310c90316024832f153e0c9c558404980920c540624309826e026a062c0490686007c56f842b14ee2b1c0c3847b018a2b5c1da830906ce0dac56a8ae3159e0adc1eb43b580920d0c5638adf15b22b8c1da8311159d031656f8049011a007c2bb856f02a6056c2be839315c6148c28980c515b204fc2ab854b14da0b3452340c595c6144c1a18ac708f6061c53b842b061203141b48ad5056e134451640c5959e0ac41638623018a2b22184c343158e10ac18c8acf005a0b2c23d81ef00ea00b418443d789a2381c16343b58562122c6ef82c686ff09c42a78908868f144c2168e6a86130fd431686270b7a19ec04d849b0547049c2a183e8825f111c02081b7033d039e14e84f50cd1039624281e0809301245698325159e00b400f842f0596189c33d832b15be11e415140c5831219942698ae28173167c1a386648093023400f83f702a6056c1f58ad915a6297409f8ae3056a01dc2168a41159e00b416586230c5a18946e3862f0b6616f42d28a6d072629dc024830d081e11f423f80c515a20b7c1768ac514ea010405c81b70b3e389c03481a101ca143428885cf01fd03165718ad9159e10b401682cb0c4618bc03b808d02a6056c09f839300920c3423f847d081e10341848a770b420ad419b80e7018a0b6402182fb14e90316216802d0596188c16980c50b3d039e56c808d02a6056c09f834106e21932062c0e7085a00b416586290ca21a1452e83eb1592031409784f309d504be1c086410c7a1774335812f07f20f5a024ca77085a00b416586290d0a188c2d082b514ba0fac1d983b5159206242698eeb0a1a1444332847d060619b431f891506fe0e0402482d6922b0fdc51383cf122929de1fb8447088a2b1416f8ad094db2b8c56c801f0ade15f41fa8ad70a460dcc2898a6d14712906571801f0ade15f41778ad70a46144c52082cd14db28fc1e7891e94830fd41668a38817300b409780b90129173e2e78566868b0d14169859e94770fdc2238445145f2bc416f8b54945b199473f4a2b87ee2be416f8b7092330fdc58382df170123d605d8b0091270bcc54a487187ee111c222885b95f60b7c5ba47f987ee0b7c57d82eb00822a5237fc02d013616f475446bf890a129a326c3b30c9a04dc565464d87ea2462324c2c516ce18b21eac6270cf618a4328864907ae0f540b48549015919260ba8dc501590c6e18d83f714660e5c51f431b87ee01ee1cd8a2e807713444668dd4806b0e6c515401f803e01ec1948b60803f01ec5b08abd0636007c1888b86803f007c1928b96803f01dc1728b79056600d400f80f916562b740c480c1005604cc06d85bf0b3e00ec0258aff038201c218dca9900f62d84177801f172603f456e42d186be0d7400d841d1c1501ee03d802f15b901ee5d18435059618a4342831b09a213ac00f8ba30636134421a82cb0c4618e456e80c306960d0416882c101f2142c1cc8b931c6a01ec1b843bd82ea0ce62c883ff06172ee428c407b8796))) (q (q (ReplayFast.packedGroup 6 0x15b42ac84290f3e19c426381f50e7a265c39d89551c5230d46138bfb0926082c6eb8c0b0c46189422385a508ce138c3324671986635246b98c911b82375c0d5862319ae371c338479f882a104c10084be8ce304bc18c8bd700960bac6a841ab882a104c0d5455d8466200414a87d4825715d42b6832d0aba105401b812b03e6079c338822d045606d40dc879f19da33ac2a788648f3f22dc3cf82e5178519c60f381f30ce2070c6848d0518e2153c09a88ec825700dc2ba856d065a157418b8329082a04ac26381eb119608ac0da81b911a23364669854b10c9234645b879f05ca2efa465c4c7065a15b43388997038633cc2a58cf8825704ac4844871919621c449c88d0928725b433f49398aea15b421e8559127206d44a184c7139e19d42a68e47145723c44d6c1170505250e6098ced19ba31946eb81310c5a171c32a8cc8927315d42b685591233252c4d688db12320a3c15686a71271234643888cb0aea15b421e855911a206d46058cd7199a3364263802d139e152c669831310f2333a468c947098e2342438c871119610542ba856d087a22dc2ac8943037228ac263879f0ce928ae5d78bf717c62eec0168dd7026218b42e385bd13af036c006809a928715b44a5894311b626b67328e4f1275250e147879f127121c646585750ada156421e8943098e251c4e781b9116e2f345d48871005a0c4c43c8bce916f15d42c0856d116d250e2ba85810ada35246b98c911bae188c2fb88d103722f5c22a82431a26245606081e891a3252c49f88d107ca0f6c4a288db128605bc32548d1992230cc0a28d6b0266236a465c5750ada0cb419483170aba232c48a88d10aea00dc1408de1050524664a588db052624ea48ac909098e251c4e781b519a6152c66c4909882a10a46ad8cd71a9235cc6488d13056a06142238dd709a6030431186650bee12041208cf704de0b92465c5750ada0cb42ae831706521054465879f11a319d44688703047208dc40448d18ce2252c49c828f11b5232e2ba856d0aba04ac2638947139e06e42ba85810ada21c445bc45504a238ea438cbd90a962f4a095c4151ab635245a68b4f1ad635cc648802f1bae1e7c68986230c5a18a417284d3018217dc31786390b8e1a1467b812b01b201fc2408045061919d64e789ad0cea0a2473289b890db135c403c0410c4618b43128dc70b66169454541ab841606ac00c81de8f3f15d414082830416021c0ef47039cca19d411c87d7100e0a3c40b46a782960a0a33ac8f11daa273a339c10500e119c67278e6512e61fcc119893a8cd70ad457745ef83ee17ba333c1751c090ece28083b28ca310c4557464d88562c4a325c3cd1d9119060b78ed088ab3ba422a412d872a04b231dc42f1ce917660158ae88b8700b416545718866372a1f0c1ef07c115262808ee48a1b05bc74742c785620b1a273c1870ce1136e2cb864a80d701ac57f44d7885e1a62246c4c7128d0f8603a847b03990f5621a82ca8767109407a802305ba0e3a1aec5091d690d261e98e1a848b13d41224081810602042b0431f87ca0f841b141a984a6098c0d44319888e067a181c703084d0bb605484ad067d0b9604181e0827305bc09c42e382f23b6a168c231047620420f4c4d3047d04b62c881750c7625ea095c0c315050356599891a80d7116c06280d5160601ac1958afa81ab04ac57b803f03d22bc422d82d1085e0b2c311806b15f62c1c26880d515ea0acc1b484790cca062457540d5807e0acc1b48343063e2b9c1da8b0280d700fc0f48af108b60b4421782cb0c4e19ec31685c70c4618e4317812b15ee0b8c52f83eb05ca01ac57a83b306920d3420684d7061a0c1c03e832f16060f5406a812d015a13142a4849485cb0b8c7798aa883d307a41778af8825707a457c812b05de2bc2095c3f705c607a457c803f0566116c21782d102560d7458384cd1cd60b242858ada82570b2c31486850c5a171c31185f715d606241a082e314be0fac1b38afb160e134c09542e381822baa168c02f018907a60f48af1085e0b0c314868515d606bc58341e983d20ca455441e9872605840a9815b08b60234024832515f604fc179813314f2042407e82cd10d901ae1a18ae706222bc4217802f05960c5c3168aa90b7a04cc0f48ef880a704f42ac83e8807f00fc2168918807f014c166803e80a701ac33383f706060b7c26d82b1007e014c32086a70c521a14316862308b60314013891905a20b8c57d406b89b60ac402986410d4e18a4342845b018a0b940358919035e0bb2181c4db056200fc02986410d4e18a4342862d0c46116c06282e5004e24641688b7505c6199c1b7839300d60bb615886a70c4618e42fb82c901f60bb2171c36700d606bc51542d19232171c2fb84db05620b9424683eb07960dc41a0857100d60624095c6551cd60b24276823f025604b402283d30bb100fe01f845b00a60b4417780c50c8205840a9815b1456042407e8325065204fc45b8b7485a300fc22d805309b60bfc15880530c821a9c31285a506d20fdc16883af0a1606e471342d188b603141728afc807f2464168866700a619040dc803e85a30fdc1fa82d0807f15c422d80c505ca014c3208027091a0fac15b83030a16144c2868a2b1c6a03e417184db0d4e188c31686390b8e16cc1a5834d01aa043c01f43038ae20fdc16f80530c82) (ReplayFast.packedGroup 6 0x15ec4a387f50fd61c9c1768427059e29fc4a0812d068215d42bd84e094ff0e7c1a883888abb1d542ae8a79884e0d446e84a778cea2252537c813138a018c75f4a6d87c6256e2ba856d0ab51e7e3cf89c88b5f16bc4e646a78d4e27021fec17501c20ff22c6c4f512b50a46148858c94c73a947714a5f81c6162c7484a53821a205a515c39b0b22100a1fece7d07f903de07b824a927b24f44c746758cea08b411987c28fcb03ac1c047258fca23a2391c997045621922d1c0e10b961a7408081b90339157640989a7139a251c03ec0631d8501860ba85951276294c1cd87f51456018411987ef01c23b0c4db855d1db901860ba85950736100c32b863507da1fac3918725126e3adc05482ed053a038476189b70b5626740258edd00c202fc03e85a28fcb23c411587e4927b217411589c88feb1fd4119893c94bb1fec119894494a708b411c846310220e6c5154a4182ea05c43fd493b8b5e08b449d45d38ba60ffa4c5c397131528ee4ca822b10c528be318899c945b1f4411788ac89570f4c14984aa945705d432e41e78af2079a146c58f0519282e0708e9093d303841224073887601ca4e7c82f045e27a24e5ca1f115a286c4e1c591136d26fe2798382936f05d430249af8b2a100a4cfc59507f51816767839b0c0924e62bc81e70d13204c27bc9391371085e344821709ee26e410e899e935b1154150465d8b2a197420149a18806196c32b86030c6a0cfc4d089be8b6316c403349a38736164408082490a29268676789a2901726bc11d880a933b112458242d185a226da381c9a10476201235dc7030d7525b60b682930b191a2610b84f7128d175e08785d71d7106ae344822d03551a263ea823311b51a1e10a8687128e204c10f899e831f06540c7868892bb295c46a839714a5252e1188233107524fe1188233108524ee3ff82331329206e119822d0fed15e62bc82310466086c40d493580960c62484c863045e287a44bc1750c95085610a8233043608b43f64195921206521a9c3530045085e10b8231043608b44a746ab912e290a10bc6ab12e6085c4aa467387361f42058c0b10ce524664c0822b10a1178e223812f0bc611a21fcc44707f1225e45d839b147918de1178a1b1416287c0bc80a90b220cfc31b8402842b225c3fe82151041225e10c822b12a915e62bc8841042e2082355c229042a27620cac1950d561ff21a7c3db069e0db22aec0270ab9223e2d68066902f13d40708dfe8d131a244a3481580a2013c12548038b2205d41cd84028f3f204411c89448e070e6c1cc89c28d77225c4e58397138d1a9e49f823910191a1e34382210472200a318c5e90c6237ca343c7eb044e24d2248c17b0921132e0b984ca8ceb1f1411c887a8ce7020c10645fd911e08ec3e245af9d66205227bc4f7044a08dc49a44f7927608844ce44cb87361242264c80d047626c2255ce591bee136a248c5971d3e136a22ace2d00cd10a64dd8277847620520f3c1e7044e089440441e7933a08ec401412b8472118c40a4073825601cc0f341e98616100a0d5c2390fad067627a8518813b196c27a8de6813302740018098832b08bc1158972831f063c40482370fd5063e11c823b127506062d7869880e715d42b68559031e10e421e841500e607d40f981eb186235c46a38c8f19ea0b941378d1109a603042fe4073887210f420a85750ada060434380730f3e08dc4e78675052628aa039cd711a8e323c0178195139e251c43c89c10a9608d46ac8d69064230c4163862d07b616f41878073012d065611d82370996252a0c0c5750ada0ab40a581810f3e0a0c38141818ada0ab40a7814b030210e420a85750b0235c40ce8947112a204c031821f17aa267c0ca824d08aa19cc1418e6d0419067621c8c8f087a351c2b682ad02ce399421484a9099213dc2a585451bae188c314868504ee124421c8cf5035633540c285f7087a351c64782b116922d14214824d1a22134c06084ab0cca13ac0f482410cae0674200895c84ef323c5a48b4504ee344227bc94b0472205a13bc0c109a611ec0c384c9005e0ac42a585451bae188c31685f7095619942e381e90482195c2e884f70caa036413b84010cda038409d8149016e2042343c9ad1371132e6b88d47191e152c0178dd71ad218b419683130b7a30c45668d5883cf063c0f3428d8996146434e868683cf15d42b68559025625b435381e703e2105421c828d18b6341c11686bb05c91a9e09586a712d91a2648c89b88cbb197434484ca935b24ec11c88088d4f15d42b685590d4e273c33a82830296045c15688f1052626e2353c79f0aea15b411b823910120ab435387028bfb090453785fc92db10e46b749398446267a48cc235102524261188233045a1fca468c20b097d232e53f80da8b9f00a42aec041025e173c033428d8ada0a3435d8575135a1572146c8cb132e0a344b248cb846215747328977051a258245bc02f09a637b2438c0e31d211e7e2ba856d12311cf61d485228e7717dc12046bb8aea15b4141814b022e0ab435d822914420a5448846bb932e0a444b9467189a60304120412b831e04aa233cb1d059504ae438812b087a119c0f981f10d76310462f8c070356375c6098623036a371c3cf812f06322ebc02582eb188d119e21e8467036a06e433881f51c5206ac605467199ae22dc5eb44678aea)) (q (ReplayFast.packedGroup 6 0xacc1a2485783122a1a0b9c1731c39212e6ef82c2907300cc4074429885228fa418cd63036a3342415c10302c9206e4c889870732221a327c64f0c4d203e21d8196851b13d4231828c90173b846b145f1890217c427345ef826217ba404c80911160e5444148098736262a3fac45311a11fae21c82588fb724dc4a2887b1d8625223ecc07f13551e7e10185ce8eaf068c136473d805237b22e7c1b70b9d1cee342872589a213b22aec42b0866361a27bc02f1bd905b60b6855d09ed0d7e064835e8273043c1e78138885328cc1cb88bc80f701ec21488b882e70aec15c82fe82db15740b9816d10e51c8e39182890526240a391ca01050e24b2381c70305120a4c483470392660a1c50346dd9d2a183c32f850c8343012c0d046db87e213cc6ff46d18da21f6c147883085230a4474a46d185120a4c3ec46bb894a38420f4c59109e60e540f446a98aea15b42ac46a789e620aa33ac3db06ca0dba320c39713bd18de1cd839913b9186e07c88568c0b2f4405d8c2c8bcf04dc3f44207815e081a2c9c3d314c50aae2c982aa8ba7243c4f9828f1439165e4ae85d30b2e233a2e9c39b073229322cbc3951185158e2c88593143515760bd816f02ea21aa28bca2112220a3c4fa40f5871203d227bc8ab02d2243a030c4f700c204ac12e819489ef098403044bd872a03ac19f4429872a22d21dcc2bf05720db21a9c2bf06a5077e00981de85231aa4771406180c20a442bc812a867f0f3c08785cc8523018414842ed87a6174c320429184b61a1a030c2ed052201840958a1b045e2172176c12b046608c41488061107d0a46148806104b624f2148c25b025608b40308a5c848b00dc0e1409d9b8238a2030c12b00c2091404e825b12110276122809d00c206c427b812b0772273c19f87d1108205d41cd885105da186c1488a6d10c90bb62b182ed10b10cfe10084a9045e05e445689cb14560e6c32d84bd0c6d0916030812b048a096c49f42458b2a04ac1198231013a01840d884f7040212a41dc87c9104e1b6c41c86dd02ea0e6c0708ec31456181476e80410cb6195c01386030ac618d40338245145e0cfc2d680c101550ee612d8060813b093c030c4f70256146c2ae80610b2e04ac28b8591013a1ff42d1882e813b0e6c2c88201095208ac25d809d0772257a04ec39b0b2208ac25d80a912be195c4db863508510186095851b0b220804254822d046619d43f781750736018451584c70139165e3e8822b1111145e4be822b109513de27b812b00e6388412d85170f1608bc3754517846208cc36f42298a2e1e2c114873e8a2f08b4118872e89ef01cc095851b0b2213dc28b8e210b2e168c2fe44f78b2213dc71085970bce1a9c2fec6cf04661cfa2f3c6e504661ea22cbc709045a1bca2aec24d031d06ae0d587248a3724ec51d45179c421dec116872a89ef13dc0eb82bb1c4113de15f8e2089931c8c1168233100112fe40d8918897705e420141779bde25ea095c177102604ac25d817709ed12f62b18a2e8977096c09586868907052c156447f9cf60ffa1d1c2cd06e50e0624184a685a30f940a2426b9772145a12cc44b08e5079e20e8421097d05de095868704b6079a095c2d100e61d54710812b0af60e0423f889504ce09644dc89a70746271413589cd1392204c0bb8597072a0ee420143a38746146a23fc9c90ada15ec23f84710e7911fe40981710eaa38844e6839b1456196c23f89c5049e158c4d3447f937a204c05484a902e2273451586570c6a0cfc16787551c4215ec53f4429945e0cfa1c0c2d113810cee65b84c719690bb62ba857b06a21382168c2ed0f3e0b42176c12b04c60bb43cf847f025612ec25e80730852202c2fe833b04b21c0c1c08395136608ec407438189ea0e0411d817b101e26bc1dcc5630cb50e0614e859507da15d42548809136605e40548eb701d626bc180865b0cae18f433485ab0702042c1dc8341079226d223fc2ed0f3e12ec25e80730af617f419d83a70a36132219dc55d04761d2c21342ed86760bb21c4c2bf05760e2219dc26302550bb607c833b0d761fd44d2879f02ea16541f6812b036212ec25e8073095226bc76e865b0cae180c17689bb138e26a43ab82990476124427c8eaf099a1fac33480c104ea1cec2d642ed81f20cec35d87f5134a1e7c09581b1040212a40ba89af0cb61a74301863d0cae165476e83ed0e060bb414e89b709ea0674122812d1d8a0e0c3348461126a030426885e70d0a17ec26c84ec86771fd43cf812b03620804254837505db05d42ca83ed0852202c38184f51d860e6c14e80e1135e26dc76e865b0cae06145178041004e1a7431a866905da0cec033819d0a2a133c23f86d10b5a118422e86648feb093c09547eb8d7605d44d28e911dba009c033803d008601044d0479f84b604aa3abc757084d1d4e3a98426825704ac0c7456389f203ac2ba857b0c7a158a353c4f301c60e5c0ba84031d22196c0dc8de68b4705d41cd8a2b0b46196a07ac0f5071d158e1c0834109c104ae12e812a8a370d4470c45178a36158c28b412b84be1a9c095879e8abb1b4c213412b94ee12ec25e80730fd605d42d78a2b0cb61a741cd85910aba29bc11c812b101e13cc28c455d8b5e0e6c0ba8a2b0cb616442d1839f0fea08e42ae47f58da629e440247eb94ee05d42d78a2b0cae18d425d84bd00e6) (q (ReplayFast.packedGroup 6 0x196428686c78e7208e43da434984b60d22253c71103ae1c5a13cc25b04f20d2638782390e3909e64d488d1091e096c13c8743094e0a14396873f051e14a41a48738894f106421184a684f326a446884190846129c14281e504720abc3de86c70f0e09e43da49ab857a0afc1e283c3029617f62b482ac845708ac2fe49a991a212942cd82ad029e156c01084230aea14dc0f08560934b166c2418e2e8e331c641e883d30f591c6638d83cd0e311e2e38a83d30f351d2e62c80bb17e51cbe076838a8dbf0e9427fc4ff071114f636f853d0f1608cc3a5818b0e5d0e9e15d82bf01da0e9c1c5453d8f1608e436f4535857a0afc29a853c823304641e2474f8e2a1d3c0a249a1895a1e323a7c6e301421e74119874e933702a43c6498787360e5c4c387a109fe1e5a4c5c2bb057e03840718976930f0e4c1cb83890f2d260e6df8e6492fb05f40a049778ee6075c3cb497587c60dc24b9c28f052125ae5018a5714b61b74497496192a6263a4aec3d302de3a224a9c7fb044e254a49fc39b01c23b1a43ec4ab0fa91f0e43e82270f85241649e82ac920705340ae8ea1055921fe43f8239046e1f222d7c4a30942109a28dc51b0b5d20ee11b883a91bf217411a8a1a890b388421384850ac1220646f88888e4722041cd89828a2f145c391890505262812391c2870e451a262bc868891bf1f4411a88ac90ff1f0c43f823b111122f60a785609087240c45e8239046e210a45ec863046a287a13bc8bd11be24fc13b495790a2260411a8a10903708e411d896a9013202440d47ff92ae089c3ff494f83d6080c23d831900120732410c1b51042303a4a5c0730701077624281dc928310d473348218a2606d460a421d8d3e0874410493d829e084a10ec21f043a2102410c821046a2762339c67310b919d6019818b00e103c615d82db01e219d249dc4d3048119d61c6835b084d16d633a8372839f09c454781ce83bb03940ee80850425101e0168075012e16d42de8dd30c5a073420382ca917700bc73948af9b6236cc2a68d628c8f149c0878646879f05bc1e784008a130a7427a866c86f739c406b40f78a1203da16fc37b05bd22ae02a85608c6707b424d86331c2d224e086828f0275175e1e885d68c8f05bc1e78e0f0c8e0eea422c845100208ec4bb4845846e08e4422430980ee0c22448c24d0359222e44588af0fa608ec46a488b8fa6235412d82391115216e14e80e10bb91f2e3e5885b112208cc45d44bd8b2212f242dc8bb0316220411c87ca8ff310cc21784351b75154e21784351b65136620d841508e50f8620f841908e50dee6e88dc2847f00ac098809a83df224c5ae837b003e10bc062802f0596189c33d862d0b7a188c11f8a9503de2e0c26c8ab90aa60f8458845538066054c0ad81f90282070a26cc89316ba0dec00f842f018a00bc16586230c5a16f4313867b03de2e0c019808d00ee0f8458884d915f606f4199854183f6203a26cc89316ba0dec062802f0aa60ac40c2859f0ff2012c5ba43e191262d741bd801f06d210bc1588187090219942a08b9a83df374c4498b5d06f60314017801f085e0d0c18b831503de2c4455c8b9907c22a9c1138496847f224c5ae837b003e10bc062802f0596188c2a982b110b608fc5c18343062e2c4455c82d7830e01d42cf423f91262d741bd801f085e031401782cb0c5a171c4498b5d06f6031411f8655164d08fe42d8b9b0a8218a434286230bee16841bd80c50aa6007c1b4889316ba10bc53583eb059213ac58684ed02d214445c882e716ea2c9c16b8335066e136411f8a53048107be1a18317062a2c4455c81ef17310dee4498b5d11560dec5c1831712750dee4498b5d11560dec49dcab915b2154c5cd8dd70c5a171c06d813116850dee455889316ba2e6c5a18435065e2e6423c81f306f60b2a455c89316ba00a449d489391260bc400f4893912622ac1708b7491570ca455c845b018a00ac1938b99017622aa49dc2fd152924d6755869890b70fdc020804310b518662e18e690e49154e0608b268a83134c593434d89a20d32090c3d302de385208ec12102390aae2a986190555048e09185410505047608e80228c13048c304453d87be0f0a29cc5390a7a109a1f8c3f307e20fb4513491987e60fbc23c83068be31684778430d88f20c321c1c9af1d320e0a2eac1870be1160e282838e89bf04342ea8e94893b05c4031849c8167083c2b080b30359137626f84dd0b051406280858309be0e4227ec16b052a024c09d4139852604e227dc4fd09f6109a488c4f307321462487c0e3073226fa3fec46d0ff924262ca84ba8ffb11bc298424789323a8c04c419b8336091a327cdd70c9e0f623f6c4350caa134c4664223844a25543fe822312e50896484823b044a1fb2484c94f044e1fca483c0231cbe0144109490392ea1ffc11d899491a30af415c8332901b2034468823b045e2702406c80d1075237e431822f139920364288231101923464d8894b142122f64dd893f143d22e6209841b094d22d61f1855e81bb02840a240d781ba001406b48ab8086131c21581b91359220e14488de90e723844bb828f12c11c8e14489308ba71c8c2e9486b804e0b2a3fac431133519460158650890f121c3fa45638b1e158a42cc50114fd152601483d487af03c42a442b785620f5a05cc2b7017102b61f980ac868b) (ReplayFast.packedGroup 6 0x5e04981c5002e0afc15c80971b0a0af46bd8d8b09a2350c04d854119fa031c68d409b812e0ae46a182bf1b0a05ec6c48651192d025e15e80971aaa025c15e8da302f600b421a82cb012e0afc15e8d9f02f618b42e385d9194d025e04b817b04f2024c0e28e39056e094471e409782f601dc01682790b8618b42de8097013605ac31486850c460aec15f823f061232e46588ca3045631ea15bc077005a0abc15d82bf1abe353c6458cd11cea030c0c28e30818f031c13882410bda385a13cc2790aa5095612e853c82f7024c17e817a834310d42188d8882f7068412a8e4102f60ae415e82bf1b0e36846d68db1115e154c6d985710e7619f213cc2fd012509560bd8c4f0342095428583e084ab0ae461d8c53086a0afc62582b71cae13aa0bdc1a104aa09e40bd42b789a2314a0bdc2bf1896024c20f817b1c92314c60081c10e66134441084f684f309540d08e4104f239243998e490d8a10bc15d82bd057e06d46708ce719be338c6748479088a134415b42799c7a05ee0bd809284ab116c0d08419055e0ae415d82bd057e35dc6bd8d85187611147208dfb1b1233f42ae84c704aa396c10085d509a2362a12ac2b919b606d439f41a183160682116c67b0ae108ae26884ed0c7218bc2fb8189018e2a4c1208eed068a2a5c3ec84de83431b4c3aa823b044e00743a2417b84a238e20b8c58b05d9050e5af84d6827710cc34c40938276024c0a1801d0dd6088436a4143812604ec11b86ea8277024c11a8239043e00743b4409385760ae417f813b08e2116c15f86bb01261ed437587bb097605e432d869d033a1dec0eb81e90f51024e049813a80d30604034409385760ae417f84710d76116c0a1875f01261ba411387668127024c11389090ed6196c34e851909de13cc1c4876481271bb40b8830b133e200c04986cb1cc61bba0b8c4ef09e60e24372414385760afc00e823b0dda1ba40bd89af0cb61a740ce86d703ae07a4372413b8d9e1cfc1138729023308ec00e40b788920682052c77d03ae1eaa049c3cb07a60f3408c4021853a0a7c3ae401d8a7a008404980b7045a04ec1a4822d0796097c070817101f20a74121801d083e0aec15e82bf1cca1aec12d856b0ad215b40d68abb1206084c1c880a507420fb420086570c6a16ac0a1873f00fa1eea0a1c2390e621cd439b87411d0e0edc096413b845a0974384825b04721bca05bc53d004208b4126825b0e5608e43bd40938a7a008411683cb0456024c09d80b7050a0aec15f81430f2a1e243be87b901520a6c08681d70f561ef42ca86668287050c13c877904aa1b1a13cc28f0a5205ac4ae850d0dba123c32c81c90a6607fc046889282870a143b782550e3902de09d8093050a08b40b583cb003a107c15e82bf04860a740708279016e1dfc3c283f30152143432b85ab0216043c3c183c90ad215d412d82ad035a24f205bc0e1053a05ac1e5810d051e0b8c3c8858b0286173405b82ec82870e6c1cb87930f1a050c3c742e3851e0434070829d02d60fcc054885b0b56052435985d10c1e224c74a808d039207fc2478ee30b12162c3da427982d61e543c487b907e602a4086885b0cc63a043de413b845a04ec054825d0df904ee049822d0276097412686f88277099c142813b021a097437d426787da0fcc3c8413b8276198c12e870d0a1a1c1a09dc29d04860a140b58425003a1064211841f05760afc30885dd01be03ac12d81ad0276097437d83031d2a0e440e481eb8af6083a09dc70d074e1eaa049c22d02d6109420c8423083e024c3a6875b07e602a409d82550e8e1d4c286866303d6216c13386f483d70af415f810f021a1d4430487488277024c241822c812708b41e5823301260af415f87bd052a04ec3d786090f0e1ed4294895d03d61b7209dc16b021e04ec299865905c61ed2115c53d004209e4116825b0b36007420f824d055a06b40a7822b0425120e3aa82390e4d09e629e8e63050a008411683cb07c61e3413c879a88c30aec15f80e101c61de41dcc1d70f4d09e63c080a9053604343ce87cb131616544c385cc845b1ba4375822d04be1bb2116c595079609e4366816f0dc2100432f84ad07e60aec15f822d0db20a6c1dc866d09ea13cc1fec6d703ae1b921dcc2bd057e1494294852f0dde1b9c2cd8483079108b62ca83cb04f21b340b786e10802197c25683f3050a1b4c1dc822d0d9e095428486d687730afc15e86090dce09bc1e5852d0a56093436b859502de100432d869d0c060abc12e86cb07360ff44db819d13d2033c223846110ad09e637083f307960af415f824d0dae0a7412f86ed0b2213d437584ad04f2195c334852515761b9c29383e70ddd09e62c8880307f61b2c1ca83a70dc9008629e802104f20ee437142798dda1bac13c846304b61b3a13cc6ed0dc60ae415f86e906da0eac1cf86cb0dca05d40f441198d9a046437340218a7a008413c46bb8d761edc2ca87ba8d77163c2c887b487431ce43db87b50e0e1e9c231849c82870e8427f402184b6007420f8891028600842118e650ada36fc0f0820e845708ac095414384b60284732856d003a107c0a1872c84f314f4010801704f2023405182850692062c4d5870f0e32007420f859b0d760ab42ba814f0e5b224410947198e8608e43de43b987520ee2387c71902d61c3c449871d8e5a08e43c3470f8a66))))) (q (q (q (ReplayFast.packedGroup 6 0x864ab881b10761fda00ec87f1101005e00b853d012208ec04986d3002e14f4048823b046e062c3674017855200740b58093002e00841d480910ec6096c11087328127024410d82330462007436a40918042024404982690a79024e3758091045e026a048c6eb0122025c71c4091814a00840b58093075a024439f80a70f521ed438484f901d608d4763801d0b921da4300819a814b02943bd40a7804205ac02e8093075a1cfc38480630dd5029612980208137062c3aa409784aa00840b582a9012e0eb403780c6812f00840b583ad0125024636f80218122008438a8091014e00841f3874e812302940108781057e0af430480970136024414c80bf0b2200840b5879913160cfc4cd86e2812f0afc15e8609013602fc2c88091004205ac00e80970f32262c3b1833f015e1e3205fc0210f350246053809107ce049c05f4091814e14d404d80210122025c3cc86e30e2a1c043cd899b097a09443b94091819e0e9c04840cf80421c02034c02900d1029e010878d00421e6c0b5809b0f460afc15e80a50f0218243cc83cd019e0fbc2c386570a4e029c04b8669095a1e7204bc299053e025a067c59107f502a62b9855a814b029405480bf80421d3a052c3cb013602942c38529053600840b580a70f360fb43c680bf0c3a19b425b8763003a0a2426d40bf8cbe0fea052c0a500421e8a054c021014a1e8c09380210f160084054816f0f3502a613380210f1a029c04d858701521d8c00e80bf095a00843ce40bf8b0e14a414d85670c3e25b2054c529053605ac25b866d0cbe0ffc3cd40a58a6a0292053c09b00420aec15f80a8814b00843ce80210f3200843cd86bb014a029a054c4f309ea25da053c0210dc50296089852f07de0a6c04d802102d6242432b80a509e6029a052c0a50135029e4d08668814b0fbc0bd816b1212198c32b817905760afc05280a70cd213bc1c880df0bba02a407440a7895a03a2052c16b1212195c27a8669095a12bc08c876081371eec1a2801d04761bb2048c7a902f61b92047c42f0c761114703402180420ae415f89748043026c1d58021011e1c6c1f28388811f00843dc80210e0e1edc374808f01220b8c3da40918b0e05a423082ed05760af415f80910f5a0f6c1e283c3021605542b9852507221b6c3d340918b0e05a423082ed05760afc1f78527021e052440b866d0ef213cc1dc408f81521e42010c08f014a02fc01080a70a7a02443d8816b07a6162c0b783ff0cb61a7430185cb049a1ddc767893f033a06dc12d8736814f05ac255402182d60084255853c80430aa400e8e49021e03441268021014e02a43b0402182de05ac1e9858b07fe198c1f6885b0042033a068c2a9003a1b540b583d30b1605bc1ff866307da0a7c18185cd10b6038c06840e985760afc3b881d70f1d034615d82bf07f9033e2e680e30615023e05280bf0e160244382808f0d95024615c82bf07b60dc2047c16b07a6162c0b783ff0cb214cc32b86450a4e043c6e684fd07760344048808f01d204e406740e98d8205ac1e9858b02de0ffc32c8693024e0abc061813101b204842aa8c1b0b7e170427184790c7219942cf867b069613c407482d50706378a068c16b0b163a0c14980cf803a1bdc1138708817f0ae415f80bf01a21bc205fc2b9057e02fc068871e817f02fc2e5865b100502fe05282b905760afc05f81d701a205d42c5816b055e0ae415f86c304f21c5c0718ec701fe009c1b883cb07fe196c32b863d0d3a18d4487897b019e145428c84450086030c2728dd50b7e168431c86650b3e19841a68305015612c419e40bf82ea162c0b582b9057e0dc41e583ff0cb61a7405f893f07ca1c4205fc1750b160fb40b582af05720afc30180bf019e044407084f513d2067476780ff0a2a0624060842d036e111c02080271baa0dc42df83cb1b8e17dc33283ff06320adc32b84b31dcd044615c82bf0e2203461f28370819f13542718514817f180c31e816b00ba024c0ba897b017e03fc070830a817f05ac02e809302ea162c1f682b9057e009c1b883cb07fe195c33180d1017e036c2df85f70222033c089830b056f13d44f4893b0a29044615782bd057e18241ee87130d861c4408885b91d9d034632283cb004e05ac15e82bf1c46033c30483dd0e2609e43888ee70a3227a442d8ecf040a1104060803d036e067c06d85c50bd1033e0b5805d01260e7c3d240a587120adc15e82bf014a043c08687b30c121e22052c16b0e1a05d43df859107120f2c1ff865b0d3a18f42e586570742033c0688e49073e1c3405287bf0b2205d436483ed02d60abc3d5890f06921db400e879505320b4c2d58ec7122202a405581b9111d0d2614f8348874305ac0ba859107960ffc32d85cb014a03fa1c4c2b9057e0dc2052c2bb057e038c07080a486931bbc05385aa868b1dac3dd82270dd90c2e1cf8774860702bc370427985760afc27984f5094d04860b581211c2a05d4378409b82d6026a115c5370ab505ae1158303072609e4185879702d6261c380430b872a1e8213cc39309fe099413c8796860708ac3cd42ed85320a7c00e876685c712b43c842298b2a12b4114866c82f708ec113817a856f0f941f1872084f31e6c1cb870084570e4c72442298cbe0f3a0bdc01d0ec905ae15d82bf0e5d031e11480168137005c0f28093038a397204bc01d0ec5) (ReplayFast.packedGroup 6 0xd4037884712f2097411a8a0881cf01ac0f783f7066e0cd4084800100f608941f28153021e039c493839b10dd043e52a839b118d039e1fb83eb07ea162c28686570cc6187c4b6810f118a22fc4548527049a039c451410f82de0fdc1f583f50736292c50c810f049a216c4f7415380d60fdc1f583f5149e23045248a511246149c2c3810f02d202fc4f6824d142a0a644b682930556185c2878668800303e4061803f05fa007c1b4842f0586188c31686290b42171c32182d9073a00042898ae282130e4c01f856f0afa042201ac3f7006a289a061c32301862d640a3c2fb007d030e1c9803f0ade15f4061810985fa148a061c03f05fa030a01ac3f70069030e5b4827d003e0da4216851309d61a3c2d2830308d6030c5b4801f0a260fdc11c845681872da4216851306d209f4275868f0b4a11ac0d8825d108502e617e803e815b01ac18981ee80a7105c239403f807e06ec0b185810426096c0c58938807f0cf401f8161021201ac0f7805306d60d9c15f8b68807f0cf40b0803f00a701ac0f785770ade054c0ad83f500a500fe0a3801f02c200fc53880b9157d00fe03581ef02120d9c0a380c5005e0ac40b0801f030a188c01f8343036e0a7c0568b17171e030c16b40ad828e007c0b082b1021201ac0f78367030a188c05681b786d22a845488a9d14fa13441da418589ae0b1c54e403f828e031400f8161021201ac0f78367007d02e626b80ad8c4a16941b4864c807f00bc0db829f09ae188c31685c70b7a00fc09880db001a030c11f81f7171d00fe31c862f085e00bc1b48a6116a22cec5a98b3d156601dc23c84d1018618646ea834d043a02e427b80d90b0e15140b48129030a02b401f41b7950a2a442ec8e130c750426084816180d60cac0f74109828e15bc2be8523067a054c0ad813d06460c3c0b08109028e031403581ef0aee15bc1fb83f50ab20fa40db85b5083a078a0dbc01f07ee02f419f880905fe0b3c01f81b7150a0b1454441e38aee056c191806b03de0fd419e8153027a15bc2ac83e905060c3c0b08109028e031400f83f7068a16d426684210692078c10b82bb01820d2a0f1c0190b02058c2b7815303c60ab43ab821286972c7c592851309ed0d261fb8172868b0fdc00d8172867f2cfc1628b58867b01ac19681ee85770aec1628b1f15622d942f78b0a858b0b14169862d0262171c53886b9156d0aee59a82bb16fd085e5a9834915c5051e0a98147087215bc15682f9042d0afe59a8acf15622d943288b56842f05840a9857d021209b4726824a828f097c12981470b02058c10b81fb0ac2024210bc58102c6085a0a3c1630a42097c19182bf04a610e42c08147042f39441098216828f056c2b785770ab20a0c0ff806b03de0fd40a9815b027a0fa4285856f067a02440a384cd03aa03aa19ec15302b604f41878345067a145c42286d1067e02ec552434996622e9456085ef16310d1659a8ded16a50cfe19e80bb156e2ab45608ab101fa2dfa19eca891bda2a82198c1b510d90c8e035832503dd0c663e787cd072a1f4a187c30f005e00a453a430f959e009c54442af805e1882035c2af059a01ac15783cb06e50c0e1b48ae485ab04cc45d406b855e0f2c17d82cd0ade054c0ad82f9003e031418782d503722e740a082ad00d60afe2c081630122063c0fc856080d701ac0cc801f007e010c15782cd057e0c0c20742d59502062416a430f837601aa185c323061d0c16017837a85a700bc32442b986ee37ca15bc4d3040d04fe276840d1b9d01ae15b81b1038e071400f806b030a0b4c16a8041057204fc5b48ac1060710bc47a413f803e03141e5815b02a604fc2bb856f081e0c0c2ad82be860710b447a42b9856e16040b1821305710bb615882e389a6120404742b9838e0f2c2b7832f006e007c0a9815b02820ab40c581c30572131c34442b98ade15dc1e5855705722e9216ac01f06d203145508a89150210b4158802f0c761a2c26986230c5229c410386650d0a2a7423a84ed087607f42a142d3859a0aba15fc3f5156204cc05d87e90fc20f343f142bb950a03f459f42b78afa058412582b7055e0aec1d483ab04d90af65a98eeb16350aee1e583a3055d0ae62bb815b05060fd45a88b2d06fe2c5a15bc56f02a60ab2157c2af079615dc2b782b70ab60df215bc2af07ea0adc594891a856f0fd41e983d114690abe1e588c881c7038c76f429f8082010c01f427d89a62c7a13cc11102e109a627c87e484cf004c00c808700e20414415425591320e6c4ed422f8e4625fa01ac03511660e544584035872e00d2112c3e300f5088e26984310a9a11ec276868d1ba617dc0e7421d81860d2a103c4350a960cc470640b781c2038c05b407b80f610a2005c46f08da03aa000c001001603620ebc16b04fa04920cdc4b7040d02de31880b6802f005c242417b802e16ba0b8c0171d6105ae00b8538823b005c08e4139802e241a090c0170ff9046600b84fa8227005c7564111802e3882085c0170d7903fe00b853081e7005c0794023802e008a075c017084d03a606084d310ad02be0b780ae81bf05bc0b840d18b22168a067c69f0449031e00b8e5e808b0fbc02240bf853a205a057c58b0b25029e0c3866a814b038c2c584f313463b1c2a7847e813709fc0a585fd0501025e141827f0912122a049c57b0ada148a048c21d0445)) (q (ReplayFast.packedGroup 6 0x38a062c02f01890a060008efa847b000411e427d8a760a02122c1f9048906de2c781b6828707ec0a1422b8b3608aa022c5ff008902961ca80a484ef00a449a42678b1e1592095c0010255095e67281b51b5d09260098df481bf25fc4c280df11c508ce5f581b91b5d08c65e981b91ad108a66818bef1b66362c3cf8ce8844b202411780f5071a0b741a9421d959a3a8c6f1421b843621cc149828712d1086e476888311c102be14780ae84330b6c16e80fe842f3b4c47142158c7a12d20fac64b12dd07ce2c58a0a80d701ac2c180ea832b21640758505032907c65ec8bcd176a22dc5e241df8826106c0ef819683df0e6c1de40478d16011a0f1cd731a9232444a08d1283bb057402b82128283050412540f1876603c41eb41db8a7e14ec00541c3913a18dc4f141bf8b1e14620dbc5910b0e2962024c04906dd057e2bf815f071d02ce45c894b0165061600c80110309065616d845882ef0d5c1ad83ae82c70cac1b9415b909a0f3442a415380920dc20a7ca3f148e0f4c48f41418a0e140c075412f8fce20dc42f86dd10cd047630d831881ff05ac08e83c6816b13d445140b1882a0b92051c2fb0745027606680c6810b20bc3e889c310b902060dc815a80e7174c32e851680c3021405a4041919a036a000c00103ca010434340018162010404081e5000203fc097809d1c02004c12f806109b2084c48281e102ae07ba000c1e50102010405882a7007203fc09780a30066065c039821302ae053c12e8000825f097c0308213041e24140ab81ef03b903fe02081948163010404081e5006e37e410a8073082a02c410781e10386260c0c740418102079413180610082083c12d8578812f156c2b9845901fd01060f2826300c2096c0c680410102025c2bc821302e2053c7604097810604bc04b811703b504be1098157029e0cb40a040a3810204bc0b1821702a607d46b780a31a91010612d81c70081058e5eb81f51751054e61880a3184d04be0f981f1175e316c6098c41014705dc10d8152808307941318061038a098412781bf031a06c40408579036e09dc1008213041e05c40ab815d038603341a0804103ca028c04082170af20804097816303c630cc5d48c31184e10cc2f141639082132c42e412f8af208040f282310466209c41f8ec3073604b40b18d43107a0e7c406404183e607c462d8c5f18262ebc603842d025e010401385e30bd208cc2d84217981607d466b40978106025c0ed41bf8102079413180610af2084c107815703ba38bc0a1408f85660ad46a6408183ca020421c81bf1ca2065412b8e4c810302040dd808f028a0f9425f41ef8ad20a0a047c1bb042a06ec04081ef03ca023c0d5414388761afa047c1e5042e027404784c90b360ab40a5859b049a38bc2ac848903c2004c00c8197082606b2047c14303ca00e412f824d0a36370c04781f5192235245a68b4f1ae6344c6a88133008d023e6188c33184e2fec61a8c1d1852124c15884e30312023a0a1c1e5007207cc0f8829518b6310460384c9085e00bc731824d1c76370c5d78c470372050a10bc80f0022004c12f824d00c206b445c859b134a0ab407288bc83df06ec0ca41e383ea02ec5eb40a3859a2032040c1e5006e06ec6fc8413082a01cc0408687031e09344c181ad05ca22aa040c0730146020434341b7836e08c451641b78f9208cc456419f8b3215620c2c01b02710326064869882ef054c11985ce82cb166c4824163808200a403385ad0b66371c316819f080a1a620b0c9e10736227a0adc42f08cd054e0208447037200a421785e308d2086422a40b9810a02e20a8c16b0785051e01585c50b76275a094c47b0c65046e01f8022821f046c0114109804a0542023c435005a134c15980c11bae250406286230c5205a46f681290bee1a1448a824109da038429485870aaa0a4434982d7008e176a073c4d1043903661928d48819306e42238806818b195470983d481870e6c2c8819d049224fa000c0011c0502e60008266815b00041af406b80021402024c00109b900fe00080c8806b0004704401f82ca0006000803f028e0bf400f8035171601240568b94809301ac0f78049065a2ada056c0c3085e18ec31686290b8e1a140564035807e00040a382fd003e29a4061805d07ee0fd41a08b9515ae2c94017863b006a134c311862d0c5213dc2fb85c70d0a011448a86551d8603840b48a4902ee0402056c0c3005e0b0403581ef07ea0d046ea872506de0a8a01ac0c3172a25045924001807e0bf400f803500020de41bb80c3018a18ec31686290c4a171c34285a5067a2aac06180c5005e007c21783930ade15f429180b91662030406c80db073202b205cc0c3058200bc217839307d60fd428984f70606133c26680b906de299c18d8a25147e28e4114837a8173030c01783f707ea0d9405e80db015b04c415e403580d607bc01a80ad065a2ad2056c2eb007d00d605c803f05d6007c061842f005a0b2c3148685170206bc5904001807e00d4073800105fa01ac0f78313003e0e4c2b783f70afa148c5c48513149d000601a80e707ee0424000807b017202b4532801f0726030c16083f707ea0314017863b021e188c3168629073617dc3428a4b06de2e2459183410089043e061842f06d218ec164847d0c4500d61fb803504c6097c5148979046e282201ac3f7007e) (q (ReplayFast.packedGroup 6 0xc5406e84a5036e07ec24780f105b6091c0b782e7030a0dc41cf8341025a2eb405d816d02f604d4039845d186104b643488e7025a23920c2c21702d905be1b988e3175a02ec10b8c4c810b12940db81fb0136097c24781991b860bfc1c9832b062a03740c281a506e20e7c1a0815d175a06e4042823900c60af44674085810a0a5c0d1816f080506960f58bad0f96018c0d241eb8fba08e448e415d83d608e4494815d10e907ae3ef87c1025a1f8a0c3c231175a06e4151407d8fba1f2c48d807d11f9061617f8393036e091c0f5816d175a02ec10b839f02f604d412b808f186a307460b8c2b186230a40c482e282f705ec5fd854f181105b60c2874b02da02ec0c38c49188a315461e8c0305da30820f5c8dd10d2270c473417b82f62232078c393045e202417f836d070e03c20d2c8291386213a0d1c849095a0a320c2c2a7174e2f4a0bdc225132505ce19a895e82db2f0405d8c1882bb23a4155892482a723e410f88e881ff0e541cd889a818708e410f89e08013002413b40b78a2613a2026c1fb065e0132039cc35175230c46138c0b085a00a4198404d809a062c01040518a2e086c42282390da101360c58091031601441d483ab04da0a941cf819108760e4c24781eb034a068c061832b062a1294168817b06e216740b68153068212a405b804d00e502de0b6884304da00740d281a301fe02dc0c282db047621140fa8970816f158c0ae80b711bd05762488403025a0a5c50b405180a2062c04840f19c8a0d440bd405184a212940b18051013b0cac0a24093841a055c0ae809c80a310ec0c5819100a2024c12980f1041d0146247826d094207ac0d181a501d6030c17f817305be0d64028829883d707ac125429985320c3c18d8a0f147a08ec427431b912e1f2a187c84d141a08ec51b425184c23a2c12880f1041a0242125c20d02ba092a16ec07704ed0b161f280dc857f23641e98876857b059c20181e9052e230a054c56b01510aae0318870851b20b43fd828d10bd03ce079824a854732ec14fc13118a90a665098a450476215210bc21712fd0a5e231826682b7276c4298227148503560a2815b00c62eb406a405d82620172149c26500290a4612880148513247447b822111c50a1623d847919e1095e5e680bb184d09560178029176909265ee80bb1875091e3fd87d5100202bc3f841858fe61fec43e880082f313d40f7415b82b6213a0b3c17902de1f02076c0ed06ba160c0d6410f87ca0dca078cdc305fd0196014806480bb0cf43098296809b086c28b805d08c601344fb828f1445030e08f810f04fd01c609a8c0480a301441448a13051e27c202ec21b0a2e118c381405185120a4c14389fc809f00c461e813517f901363818912806304dc0988c98802b0bf417d803104be0052018c0c3002b0bcc027803100e20954197832d048e092400a80f105f60134028805d049a059c0c281f9041906160c282ba82cf013c0188071009a014412283730abe08340b3825684ab013c1248015014203c601880f0848f013c0c781f9053108de1b78373007e0f6c1b2422581c626320ecc7c3111101ae742806a832b0c6c4288a3d00fa27aa0c2c3370309059e11786ab0472088412a881e82a331340988cb2828f05140a841398aa204dc12340f1825604e4343404f85f60bf4027825f018700cc15540b7847208da052c1470d2a3baa027c2f305d60a7c02e80c303fe00cc0c982fd05f60af412682491c7619d402780a5057602dc07881671b0e34bc65a8c4f1ac60c3c6d940f182c20a4205bc2bb01e2059c0c284c712a61f0c6cc8ce7016e3af20c2c95f131e3b0c4444167857607244048225045e0e2c2bd837305a20d3c1f18195068207640b382c512a5059e15f898e81e306d40b08ce919b6331c72580c518c502960268e3b049200cc0ff81c900ba0a140ea8185022215ec2b686a901e23994156816705460294404880b054d029609780a504720474148c83106460a446978cb5061e313a052c597106232d4627813101490a8e16e880905460a9c19d84c718a204c46b242dd825e06d423185971062392c16e42bd84da0af404840c380ba00040c7824d0fb6146c06189a71392225403e881281870004061433d8262051a187c1310189030e11c84630f8a20440618804857b00541248071027215ec40a4053883a014a0a8c12506aa0542155c0930492005409c8090846f08dc41f429f8556097c14f429980660a62144c90112420a2448542a791ce0a9c47542bb857a0aea155c015049200cc41c8e3b0cea15042528e77009e028c19582fd05f60c3c03d825705550cde3e189531d861fbc19ac2271299095e41882570646153c181c303044208e441243239b6606d4674431b844208e440e431994621274428430f876639140bd430390ca087c4f340a38656028a16ec463014b21d44988925014a24a216dc8e9132e263c0578964859f23ac4c889990dba259a162c39b054e2214323888c825f04bc11c896a857f0e6c46b88a70dba21d215ec2bd044208e441142bd93ca087c431416182c2088411c881f10323b0c3e341618ce6087c0b042bb8ffe2652155c9810fee089c4a842a791ba3b0c43442a39312265c4c78a5f111104460888212853f00cc2a082999c7639dc0484015802a38da14ac597023a08e4404429199b606d46c340e3872e) (ReplayFast.packedGroup 6 0x9c400f81ca806b0bf45de8009036206cc6338065040210e4726851f08a200040bd817d012e327c0088cc508662b8405d82cb04ee101c316807718e616f46578e43041602646498121009200d4093813702d60fa465f400985fa2ef40008097193e0044662843302ba302405d800882bb00040be8097193e004466284330596189c33d81c71bfa31cc649847b02ba0cb465f4181838e01920bec097193e00a403ac075177905ee17d8bbd012e327c0088cc505f2005c6614011812e00420b9c0bb02db10bc004409785e205cc04b83291811025e661816d098e10ac05d80250002087404b400980122c020bbc017193d05ce1798bbc80eb01d4071c1c501c600520b6c327198901d603a82f3193d025e1888cae80eb000417e8cc3085e01d466284c702e605b40fc8c9318e6125c33b8dd31b8e372404b820118ce06f471d817584ba02420b9c2fd198601d466284c7085e00041658a730c4e11e433d8caf0932324c2a88313197d01d617e8cc3085e00040fd81fd18e6324c60480750dfe04dc1958cbe82e336dc00b8bf282a705cc3f740178052005a08bc1351175045606b8e611dd5044e08b817d12fa0c8475d4105886a13b2081c153193903b623d8deb092d019622884390352393201fc0710381007e2f5813a801b056c00f8bcb1a7a320c68a803f184a003469182ef1a6603f409881f701ae17042db80bb013100366418d15007e30940988d3d03ee10cc64186ff001a01dc16a8d29062634da030c0fd060900fe641801f179634f401f8d3b038e37f4677847b0652348c219806105d2349a030ccef00c20be469940618086000401380fd10d6019416486230c5a00346e985b3039a087c561403f807e0ca4691403f9a7a007c5e58c83004e005e263842b0002005c2048a72803f007c17e8d3a803f071400a806d1a7a00cc08281071a660184665817104020bac07684c70856349c6418103000201c412e8e55035a34542298113003e082467781ff092e19dc33f8dd30c56139c73a8d29063a348a00fcb2f003e084401f811503f234b46128377026224343ef823511c905c60e28071034d01861758d27098e10ac59781b5054219bc6e985a11b8e025c15c899d19de34b4100806082df0004246416d805e00b4604408b81160cca0b3c18b0029042e401839b04d5010626980c10081037606e810b04b6236a051c94701462512090c121033d058e21885f90bf617dc33d84110d1a125422e84e882bb154424d40c789ea031a0adc3270021019e0338e2d0bc905460ad8ecd02a1056e6458c2d026635820a9c1311881051e6c684c71b1d03a623c80e882871fe40a18d950862364a0a1c42b085a365a032c18100c901be037880e8113032c04483c1061502de21680b6825b229413488c2823713d435340b589e602d2063c0c7067103fe2898d4680372fb40d98ce680230044131826100350046008825f01fd03960838014802303fc12e801081c709740c740b385620acc6ba409d885e0272054cbeb01763132051c59501c5027601480c8812f06d44a7408183da088a038c24f052101160178044802f00a40404011864e01c400b801501460cac04e843b101e025c054824d002239e4057c20f0d0d027603880fe812f203c0a1801301c901c6193801b84b6062c406832b06e6005e00d809d06560bbc17d82e705f20cbc00b8097036206ac0c38bad037202bc0388c30812f10ec054800104b61a1c28d80b3012e09340cc811a8167050c12680b2823b031c20140978b36025a08dc937128a270c43d410b8fae08e4478401b803603fe051818e8153256c1c0401b8036062c406401b86560b9c17c818b087606340dd8ed90036127c4ad80a908b203ac0bb81711271006e21d8143003624e204ec32f0139039611580e481bb23bc478823b0fad031e0ba816681733934029810a81470c9c037409384ba0052030c0b900c2046a042c373004101be00b80a3010a01bc12e8020810b005c0e2801480e7098c149404d809a0474113859680b30c0c4ac8997044e200202bcc8501fa2f3200bc32f002d01563e882210f8d01360e1804d01fe2282026c1c30c6e190200bc017009a0be40b14017809a0be400b825f009a005c2528055086e123c6f28259065607ec107814504ba093404d80570f9606540ad4057845e05bc123405584b6005a00dc0850125005e0638265002d00660ed8282802f005c026807303f6064421b8091012602140104017818e0134039832b01ba10dc0cc8059062a094c7158451035a015400b801b0032015c0c1801f025a09f40a38020825b066402c8451090e075c01a40f1812203567458212818f01cc026843704b2379404881fb041d01ce0e3804d865e013412e8072815f04cc09b8c8e810b042c1ab80c7041901ce252804d04be096c12681fb013601cc19580dd010a02bc1b9839301aa2eb40c38e3f057e0f4c031886681ab23fc3f38877126624ac03181f2815f053c0c387e7047224ba042c4a5091e03c44cc899112ce02bc475407d8472054a039c1fb0322021419580dd094a06dc04d825f09460c5403980d5072601f41b8839f068205745d68187037206cc608813719a901f603e8bad0366069206ac2ff06e604b403d82190f960e6c06a8187123504b61b98233106206940968239123a06cc5d6412d86e608a42a7885480e7)))) (q (q (ReplayFast.packedGroup 6 0x11cc2268e4d0322047c35680f302ea00260ad81c70246002c13f808b000a09b415482830ad209fc21c8473089a10fc72687eb05f20c4c004890503bd008e0068bd91a96359c06080fd055d00260328e2f04de07940c8811f0d5a03d402680590046359c0d0800880470174629854d18a1002e0e3815b0016004c04381ff1c01002e0ac815702aa052c0e3802304be148428e800b071e108411b80208047055c0aa8439038e00540ad805308e6393402d81110d0e06446f881fe8017055421c81c702b6097c08c85210a3e00d4011800b02b20124010402382b2055c0a584390aea112c07584e103ce02240658333077e02b408781250d4a04aa00ac1c50126038c0e2803f00960bcc00a82c502b622d41328033000a01b4033802303a60242033c01501f2039405e82af0122210c0e880511a86352c17e80fe807f00fc071815b065a07fa025c1c5004100fe0e280e505e6021201cc13502623162016c54d086204fa014c4350182134c54d40258a260452008cd1b1b16350c6c484d31bb900266b28d0d1ace03a46aa400582b600141318265002a094c01f8011198200a4016843d001233042168bbb1922320428581b9062232b401c8271004900e66608bbb037200e40f2843d085a134c053802598e237ec60380250176012c1708ca48097010c033402d888a111c6528dc318c900a6008800504c6099400a8bbb007e32740148cc10012324464084d3000e0cb465e402999822eec0dc8001193a05cc6034007885a001a002c02d065200b4002801102b62eec6488c81193a00a402581e503f201a418b8cac80d331c400484810102188c1ea404b800a00440ad8bbb193a00a401f8009198210b402581bb01923192025c15b002200fc0028bbb193a00a40048cc1085a00040dc89490a2632dc1738ca500860b2c0348623014617c2016c011007e056c66080051776301c00081b9017600b4192816d193900b66038c91001232f42af81450a9e179a003c54f013100160028327038a001401c803f0022002466081670126041c65b8513108500160e280e5038a00fc0088009009632dc6408c91198232740a184d30a263bac6f6868d000a00b42fb8241180e001c1378c711bf607e4058404b80660714037403f82b600240088c8109a6071c01f850b04ca00545dd873d05e2327201fc011007e0bf45dd403f8022071c21c8e4d18ca11cc2278ca5009610fc0048c8109a60be465b82f1193a1524014873d0c4618b42d085b305b20e640d98ac280230024008803f0a9a020c038843109da39a416340718022020c03a8071001210c41898c031cae1ada008c07500e200441888bfc802301d418880b7193602cc03a803f00e62edc05d84c700220c4c64c40b785f202ce059848f007e00242a6807100620c4c03a4031828a157c0188373124102ce188807481070024269807501060c4463b4083881a00040048431007e153403884d317f2250c24d407580e2002401f854d000210c403a8083081a134c24d8bf9128631da041c07100ea002401f854d000210c427686950d2218ac33d849b08f22ffc1638c9480eb002401f854d0002020c2698075001211e40594075801200fc04184d30a9a0bc417782e1086232ac6508ca7098e111405b851300e902ce21880b2810701c4004803f0a9a00042188bf918f211e403b849b0cfe19f433c85bb0d0a16940418c7f098e033c205810917660bd45728c7a819f02dc1778c7a81070bdc5d9802506120c9463e4071865a01c2040cdd30bee020203fc271025101c618b8009007e15340008431091e157c03f81f901061d640678409081a11e463c8ca906523254276820700e21a32067c009007e15340008431093619fc31580cf09a603b41948c7681db002421882c2819f00040048431007e1534059c49b0b4e19f2040c4d3039d01fe18b8009007e15340008431065201fc269808109da31bc636822d0d2101fe004803f0a9a00042188c7718d2212c4ff4073838a0392038c0050a8d00fe0598071191200fc0048c7509a60c746428255040e04da038c0b300e20ca46424071807e02cc5da807100e607e4635807f08f2000409d86231ba60734100820303023182039cc8f0652005c642407188f20ad401f80b3001231d42698189086201c40d881bb038e318464784c707f101c601c8c8504aa081c039403f816600dc0048c7509a606240008431038a01c4089813919120ad401f8e011caa323c63084471bd2152c039c32d191900fe09c8c89056a0714059800918ea134c0c480010862064c0fc8073012631ac1758c87019e03b421f8449007e3182067c4c7019e02e46474139862e02ca089c1c5016611d423c847b191231ac0fc82e5048a044c00a413786423232059cbfb026e321401680b3001231d426982fd05f6323c1a38c8a826f0bcc059cbfb176a02cc642800918ea000421880bb026e0b74644413789a600941038313191902ce0048bb500022fec01280bb01660c4464440b388f22b342de86810d6a0c94646409989da39a426b409797762f245fb80c517c501f64aa80d113a101d65b5846480d7030426988d280cb0ad4059403582be01aa00fc1b100f900460fb8138801301d40088cc50012330c04b8176801300040088cc5012e327c17e8bbd001206c40d98c6700ca080401a8c091bfa324c639800d08f6) (ReplayFast.packedGroup 6 0x1aa00cc00d003a15340028131085a013c60f81890182134c1898c39056a11e402a8163088e111448a8c0d186e090c02b400f8026007400a80050032002c6a28c27001a342c26980050182062400a8bcd085a0c4c6a082b508f201dc2d48ccd0376003c34b85e1035e11146a182e71a7d00661888325003100760ad800500b20364002815b00b20c940814013801a002400a815b000a009400e82e106220c942af8145003e00c462b8bf11a6a369c6cd802b0312030400940318a9a131c498401f9b6a315400f8da4803b056c00e83251ad500760068431001a002400282ef064a35846b480010a260072012c00d001200540ad80050286002c0188bcd1a1635246a38d45184e00940c480c109a6350c18982e71a82023c69f847900ee111402885e08063001400a800b02b600240a1800d0062307c620854d008100c6002801500160034004815b0062364c04b8d8f1a42062406083131b020ad403b80510d2e06bc6c482e71af2010c4654031800a0024006801f006235fc1898d8c80630014006801f02b600240a180150a9a00c40298313006e345a018cbdf06262f6a00fc1f708f201dc6e78ea3047d0036004801502b6001401c8035001a352c6ca8d97188604c400f8017879615442af8333028a00c418083930fd224c449689170982131475b400d800a056c004800d031203040268039028600d473a862d00be00cc002815b001200340c480c1009a00e40a180351cea18b402f8063002e317a031c13105a5017e15880271ae2317408b81311b6e014403b83131b5100d60ad80090072050c002800d01820cb401a805f1ae2045c6db405f82b6002401c8143000a00d402f832d009a0034060801500c6045c04e8cd8806b0c5c1968009007200140268027001a03046a58d951b22360c09a803501b5017e18b832d02b6002401c8143009a00340dd805f1a9636546cb8d911b06154403f8d0103f206e40b7405f865a056c004803902860134002800d01820054031811700be35c2031c1711b71017e002800d0182056c08b803280af06ec6e1403982b600e402b832918bd015e0ad80391ae600140268027001a03040c4813105c20c446ce8dab00270acc0094039800a015c02f8329064a00e202fc32900ae001461a8133064a35b202bc005009a009c00680c10312015c1948c3505c20c446a98d5d011e004e021801280af0ca41668057064a051448e405780ae002419284c71b6d015e194815b0796157c2a882cd028a2482026c00d001200540ad800517b22fdc0268be5059a0ca4192855f175a2fcc0a28551124101365fa842b018239d431685bd022e2fcc1968313176201345f481f700ee3a6a012c42d00ae009202ec54d0b7e17042fb867b0ce209bc138805b893212540f2847508f20b9467d832119fd016602c81350262315a02ccc33026635aa02ac18910ae0a2c6f4400f818206242ff800f122a010c1218dc31a7d014e6a2855f187a05140fb80dd031606e4476401f8286352c6c88d951b2e2f941968313004e310c6c181f7003d01462e385bd01a6003c02f8094809b04c462e80171761012e68981311845008e0118bc480931104773403582b6365c23c80350b8100de3f6804109a6009c2768be317b62f843488479006b19ec1404033802e35ca011c0171a21008609981350016309c61a8c33056e307200cc15b000a008409880390032312462b8c21085a0ad423c818909a6058c27686710d220a2c53d4021800a00545d6802702b630bc6ab8d6d1ad610b4000801f898e02ec10e401d985e0294687401b803604d40998c3080370a7c6b4401982620062005c02b0015002617481c702b6002400d825f049a097417c843908e611346fd80b9013637e404f80a1006e023407a8329065a157c1b9807b051200d43e582bb00b20434147804d01bd006e0e3800900361484194832d0109006e0e38439001237ec05c809080130bc4004401998ae153462c401380ee232a005c027005e2eaa004c0090a42099412f850b001610e40e3801502b60014090846d003202440c7801d03fe075407584cd0026014408780208027008c0f884f701fa350a004c1c7002a002412e84391c9a1fac17c80f0801300240e384391c9a1fac26c800b002a056c0028033002606440f282f900960934239844d1c9a014c22d81ff0392007c0e9816504f2077448280f5019a16141f88341052a006c44580b50a321a8432f863f023a04b43e78239110d006e024801b00b604bc02e8055015209240318313005e21e45f3405d8472130c08d81bf03de1a6c41a8ee710c1016e1e5837302a2053c18c82390fb901261678a4100b607a4401810b009226244c6854b04cd016e3fd899311ce258c1478604809307a42c681ee803f07244fc833307960aec00f8049009a25840bc8152809b013402a8221103e034440c4055905e034442e404d8186087c11c807c80930764024823900a9007e15d804d0b060534156859b00b2016c0ec80550186007c10f82390dba275202dc0fd073605844b04013832e004c0f080ae809705fc09e4049914a233c06388d4807f216c351819c806b20cc4fd822713a500ce0e384391c9a1364136814101ee03bc02982f90b6a0082004c1c7087239343f5847309b2002c13f82f90066077c01a800903ba050201ac01501a900ce0e384390016)) (q (ReplayFast.packedGroup 5 0x1994007803f088202fa007c03d00f2167a005c4f5053a03840608189005e0ac4306860f0c16180c34e81490d06177c0ce80ab0882130423b82050971001e004815b00061fe40028e750c521a1431185f7001a00bc16082b1002a001c5a78d13169a2f5c0f180c1018a134c3388eeb02d203ec09381050b0e003c010800b048a33da005c00502b6005400182c1001a001c68980c5056200bc00487f91cea188c5a78b4d17ae03042fb867103c605a407d86290d0a134c0828eeb0b0e003c010862d0c7224546b781af0016011431788fb062e356a007c10d1dc63a344b986b105ae00f40a4400b818a039c54983d11d72175c35780470429001e004815b00061fe40028e750c521a1431685c70c4617dc0068015005234e45e48007026a012c1968d34800f39d431486850c5a171c31185f70052168401782d300c20c146ea80bd1a6203e469580071a6a0d9c005800f09ee142c1d78375070a3bc4692400f86ce1334271831f06c20e9448f400b8132133418f836307be2482003c2d3017a153c003864f099a0ec400c836480070034004801502b60014001800b001e050c6a48be31a42153c09a8012801f056c00183cb0abe003400282cd0022153c0074013804e0102008c329000a002c0ad801517ae009c68980c1001235bc00680030796016406d85c50d2a06bc1778d648017056c00183cb0abe003400280150862152c00582cd00220ca40a2892102662eb460e802700d603f41778c2c80230b34006854b02b60f2c2af8005001f04d449083290289002e00680030a9610c40028009002a056c00780210016010468f8d0b002e307a007c0050006056c00a8009001a003c09a854b08620c5c01b8bc7004e00ec68c80130cfe19f42e286530d0a036c06b83d90d6e02f407e83b1099a0d940088019873e0d8a009c317000a056c00a8009001a000c218800f026a152c01b8d1708f20a0468f400f8a9610c46a38bcd1a16009c0c484d300d6010435b80fd024e1a346a1831705ce091469f8065050a23ca001c00f00060ca41968d448007003c194800d0026003c004815b000a006468e8d8f16b60c5c6be814700050066196800e8007153423c84d3056a06240b18915003209d4139826f053610b403f80c100b6017433b86810cfa18bc33285f50d0a110c22384410fea13a4288845f0cda159c30a86070be60eec767830d060e000c0cd80d3050e08f200cc479056a062426981630ce1004e007800906520cb46c6400f80120014009800f003600641928d4680330014004801b02620c9461f400f8026003400a8005085a007400781310a9a0064177832502a22eb461080fd004e) (q (ReplayFast.packedGroup 2 0x1fe400380231cea18a4342862d0b8e188c31785f70c4a00bc2698029040e002c5a0891906262ce2005c4d3020a151477585870bee245427a894101c203140b48671021a00a4158800f17aa06bc005810104f6172402483b4801f03144a081690bee19c4086891509a603040c4802f05621ae4005827b08f6) (ReplayFast.packedGroup 1 0x500060034003800b0012056c3fc8e750c521a14313867b000200b2005c005002a0024006800302b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19749 : (runProg 6 (evenMask 217) (s19749,get4 s19749 0) p19749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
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
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h88 h90 h92 h100 h102 h104
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u94 := (R u92 (R u90 (R u82 Z1325 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s19749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4783 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,(R Z5704 u112 112),Z1129,Z1129⟩,⟨(R Z2478 u40 40),(R Z6896 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3572⟩,⟨⟨(R u65 Z221 65),(R Z4930 u42 42),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5980 u89 89),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u49 Z2719 49),(R (R Z7105 u74 74) u89 89),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3817⟩,⟨⟨(R Z590 u28 28),(R Z5131 u42 42),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1871,Z6286,Z1871,Z1871⟩,⟨(R u127 Z3056 127),(R Z7452 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4096 u42 42)⟩,⟨⟨(R u79 Z790 79),(R (R Z5295 u42 42) u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2212,(R Z6600 u122 122),Z2212,Z2212⟩,⟨(R u127 Z3260 127),Z7746,(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4488 u42 42)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4810 u72 72) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1189 24),(R Z5751 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u113 Z2534 113),(R Z6967 u89 89),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3620⟩,⟨⟨(R u102 Z293 102),Z4964,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6028 u122 122),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2789 102),(R Z7137 u74 74),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3863⟩,⟨⟨(R u79 Z659 79),(R Z5177 u42 42),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1959 102),(R Z6416 u89 89),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u92 Z3117 92),(R Z7595 u89 89),(R u92 Z3117 92),(R u92 Z3117 92)⟩,Z4188⟩,⟨⟨Z941,Z5341,Z941,Z941⟩,⟨Z2271,(R Z6706 u122 122),Z2271,Z2271⟩,⟨Z3318,Z7809,Z3318,Z3318⟩,(R Z4668 u42 42)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4856 u72 72) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1260 u26 26),(R (R Z5849 u42 42) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2595 49),Z6999,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3724⟩,⟨⟨(R u1 Z414 1),(R Z5043 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1712,(R Z6100 u122 122),Z1712,Z1712⟩,⟨Z2860,(R Z7170 u74 74),Z2860,Z2860⟩,Z3898⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5202,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z2083,(R Z6519 u94 94),Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R Z7689 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4248⟩,⟨⟨(R u92 Z1004 92),(R (R Z5400 u42 42) u120 120),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2339,Z6789,Z2339,Z2339⟩,Z3415,(R Z4733 u72 72)⟩⟩,⟨⟨⟨Z152,(R (R Z4900 u72 72) u112 112),Z152,Z152⟩,⟨(R u92 (R u90 Z1434 90) 92),(R Z5910 u94 94),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2658,(R (R Z7057 u74 74) u94 94),Z2658,Z2658⟩,Z3763⟩,⟨⟨(R u15 Z518 15),Z5062,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z6166 u74 74) u122 122),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2961 u89 89) u122 122),Z7372,(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u79 Z753 79),Z5247,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2133,Z6560,Z2133,Z2133⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7723 u94 94),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩,(R Z4340 u103 103)⟩,⟨⟨(R Z1074 u81 81),(R (R Z5503 u112 112) u120 120),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u102 Z2383 102),Z6845,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3467,(R Z4763 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4788 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1167,(R Z5726 u103 103),Z1167,Z1167⟩,⟨(R u49 Z2514 49),(R (R Z6900 u74 74) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3589⟩,⟨⟨(R u65 Z238 65),(R Z4934 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1504,Z5992,Z1504,Z1504⟩,⟨(R u113 Z2744 113),(R (R Z7120 u74 74) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3829⟩,⟨⟨(R Z613 u74 74),Z5137,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1893 u38 38),Z6310,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3063 127),(R Z7488 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5300 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2236,(R Z6628 u122 122),Z2236,Z2236⟩,⟨(R u63 Z3266 63),Z7761,(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4831 u42 42) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1193 24),(R (R Z5825 u103 103) u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2541,(R Z6983 u94 94),Z2541,Z2541⟩,Z3637⟩,⟨⟨(R u15 Z309 15),Z5006,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1606,Z6040,Z1606,Z1606⟩,⟨Z2806,(R Z7148 u74 74),Z2806,Z2806⟩,Z3873⟩,⟨⟨Z676,(R (R Z5187 u112 112) u120 120),Z676,Z676⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6438 u89 89),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z3128 63),(R (R Z7611 u89 89) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4196⟩,⟨⟨(R Z965 u81 81),Z5350,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u100 Z2282 100),(R Z6720 u94 94),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3325,(R Z7816 u122 122),Z3325,Z3325⟩,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u92 Z1375 92),(R Z5853 u112 112),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2610 49),Z7012,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3737⟩,⟨⟨(R u65 Z447 65),(R Z5047 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6120 u74 74) u89 89),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u24 Z2874 24),(R Z7330 u89 89),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3970⟩,⟨⟨(R u15 Z741 15),Z5206,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2105 u42 42),(R Z6523 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3191,(R Z7695 u94 94),Z3191,Z3191⟩,Z4268⟩,⟨⟨Z1023,(R (R Z5412 u112 112) u120 120),Z1023,Z1023⟩,⟨Z2347,(R Z6816 u89 89),Z2347,Z2347⟩,Z3432,(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4904,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u92 Z1438 92),Z5934,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2670 u36 36),(R (R Z7069 u74 74) u89 89),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3771⟩,⟨⟨(R u15 Z530 15),(R Z5070 u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6242 u89 89),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2987 u26 26),(R Z7391 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u15 Z759 15),Z5257,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2167,(R Z6568 u122 122),Z2167,Z2167⟩,⟨(R u127 Z3248 127),(R Z7727 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4360 u120 120)⟩,⟨⟨(R u24 Z1079 24),(R Z5605 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2397 u112 112),(R Z6862 u122 122),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3505,(R Z4767 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4795 u72 72) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1179 u88 88),(R (R Z5735 u42 42) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2524 49),Z6929,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3596⟩,⟨⟨Z258,(R Z4945 u42 42),Z258,Z258⟩,⟨Z1515,Z6008,Z1515,Z1515⟩,⟨Z2755,(R (R Z7126 u74 74) u94 94),Z2755,Z2755⟩,Z3845⟩,⟨⟨(R u15 Z632 15),(R Z5145 u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6336,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3082,(R (R Z7585 u89 89) u94 94),Z3082,Z3082⟩,Z4140⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5308 u112 112),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2241,Z6676,Z2241,Z2241⟩,⟨(R u63 Z3270 63),(R Z7765 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R Z4636 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4838 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1197 24),(R (R Z5840 u42 42) u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u49 Z2546 49),(R Z6989 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3649⟩,⟨⟨(R u79 Z340 79),(R Z5030 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6064,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2820 63),(R Z7158 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3878⟩,⟨⟨Z688,(R Z5191 u120 120),Z688,Z688⟩,⟨(R u102 Z1967 102),(R (R Z6448 u89 89) u122 122),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3151 127),(R Z7625 u89 89),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4224 u103 103)⟩,⟨⟨Z970,(R Z5366 u42 42),Z970,Z970⟩,⟨Z2295,(R Z6730 u122 122),Z2295,Z2295⟩,⟨Z3357,Z7846,Z3357,Z3357⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4886 u42 42) u72 72) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5859 u112 112),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u113 Z2624 113),Z7029,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3746⟩,⟨⟨Z470,(R Z5052 u112 112),Z470,Z470⟩,⟨Z1782,(R Z6136 u74 74),Z1782,Z1782⟩,⟨(R u49 Z2920 49),(R Z7348 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3987 u72 72)⟩,⟨⟨(R u79 Z745 79),(R Z5215 u42 42),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2112,(R Z6528 u94 94),Z2112,Z2112⟩,⟨Z3197,(R Z7703 u94 94),Z3197,Z3197⟩,Z4296⟩,⟨⟨Z1051,(R Z5440 u120 120),Z1051,Z1051⟩,⟨Z2358,(R Z6834 u94 94),Z2358,Z2358⟩,Z3451,(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4916,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1452,Z5956,Z1452,Z1452⟩,⟨(R u100 Z2693 100),(R Z7080 u74 74),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3794⟩,⟨⟨(R u79 Z551 79),(R Z5085 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6256,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z3023 63),(R Z7436 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4052⟩,⟨⟨(R u15 Z763 15),(R Z5264 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6584,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u127 Z3252 127),(R (R Z7731 u94 94) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4440 u103 103)⟩,⟨⟨(R u24 Z1090 24),(R Z5656 u42 42),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6879,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3525,(R Z4772 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4800 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1185 24),Z5741,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u113 Z2528 113),Z6942,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3615⟩,⟨⟨(R Z271 u38 38),(R Z4959 u42 42),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6020,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2777 u38 38),(R Z7133 u74 74),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3854⟩,⟨⟨(R u79 Z648 79),(R Z5173 u42 42),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1955 102),(R Z6348 u122 122),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z3096 u28 28),(R Z7591 u89 89),(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z4172⟩,⟨⟨Z917,Z5312,Z917,Z917⟩,⟨Z2252,Z6696,Z2252,Z2252⟩,⟨(R u127 Z3291 127),Z7789,(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R Z4656 u42 42)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4851 u72 72) u103 103),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1201 24),(R Z5845 u42 42),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6993,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3697⟩,⟨⟨Z364,(R (R Z5038 u42 42) u112 112),Z364,Z364⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2829,(R (R Z7166 u74 74) u122 122),Z2829,Z2829⟩,Z3882⟩,⟨⟨Z694,Z5196,Z694,Z694⟩,⟨Z1993,(R Z6503 u94 94),Z1993,Z1993⟩,⟨(R u127 Z3162 127),(R Z7630 u89 89),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4240 u112 112)⟩,⟨⟨(R u24 Z989 24),(R Z5370 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2315,(R Z6744 u74 74),Z2315,Z2315⟩,⟨Z3376,(R Z7851 u122 122),Z3376,Z3376⟩,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4891 u72 72) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1428 92),(R (R Z5870 u112 112) u120 120),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2645,(R Z7033 u122 122),Z2645,Z2645⟩,Z3759⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5056,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1789 u36 36),(R Z6156 u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2930 49),(R (R Z7352 u94 94) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u79 Z749 79),Z5221,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2121,Z6552,Z2121,Z2121⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z7709 u94 94),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩,Z4311⟩,⟨⟨Z1058,(R Z5461 u120 120),Z1058,Z1058⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6838 u94 94) u122 122),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3460,(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4920,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1470,Z5968,Z1470,Z1470⟩,⟨(R u49 Z2706 49),(R (R Z7099 u74 74) u89 89),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3811⟩,⟨⟨Z565,(R Z5099 u120 120),Z565,Z565⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6276,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z3037 63),(R (R Z7443 u94 94) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4072⟩,⟨⟨(R u15 Z767 15),(R Z5286 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2197,Z6592,Z2197,Z2197⟩,⟨(R u127 Z3256 127),Z7739,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4456 u112 112)⟩,⟨⟨(R u82 Z1108 82),Z5662,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2470,(R (R Z6888 u74 74) u89 89),Z2470,Z2470⟩,Z3557,(R Z4778 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4784 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1130 24),(R Z5705 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2479 u40 40),(R Z6897 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3575⟩,⟨⟨(R u65 Z226 65),Z4931,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5986 u94 94),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u113 Z2727 113),(R (R (R Z7106 u74 74) u89 89) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3820⟩,⟨⟨(R u92 Z599 92),(R Z5134 u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1885,Z6288,Z1885,Z1885⟩,⟨(R u127 Z3057 127),(R Z7482 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4100⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R Z5296 u42 42),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z2214,Z6616,Z2214,Z2214⟩,⟨(R u127 Z3263 127),(R Z7747 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4496⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4811 u72 72),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z1190 24),Z5752,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u113 Z2535 113),(R Z6969 u89 89),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3632⟩,⟨⟨(R Z294 u72 72),Z4985,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6030 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2798 102),(R Z7140 u74 74),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3864⟩,⟨⟨(R u79 Z660 79),(R Z5179 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1960 102),(R Z6420 u89 89),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z3118 u122 122),(R (R Z7596 u89 89) u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4189⟩,⟨⟨Z960,(R Z5344 u103 103),Z960,Z960⟩,⟨Z2272,(R Z6708 u122 122),Z2272,Z2272⟩,⟨Z3319,(R Z7811 u122 122),Z3319,Z3319⟩,(R Z4672 u42 42)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4857 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,(R (R Z5850 u42 42) u120 120),Z1341,Z1341⟩,⟨(R u49 Z2596 49),(R Z7000 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3729⟩,⟨⟨(R u1 Z415 1),(R Z5044 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6106 u74 74),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u24 Z2863 24),(R (R Z7171 u74 74) u122 122),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3902⟩,⟨⟨(R Z721 u94 94),Z5203,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2095,(R Z6520 u94 94),Z2095,Z2095⟩,⟨Z3177,(R Z7692 u94 94),Z3177,Z3177⟩,Z4252⟩,⟨⟨(R u92 Z1005 92),(R Z5404 u112 112),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2342,Z6791,Z2342,Z2342⟩,Z3417,(R Z4734 u72 72)⟩⟩,⟨⟨⟨Z158,(R (R Z4901 u72 72) u120 120),Z158,Z158⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5918,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2665,(R Z7063 u74 74),Z2665,Z2665⟩,Z3764⟩,⟨⟨(R u15 Z519 15),(R Z5066 u42 42),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1846 100),(R (R Z6168 u74 74) u122 122),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2966,Z7383,Z2966,Z2966⟩,(R (R Z4024 u42 42) u72 72)⟩,⟨⟨(R u79 Z755 79),(R Z5254 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2134,Z6562,Z2134,Z2134⟩,⟨(R u63 Z3233 63),(R Z7724 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4344 u42 42)⟩,⟨⟨(R Z1075 u81 81),(R Z5504 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z2391 102),Z6846,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3498,(R (R Z4764 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4791 u72 72) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1168,(R (R Z5729 u103 103) u120 120),Z1168,Z1168⟩,⟨(R u49 Z2515 49),(R Z6921 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3591⟩,⟨⟨(R u65 Z239 65),Z4935,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1508,Z5994,Z1508,Z1508⟩,⟨(R u113 Z2745 113),(R (R Z7123 u74 74) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3830⟩,⟨⟨Z618,(R Z5141 u42 42),Z618,Z618⟩,⟨(R Z1894 u38 38),Z6312,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3071,(R (R Z7578 u89 89) u94 94),Z3071,Z3071⟩,Z4116⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z5301,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2237,Z6656,Z2237,Z2237⟩,⟨(R u63 Z3267 63),(R Z7762 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4832 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1194 24),(R Z5826 u103 103),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u49 Z2542 49),(R Z6984 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3639⟩,⟨⟨(R u15 Z315 15),(R Z5008 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1629 u28 28),(R Z6052 u89 89),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 Z2811 63),(R Z7149 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3874⟩,⟨⟨Z678,(R Z5188 u112 112),Z678,Z678⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6440 u89 89),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3136 63),(R Z7621 u89 89),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4204⟩,⟨⟨(R Z966 u81 81),Z5352,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u100 Z2283 100),Z6721,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3327,(R Z7817 u122 122),Z3327,Z3327⟩,Z4692⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1393 u89 89),Z5855,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u113 Z2621 113),Z7022,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3739⟩,⟨⟨(R u65 Z450 65),Z5049,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6128 u74 74) u94 94),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2880 u40 40),(R (R Z7331 u89 89) u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u79 Z742 79),Z5207,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2107 u42 42),(R Z6524 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3194,(R (R Z7696 u94 94) u122 122),Z3194,Z3194⟩,Z4272⟩,⟨⟨Z1045,(R Z5413 u112 112),Z1045,Z1045⟩,⟨Z2348,(R (R Z6817 u89 89) u122 122),Z2348,Z2348⟩,Z3434,(R (R Z4744 u42 42) u72 72)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4910,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u92 Z1440 92),Z5938,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2671 u36 36),(R (R Z7071 u74 74) u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3773⟩,⟨⟨(R u15 Z531 15),Z5071,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6244 u89 89),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7393,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u15 Z760 15),(R Z5261 u42 42),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2173,Z6570,Z2173,Z2173⟩,⟨(R u127 Z3249 127),(R Z7728 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4364⟩,⟨⟨(R u24 Z1080 24),(R (R Z5635 u42 42) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,Z3517,(R Z4768 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4796 u72 72) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1180 u88 88),(R Z5737 u42 42),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2525 113),Z6930,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3603⟩,⟨⟨Z261,Z4946,Z261,Z261⟩,⟨Z1516,Z6014,Z1516,Z1516⟩,⟨Z2762,(R (R (R Z7127 u74 74) u94 94) u122 122),Z2762,Z2762⟩,Z3847⟩,⟨⟨(R u15 Z634 15),Z5146,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6338,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3085,(R (R Z7586 u89 89) u94 94),Z3085,Z3085⟩,Z4144⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5309 u112 112),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2242,Z6680,Z2242,Z2242⟩,⟨(R u63 Z3271 63),Z7766,(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4842 u42 42) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u24 Z1198 24),(R Z5841 u42 42),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u49 Z2547 49),(R Z6990 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3661⟩,⟨⟨(R u79 Z343 79),(R Z5034 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6066,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2821 63),(R Z7163 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3879⟩,⟨⟨Z689,Z5192,Z689,Z689⟩,⟨(R u102 Z1975 102),(R Z6494 u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3152 127),(R (R Z7626 u89 89) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4228 u42 42)⟩,⟨⟨(R u24 Z976 24),Z5367,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2300,(R (R Z6735 u74 74) u89 89),Z2300,Z2300⟩,⟨Z3359,(R Z7847 u122 122),Z3359,Z3359⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4887 u42 42) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5860 u120 120),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2633 113),(R Z7030 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3747⟩,⟨⟨(R Z480 u26 26),(R Z5053 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1783,(R Z6140 u74 74),Z1783,Z1783⟩,⟨(R u49 Z2921 49),(R Z7349 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3988 u72 72)⟩,⟨⟨(R u79 Z746 79),(R Z5218 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2113,(R (R Z6532 u94 94) u122 122),Z2113,Z2113⟩,⟨Z3200,(R (R Z7704 u94 94) u122 122),Z3200,Z3200⟩,(R Z4300 u112 112)⟩,⟨⟨Z1052,(R Z5447 u42 42),Z1052,Z1052⟩,⟨Z2364,(R Z6835 u94 94),Z2364,Z2364⟩,Z3452,(R Z4749 u72 72)⟩⟩,⟨⟨⟨Z194,(R Z4917 u112 112),Z194,Z194⟩,⟨Z1453,(R Z5958 u74 74),Z1453,Z1453⟩,⟨(R Z2695 u120 120),(R (R Z7081 u74 74) u122 122),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3797⟩,⟨⟨(R u79 Z555 79),Z5090,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6260,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z3024 63),(R Z7440 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4056⟩,⟨⟨(R u15 Z764 15),(R Z5265 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6586,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u127 Z3253 127),(R (R Z7732 u94 94) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4444 u42 42)⟩,⟨⟨(R u24 Z1091 24),(R Z5659 u112 112),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6880 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3543,(R Z4773 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4802 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1186 24),(R (R Z5747 u112 112) u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u113 Z2530 113),Z6944,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3616⟩,⟨⟨(R Z272 u38 38),Z4960,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6022,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2778 u38 38),(R Z7134 u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3858⟩,⟨⟨(R u79 Z656 79),(R (R Z5174 u42 42) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1956 102),(R (R Z6408 u89 89) u94 94),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z3097 u28 28),(R Z7592 u89 89),(R Z3097 u28 28),(R Z3097 u28 28)⟩,(R Z4176 u112 112)⟩,⟨⟨Z922,Z5315,Z922,Z922⟩,⟨Z2261,(R Z6700 u122 122),Z2261,Z2261⟩,⟨(R u127 Z3294 127),Z7792,(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R (R Z4660 u42 42) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z4852 u42 42) u72 72),Z88,Z88⟩,⟨(R u24 Z1202 24),(R Z5846 u42 42),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6996,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3716⟩,⟨⟨(R u24 Z365 24),(R (R Z5039 u42 42) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6090,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2847 127),(R Z7167 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3883⟩,⟨⟨Z695,Z5197,Z695,Z695⟩,⟨(R Z1998 u40 40),(R Z6504 u94 94),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3163 127),(R (R Z7631 u89 89) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4241 u120 120)⟩,⟨⟨(R u92 (R u82 Z998 82) 92),Z5371,(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨Z2318,(R Z6746 u74 74),Z2318,Z2318⟩,⟨Z3378,(R Z7852 u122 122),Z3378,Z3378⟩,(R Z4724 u120 120)⟩⟩,⟨⟨⟨Z139,(R Z4892 u72 72),Z139,Z139⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5872 u120 120),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2647,Z7034,Z2647,Z2647⟩,Z3760⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5057,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u100 Z1799 100),(R Z6158 u74 74),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2932 49),Z7357,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4005 u72 72)⟩,⟨⟨(R u79 Z750 79),Z5241,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2125,Z6555,Z2125,Z2125⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7710 u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩,Z4312⟩,⟨⟨(R Z1070 u81 81),(R Z5492 u42 42),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u102 Z2379 102),Z6840,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3462,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4921,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1471,Z5970,Z1471,Z1471⟩,⟨(R u49 Z2707 49),(R (R Z7102 u74 74) u89 89),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3813⟩,⟨⟨Z567,Z5101,Z567,Z567⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6280,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u127 Z3045 127),Z7445,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4076⟩,⟨⟨(R u15 Z768 15),(R (R Z5288 u103 103) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2203,Z6594,Z2203,Z2203⟩,⟨(R u127 Z3257 127),Z7743,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4460 u120 120)⟩,⟨⟨(R u82 Z1109 82),(R (R Z5690 u42 42) u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2475 u40 40),(R (R Z6890 u74 74) u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3559,(R (R Z4780 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4786 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,(R Z5706 u120 120),Z1148,Z1148⟩,⟨(R u49 Z2509 49),(R Z6898 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3578⟩,⟨⟨(R u65 Z232 65),Z4932,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1497 u94 94),(R Z5988 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2733 113),(R (R Z7118 u74 74) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3823⟩,⟨⟨(R u92 Z608 92),(R Z5135 u120 120),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1891,(R Z6290 u122 122),Z1891,Z1891⟩,⟨(R u127 Z3061 127),Z7484,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4104⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5297 u42 42),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2217,Z6618,Z2217,Z2217⟩,⟨Z3264,Z7754,Z3264,Z3264⟩,(R Z4500 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4812 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1191 24),(R (R Z5821 u42 42) u103 103),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u113 Z2537 113),(R (R Z6970 u89 89) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3633⟩,⟨⟨Z300,(R Z4988 u120 120),Z300,Z300⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6032 u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2799 102),(R Z7143 u74 74),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3866⟩,⟨⟨Z669,(R Z5180 u120 120),Z669,Z669⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6432 u89 89),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3124,(R Z7603 u89 89),Z3124,Z3124⟩,Z4191⟩,⟨⟨Z961,Z5346,Z961,Z961⟩,⟨(R u100 Z2276 100),(R Z6712 u122 122),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3320,Z7812,Z3320,Z3320⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4858 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1364 u28 28),(R (R Z5851 u42 42) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2597 49),Z7005,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3733⟩,⟨⟨(R u1 Z423 1),Z5045,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6108 u74 74),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2870,(R (R Z7172 u74 74) u122 122),Z2870,Z2870⟩,(R Z3946 u42 42)⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5204 u112 112),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z2096,(R Z6521 u94 94),Z2096,Z2096⟩,⟨Z3182,(R Z7693 u94 94),Z3182,Z3182⟩,Z4256⟩,⟨⟨(R u92 (R u82 Z1010 82) 92),(R Z5405 u120 120),(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z2343,(R (R Z6807 u89 89) u94 94),Z2343,Z2343⟩,Z3418,(R Z4735 u72 72)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4902 u72 72) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5922,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R Z2668 u36 36),(R Z7066 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3765⟩,⟨⟨(R u15 Z524 15),Z5067,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u100 Z1848 100),Z6234,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2976,Z7388,Z2976,Z2976⟩,(R Z4028 u72 72)⟩,⟨⟨(R u79 Z757 79),(R Z5255 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2135,Z6564,Z2135,Z2135⟩,⟨(R u63 Z3241 63),(R Z7725 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4348⟩,⟨⟨Z1076,(R Z5506 u120 120),Z1076,Z1076⟩,⟨(R u102 Z2392 102),(R Z6847 u122 122),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3500,(R (R Z4765 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4792 u42 42) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1176 u88 88),(R Z5733 u42 42),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2518 49),Z6922,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3593⟩,⟨⟨Z247,Z4936,Z247,Z247⟩,⟨Z1509,Z5996,Z1509,Z1509⟩,⟨Z2750,(R (R Z7124 u74 74) u94 94),Z2750,Z2750⟩,Z3842⟩,⟨⟨(R u15 Z621 15),Z5142,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1896 u38 38),Z6314,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3073,(R (R Z7583 u89 89) u94 94),Z3073,Z3073⟩,Z4120⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z5302,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2238,Z6664,Z2238,Z2238⟩,⟨(R u63 Z3268 63),Z7763,(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R (R Z4624 u42 42) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4834 u72 72) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1195 24),(R (R Z5828 u103 103) u112 112),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u49 Z2543 49),(R Z6987 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3641⟩,⟨⟨(R u15 Z318 15),(R Z5009 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6060 u94 94),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u63 Z2814 63),(R Z7150 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3875⟩,⟨⟨Z684,(R Z5189 u112 112),Z684,Z684⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6444 u89 89),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3138 63),(R (R Z7622 u89 89) u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4208⟩,⟨⟨(R Z967 u81 81),(R Z5360 u120 120),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u100 Z2288 100),Z6727,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3351,Z7834,Z3351,Z3351⟩,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4884 u42 42) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5857 u112 112) u120 120),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2622 113),Z7027,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3741⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5050,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z6130 u74 74),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2912,(R Z7343 u94 94),Z2912,Z2912⟩,(R Z3980 u72 72)⟩,⟨⟨(R u79 Z743 79),Z5209,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2108 u42 42),(R Z6525 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3195,(R Z7697 u94 94),Z3195,Z3195⟩,(R Z4284 u103 103)⟩,⟨⟨Z1046,(R Z5415 u120 120),Z1046,Z1046⟩,⟨Z2351,(R Z6829 u94 94),Z2351,Z2351⟩,Z3437,(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4914 u42 42),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u92 Z1445 92),Z5942,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u100 Z2681 100),(R Z7072 u74 74),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3774⟩,⟨⟨(R u79 Z545 79),Z5072,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u100 Z1853 100),(R Z6250 u94 94),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7397 u122 122),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4044 u72 72)⟩,⟨⟨(R u15 Z761 15),Z5262,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2183 u122 122),Z6572,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 Z3250 127),(R (R Z7729 u94 94) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4368⟩,⟨⟨Z1085,(R Z5639 u112 112),Z1085,Z1085⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6876,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3521,(R Z4769 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4797 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1183 24),(R Z5739 u112 112),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u113 Z2526 113),(R Z6931 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3613⟩,⟨⟨(R Z269 u38 38),(R Z4949 u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1520,Z6016,Z1520,Z1520⟩,⟨(R Z2774 u38 38),(R Z7129 u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3848⟩,⟨⟨(R u79 Z645 79),(R Z5166 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6340,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z3094 u28 28),(R (R (R Z7587 u89 89) u94 94) u122 122),(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R Z4164 u42 42)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5310 u120 120),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2248,(R Z6688 u122 122),Z2248,Z2248⟩,⟨(R u63 Z3272 63),(R Z7767 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4845 u72 72) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1199 24),(R (R Z5843 u42 42) u112 112),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u49 Z2549 49),(R (R Z6991 u94 94) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3680⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5036 u42 42),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6068,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7164 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3880⟩,⟨⟨Z690,Z5193,Z690,Z690⟩,⟨Z1989,(R Z6496 u94 94),Z1989,Z1989⟩,⟨(R u127 Z3153 127),(R Z7628 u89 89),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4232⟩,⟨⟨(R u24 Z977 24),Z5368,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2303,(R (R Z6737 u74 74) u94 94),Z2303,Z2303⟩,⟨Z3372,Z7849,Z3372,Z3372⟩,(R (R Z4712 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4888 u42 42) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1425 92),Z5862,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2635 113),Z7031,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3756⟩,⟨⟨(R Z481 u42 42),(R Z5054 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1785,(R Z6148 u74 74),Z1785,Z1785⟩,⟨(R u49 Z2926 49),(R Z7350 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z3992 u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z5219 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2115,Z6536,Z2115,Z2115⟩,⟨Z3201,(R Z7707 u94 94),Z3201,Z3201⟩,(R Z4304 u120 120)⟩,⟨⟨Z1053,(R Z5451 u120 120),Z1053,Z1053⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6836 u94 94),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3456,(R Z4751 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4918 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1454,(R Z5960 u74 74),Z1454,Z1454⟩,⟨Z2700,(R (R (R Z7096 u74 74) u89 89) u94 94),Z2700,Z2700⟩,Z3799⟩,⟨⟨(R u79 Z556 79),Z5091,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1859 100),Z6264,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z3025 63),(R Z7441 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4060⟩,⟨⟨(R u15 Z765 15),Z5266,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,⟨(R u127 Z3254 127),Z7733,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4448⟩,⟨⟨(R u24 Z1092 24),(R Z5660 u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6882 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3551,(R (R Z4776 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4806 u42 42) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1187 24),(R Z5749 u112 112),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u113 Z2531 113),(R (R Z6960 u89 89) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3618⟩,⟨⟨(R Z273 u38 38),(R Z4962 u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6024,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2779 u38 38),(R Z7135 u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3860⟩,⟨⟨(R u79 Z657 79),(R (R Z5175 u42 42) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1957 102),(R Z6410 u89 89),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u92 Z3106 92),(R Z7593 u89 89),(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R Z4180 u120 120)⟩,⟨⟨Z926,Z5316,Z926,Z926⟩,⟨(R (R Z2266 u36 36) u42 42),Z6702,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7796 u122 122),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩,(R (R Z4664 u42 42) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4853 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1204 24),(R (R (R Z5847 u42 42) u112 112) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6997,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3719⟩,⟨⟨Z406,(R Z5040 u42 42),Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6092,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2850 127),(R Z7168 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3885⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5200 u103 103),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z2001 u40 40),(R Z6512 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3164 127),(R (R Z7632 u89 89) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4243 u120 120)⟩,⟨⟨(R u82 Z999 82),(R (R Z5394 u103 103) u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2319,(R (R Z6747 u74 74) u122 122),Z2319,Z2319⟩,Z3380,(R Z4728 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4898 u72 72) u112 112) u120 120),Z141,Z141⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z5882 u74 74),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2652,(R Z7035 u122 122),Z2652,Z2652⟩,Z3761⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5060,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u100 Z1800 100),(R Z6160 u74 74),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2952 113),Z7360,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4007 u72 72)⟩,⟨⟨(R u79 Z751 79),(R Z5243 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2130,Z6556,Z2130,Z2130⟩,⟨(R Z3227 u94 94),(R (R Z7711 u94 94) u122 122),(R Z3227 u94 94),(R Z3227 u94 94)⟩,Z4320⟩,⟨⟨(R Z1071 u81 81),(R Z5495 u112 112),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2381,Z6843,Z2381,Z2381⟩,Z3463,(R (R Z4761 u42 42) u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4922,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1493,Z5972,Z1493,Z1493⟩,⟨(R u49 Z2712 49),(R (R Z7103 u74 74) u89 89),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3814⟩,⟨⟨Z580,(R Z5120 u42 42),Z580,Z580⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6282,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z3049 127),Z7448,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4092 u103 103)⟩,⟨⟨(R u79 Z785 79),(R (R Z5289 u103 103) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2204,Z6596,Z2204,Z2204⟩,⟨(R u127 Z3258 127),Z7744,(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4468⟩,⟨⟨(R u82 Z1121 82),(R Z5692 u42 42),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2476 u40 40),(R Z6891 u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3560,(R (R Z4781 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4787 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1155,Z5707,Z1155,Z1155⟩,⟨(R u49 Z2510 49),(R Z6899 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3579⟩,⟨⟨(R u65 Z237 65),(R Z4933 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1503,Z5990,Z1503,Z1503⟩,⟨(R u113 Z2739 113),(R (R Z7119 u74 74) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3828⟩,⟨⟨(R u92 Z611 92),Z5136,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1892 u38 38),(R Z6292 u122 122),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3062 127),Z7486,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4108 u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5299 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2230,Z6620,Z2230,Z2230⟩,⟨(R u63 Z3265 63),Z7760,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4827 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1192 24),(R (R Z5824 u103 103) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6982 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3635⟩,⟨⟨(R u15 Z308 15),(R Z4999 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6038,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2801 u120 120),(R Z7147 u74 74),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3868⟩,⟨⟨Z671,Z5181,Z671,Z671⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6436 u89 89),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z3127 63),(R (R Z7604 u89 89) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4192⟩,⟨⟨(R Z964 u81 81),(R Z5349 u120 120),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u100 Z2277 100),(R Z6713 u74 74),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3324,Z7813,Z3324,Z3324⟩,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4877 u72 72) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1366 u28 28),(R Z5852 u42 42),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2598 49),Z7007,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3735⟩,⟨⟨(R u1 Z426 1),Z5046,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6112 u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u24 Z2872 24),(R Z7327 u89 89),(R u24 Z2872 24),(R u24 Z2872 24)⟩,(R Z3962 u120 120)⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5205 u120 120),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z2102,(R Z6522 u94 94),Z2102,Z2102⟩,⟨Z3184,(R Z7694 u94 94),Z3184,Z3184⟩,Z4264⟩,⟨⟨(R u92 (R u82 Z1011 82) 92),Z5406,(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨Z2345,(R Z6808 u89 89),Z2345,Z2345⟩,Z3420,(R Z4736 u72 72)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4903 u72 72),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u92 Z1437 92),Z5930,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2669,(R (R Z7067 u74 74) u122 122),Z2669,Z2669⟩,Z3767⟩,⟨⟨(R u15 Z525 15),(R Z5069 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6236,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2986 u42 42),Z7390,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4032 u72 72)⟩,⟨⟨Z758,Z5256,Z758,Z758⟩,⟨Z2163,(R Z6566 u122 122),Z2163,Z2163⟩,⟨(R u63 Z3247 63),(R (R Z7726 u94 94) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4356 u112 112)⟩,⟨⟨(R u24 Z1078 24),(R Z5507 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2394 102),Z6858,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3503,(R Z4766 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4793 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1177 u88 88),(R (R Z5734 u42 42) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2520 49),Z6927,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3595⟩,⟨⟨Z249,Z4941,Z249,Z249⟩,⟨Z1510,Z5998,Z1510,Z1510⟩,⟨Z2753,(R (R Z7125 u74 74) u94 94),Z2753,Z2753⟩,Z3843⟩,⟨⟨(R u15 Z622 15),(R Z5144 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1923 u103 103),Z6316,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3074,(R (R Z7584 u89 89) u94 94),Z3074,Z3074⟩,Z4124⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R (R Z5307 u112 112) u120 120),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨(R u63 Z3269 63),Z7764,(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4835 u72 72) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1196 24),(R (R Z5839 u42 42) u112 112),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u49 Z2544 49),(R Z6988 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3642⟩,⟨⟨(R u15 Z320 15),Z5010,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1659,Z6062,Z1659,Z1659⟩,⟨(R u63 Z2815 63),(R (R Z7151 u74 74) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3876⟩,⟨⟨Z686,(R Z5190 u120 120),Z686,Z686⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6446 u89 89) u122 122),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z3140 63),(R Z7624 u89 89),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4212⟩,⟨⟨(R Z969 u81 81),(R Z5365 u103 103),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2291 u112 112),Z6729,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3352,Z7843,Z3352,Z3352⟩,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4885 u42 42) u72 72) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5858 u112 112),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2623 113),Z7028,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3745⟩,⟨⟨Z460,(R (R Z5051 u112 112) u120 120),Z460,Z460⟩,⟨Z1765,(R Z6132 u74 74),Z1765,Z1765⟩,⟨(R u49 Z2917 49),(R Z7345 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u79 Z744 79),Z5211,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2110,(R Z6527 u94 94),Z2110,Z2110⟩,⟨Z3196,(R Z7700 u94 94),Z3196,Z3196⟩,(R Z4288 u42 42)⟩,⟨⟨Z1048,(R Z5416 u120 120),Z1048,Z1048⟩,⟨Z2352,(R Z6831 u94 94),Z2352,Z2352⟩,Z3439,(R (R Z4747 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4915,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1447,Z5954,Z1447,Z1447⟩,⟨(R u100 Z2687 100),(R Z7074 u74 74),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3793⟩,⟨⟨(R u79 Z550 79),Z5077,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6254,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z3018,(R (R Z7422 u89 89) u122 122),Z3018,Z3018⟩,(R Z4048 u72 72)⟩,⟨⟨(R u15 Z762 15),Z5263,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6580,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u127 Z3251 127),(R Z7730 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4424⟩,⟨⟨Z1086,Z5641,Z1086,Z1086⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6877 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3524,(R Z4771 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4798 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1184 24),(R Z5740 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u113 Z2527 113),(R Z6935 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3614⟩,⟨⟨(R Z270 u38 38),Z4950,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1521 u26 26),Z6018,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2776 u38 38),(R Z7132 u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3849⟩,⟨⟨(R u79 Z647 79),(R Z5171 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6344,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3095 u28 28),(R Z7589 u89 89),(R Z3095 u28 28),(R Z3095 u28 28)⟩,Z4168⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z5311 u120 120),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2249,Z6692,Z2249,Z2249⟩,⟨(R u63 Z3274 63),(R Z7768 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4652 u42 42)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4847 u72 72),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1200 24),(R (R Z5844 u42 42) u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u113 Z2568 113),Z6992,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3684⟩,⟨⟨(R u24 Z356 24),(R Z5037 u42 42),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6084,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),(R Z7165 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3881⟩,⟨⟨Z691,Z5195,Z691,Z691⟩,⟨Z1990,(R Z6500 u94 94),Z1990,Z1990⟩,⟨(R u127 Z3154 127),(R (R Z7629 u89 89) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4236⟩,⟨⟨Z980,(R Z5369 u112 112),Z980,Z980⟩,⟨Z2313,(R Z6738 u74 74),Z2313,Z2313⟩,⟨Z3375,(R Z7850 u122 122),Z3375,Z3375⟩,(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4890 u72 72) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1427 92),(R (R Z5869 u112 112) u120 120),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2636 113),Z7032,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3758⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5055 u120 120),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1788 u36 36),(R Z6152 u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2929 49),(R Z7351 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u79 Z748 79),Z5220,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2119,Z6548,Z2119,Z2119⟩,⟨(R Z3224 u122 122),(R Z7708 u94 94),(R Z3224 u122 122),(R Z3224 u122 122)⟩,Z4308⟩,⟨⟨Z1057,Z5453,Z1057,Z1057⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6837 u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3458,(R Z4752 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4919,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1464,Z5966,Z1464,Z1464⟩,⟨(R u49 Z2701 49),(R (R Z7097 u74 74) u89 89),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3810⟩,⟨⟨(R u79 Z557 79),(R Z5095 u42 42),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1860 100),Z6272,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z3036 63),(R Z7442 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4064⟩,⟨⟨(R u15 Z766 15),Z5267,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2191,Z6590,Z2191,Z2191⟩,⟨(R u127 Z3255 127),Z7736,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4452⟩,⟨⟨Z1096,Z5661,Z1096,Z1096⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6883 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3553,(R (R Z4777 u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4809 u72 72) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1188 24),(R Z5750 u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u113 Z2532 113),(R Z6961 u89 89),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3619⟩,⟨⟨(R u102 Z283 102),(R Z4963 u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6026 u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2787 102),(R (R Z7136 u74 74) u122 122),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3861⟩,⟨⟨(R u79 Z658 79),(R Z5176 u42 42),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1958 102),(R Z6412 u89 89),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u92 Z3115 92),(R Z7594 u89 89),(R u92 Z3115 92),(R u92 Z3115 92)⟩,Z4184⟩,⟨⟨Z940,(R Z5324 u120 120),Z940,Z940⟩,⟨(R u100 Z2270 100),Z6704,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3317,Z7803,Z3317,Z3317⟩,(R Z4665 u42 42)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4855 u72 72) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1259 u26 26),(R (R Z5848 u42 42) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2594,Z6998,Z2594,Z2594⟩,Z3722⟩,⟨⟨(R u1 Z411 1),Z5042,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6096,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7169 u74 74) u122 122),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3886⟩,⟨⟨(R Z719 u74 74),(R Z5201 u42 42),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z2002 u40 40),(R Z6516 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3165 127),(R Z7688 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4244 u120 120)⟩,⟨⟨(R u82 Z1000 82),(R Z5395 u103 103),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2328,(R Z6782 u94 94),Z2328,Z2328⟩,Z3412,Z4732⟩⟩,⟨⟨⟨Z146,(R (R Z4899 u72 72) u112 112),Z146,Z146⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5890,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2656,(R Z7036 u122 122),Z2656,Z2656⟩,Z3762⟩,⟨⟨Z512,Z5061,Z512,Z512⟩,⟨(R Z1817 u103 103),(R Z6164 u74 74),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2955 113),Z7365,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u79 Z752 79),(R Z5244 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2131,Z6558,Z2131,Z2131⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z7718 u94 94),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩,Z4328⟩,⟨⟨(R Z1072 u81 81),Z5497,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u102 Z2382 102),Z6844,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3465,(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4926,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z5978 u89 89),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R u49 Z2717 49),(R (R Z7104 u74 74) u89 89),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3816⟩,⟨⟨(R Z588 u28 28),Z5125,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u100 Z1868 100),Z6284,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z3050 127),Z7449,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4093 u42 42)⟩,⟨⟨(R u79 Z787 79),(R (R Z5294 u42 42) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2210,(R Z6598 u122 122),Z2210,Z2210⟩,⟨(R u127 Z3259 127),Z7745,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4484 u103 103)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),Z5701,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2477,(R Z6893 u74 74),Z2477,Z2477⟩,Z3561,(R Z4782 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19749 ok19749)
